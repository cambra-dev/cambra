//! Crash and recovery of a durable run through the command line: `cambra --durable=DIR` aborts
//! its process after `CAMBRA_ABORT_AFTER_POINTS` abort points, and a second process over the same
//! directory recovers the run and prints the answer of an uncrashed run.
//!
//! The CLI counts claims on every worker. The separate in-process tests in
//! reply_cuts.rs check captured loop rounds and transaction attempts directly.

use indoc::indoc;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Output;
use std::sync::atomic::{AtomicUsize, Ordering};

fn printing(source: &str) -> String {
    let source = source.trim_end();
    let (body, expression) = source.rsplit_once('\n').unwrap_or(("", source));
    format!(
        "import std::io::stdout\nimport std::string\n{body}\nstdout::writeln(string::from_int({expression}))"
    )
}

/// Whether the CLI sweep should include intermediate points between samples.
fn every_crash_point() -> bool {
    std::env::var("CAMBRA_EVERY_CRASH_POINT").is_ok_and(|value| value == "1")
}

/// The last crash point through which [`crash_sample`] names every point.
const EVERY_CRASH_POINT_THROUGH: usize = 8;

/// The crash points a crash test tries, rising from 1 without end: every point through
/// [`EVERY_CRASH_POINT_THROUGH`], then each point half again past the one before, or every
/// point where `every` is set.
fn crash_sample(every: bool) -> impl Iterator<Item = usize> {
    std::iter::successors(Some(1), move |&point: &usize| {
        Some(if every || point < EVERY_CRASH_POINT_THROUGH {
            point + 1
        } else {
            point + point.div_ceil(2)
        })
    })
}

/// How long one process may run before the test calls it stuck: a run that stopped making
/// progress.
const PROCESS_DEADLINE: std::time::Duration = std::time::Duration::from_secs(120);

/// The last abort point of the default matrix ([`early_points`]). Each point the matrix tries
/// crashes each program, at one worker and at four (`crash_at_each_point` checks it).
const EARLY_POINTS_THROUGH: usize = 15;

/// The abort points of the default matrix: the points [`crash_sample`] names, up to
/// [`EARLY_POINTS_THROUGH`]. `CAMBRA_EVERY_CRASH_POINT=1` tries every point through
/// [`EARLY_POINTS_THROUGH`].
fn early_points() -> impl Iterator<Item = usize> {
    crash_sample(every_crash_point()).take_while(|&point| point <= EARLY_POINTS_THROUGH)
}

const LOOP: &str = indoc! {"
    total := 0
    for x in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]:
        total += x
    total
"};

const TXN: &str = indoc! {"
    pool: Cell(Int) := 100
    for x in [1, 2, 3, 4, 5, 6]:
        with begin():
            pool := pool - x
    await_final(pool)
"};

const TXN_SEED: &str = indoc! {"
    pool: Cell(Int) := 100
    for x in [1, 2, 3]:
        with begin():
            pool := pool - x
    for x in [4, 5, 6]:
        with begin():
            pool := pool - x
    total := await_final(pool)
    for x in [1, 2, 3]:
        total += x
    total
"};

// Each transaction updates two keys in the map.
const TXN_MAP: &str = indoc! {"
    m: Cell(Map(Int, Int)) := box(map([(0, 1)]))
    for x in [1, 2, 3, 4, 5, 6]:
        with begin():
            m[x] := x * 10
            m[0] := x
    sum(await_final(m))
"};

// Two commits edit siblings in one entry. Recovery needs both changes and the untouched row.
const TXN_FIELDS: &str = indoc! {"
    accounts: Cell(Array(2, {tax: Int, balance: Int})) := [(tax=1, balance=2), (tax=5, balance=6)]
    i = int_to_uint(0)
    for x in [3, 4]:
        with begin():
            if x == 3:
                accounts[i]!.tax := x
            else:
                accounts[i]!.balance := x
    sum([r.tax * 10 + r.balance for r in await_final(accounts)])
"};

const TXN_REPEAT: &str = indoc! {"
    def or_zero(o: Option(Int)) => Int:
        match o:
            case Option::some(v): v
            case Option::none: 0
    m: Cell(Map(Int, Int)) := box(map([(0, 7)]))
    for k in [1, 2, 1, 2, 0]:
        with begin():
            m[k] := or_zero(m[k]) + 1
    sum(await_final(m))
"};

const P_PLAIN: &str = indoc! {"
    total := 0
    for i in [1, 2, 3, 4, 5, 6, 7, 8]:
        total += i
    total
"};

const P_COMP: &str = indoc! {"
    total := 0
    for i in [1, 2, 3, 4, 5, 6, 7, 8]:
        total += sum([e // i for e in [1, 2, 3, 4, 5, 6, 7, 8, 9]])
    total
"};

const P_GB: &str = indoc! {r"
    total := 0
    for i in [1, 2, 3, 4, 5, 6, 7, 8]:
        total += sum([sum(g) for g in groupby([1, 2, 3, 4, 5, 6, 7, 8, 9], \e -> e // i)])
    total
"};

const P_GBCOUNT: &str = indoc! {r"
    total := 0
    for i in [1, 2, 3, 4, 5, 6, 7, 8]:
        total += sum([1 for g in groupby([1, 2, 3, 4, 5, 6, 7, 8, 9], \e -> e // i)])
    total
"};

const NESTED: &str = indoc! {"
    total := 0
    for a in [1, 2, 3]:
        for b in [1, 2, 3, 4]:
            total += a * b
    total
"};

const NESTED_ACCUMULATOR: &str = indoc! {"
    total := 0
    for a in [1, 2, 3]:
        inner := 0
        for b in [1, 2, 3, 4]:
            inner += a + b
        total += inner * a
    total
"};

// The first row is empty. Later rows can report a filtered suffix before the store
// has consumed the last present key. Only the released part survives in the store.
const NESTED_FILTER: &str = indoc! {"
    total := 0
    for x in [1, 2, 3, 4]:
        for y in [j for j in [1, 2, 3, 4, 5] if j < x]:
            total += x * y
    total
"};

const TRIPLE: &str = indoc! {"
    total := 0
    for a in [1, 2]:
        for b in [1, 2, 3]:
            for c in [1, 2]:
                total += a * b * c
    total
"};

const VARIANTS: &str = indoc! {"
    type Order:
        placed(Int)
        cancelled
    orders = [Order::placed(5), Order::cancelled, Order::placed(7), Order::placed(11)]
    pool: Cell(Int) := 100
    for o in orders:
        with begin():
            match o:
                case Order::placed(a):
                    pool := pool - a
                case Order::cancelled:
                    pool := pool + 1
    await_final(pool)
"};

const INTS: &str = indoc! {"
    orders = [5, 0, 7, 11]
    pool: Cell(Int) := 100
    for o in orders:
        with begin():
            if o > 0:
                pool := pool - o
            else:
                pool := pool + 1
    await_final(pool)
"};

// Each program below releases a region that a non-breaker answers on a pull and recovery does not
// pull again: the rows a filter deleted, which the answer states complete (`compact_answer`), a
// field of a pair a `Zip` emitted, or a `Converse` group by value.

const LOOP_FILTER: &str = indoc! {"
    total := 0
    for x in [y for y in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] if y != 3 and y != 7]:
        total += x
    total
"};

const ZIP: &str = "sum([p.a * sum(p.b) for p in [(a=x, b=[y * x for y in [1, 2]]) for x in [1, 2, 3, 4, 5, 6, 7, 8] if x != 3]])";

const LOOP_ZIP: &str = indoc! {"
    total := 0
    for i in [1, 2, 3, 4, 5]:
        total += sum([p.a * sum(p.b) for p in [(a=x, b=[y * x for y in [1, 2]]) for x in [1, 2, 3, 4, 5, 6] if x != i]])
    total
"};

const LOOP_GB_FILTER: &str = indoc! {r"
    total := 0
    for i in [1, 2, 3, 4, 5, 6]:
        total += sum([sum(g) for g in groupby([e for e in [1, 2, 3, 4, 5, 6, 7, 8, 9] if e != i], \e -> e // i)])
    total
"};

const GB_FILTER: &str = r"sum([sum(g) for g in groupby([x for x in [1, 2, 3, 4, 5, 6, 7, 8, 9] if x != 4], \x -> x // 3)])";

const CONVERSE: &str = r"sum([1 for g in groupby([1, 2, 3, 4, 5, 6, 7, 8, 9], \e -> e // 2)])";

/// A program under test, written to a scratch directory that it removes on drop.
struct Case {
    dir: PathBuf,
    program: PathBuf,
    workers: usize,
}

impl Case {
    fn new(name: &str, source: &str, workers: usize) -> Self {
        // Cases of one test can share a name and a worker count, and run in parallel.
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "cambra-durable-cli-{}-{}-{name}-{workers}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).expect("scratch directory");
        let program = dir.join("program.cambra");
        let source = if name == "stdin" {
            source.to_owned()
        } else {
            printing(source)
        };
        std::fs::write(&program, source).expect("program");
        Self {
            dir,
            program,
            workers,
        }
    }

    /// A checkpoint directory path no earlier run of this case has written.
    fn file(&self, label: &str) -> PathBuf {
        let file = self.dir.join(format!("{label}.checkpoints"));
        assert!(
            !file.exists(),
            "{label}: each run sequence has its own checkpoint directory"
        );
        file
    }

    /// Runs the program, durably to `file` where it is given, aborting after `abort` points where
    /// that is given. A recovery logs the records it starts from to stderr.
    fn run(&self, file: Option<&Path>, abort: Option<usize>) -> Output {
        let mut command = crate::it::cli::command();
        if let Some(file) = file {
            command.arg(format!("--durable={}", file.display()));
        }
        command
            .arg(&self.program)
            .env("CAMBRA_LOCAL_DOP", self.workers.to_string())
            .env("RUST_MIN_STACK", "67108864")
            .env(
                "RUST_LOG",
                "cambra::interpreter::durability=info,cambra::interpreter::commit_operator=debug",
            )
            .env_remove("CAMBRA_ABORT_AFTER_POINTS")
            .env_remove("CAMBRA_MORSEL_ROWS");
        if let Some(points) = abort {
            command.env("CAMBRA_ABORT_AFTER_POINTS", points.to_string());
        }
        // The output goes to files, so a process that never ends fills no pipe and is killed at
        // the deadline.
        let stdout = self.dir.join("stdout");
        let stderr = self.dir.join("stderr");
        let mut child = command
            .stdout(std::fs::File::create(&stdout).expect("stdout file"))
            .stderr(std::fs::File::create(&stderr).expect("stderr file"))
            .spawn()
            .expect("run the command line");
        let deadline = std::time::Instant::now() + PROCESS_DEADLINE;
        let status = loop {
            if let Some(status) = child.try_wait().expect("wait for the command line") {
                break status;
            }
            if std::time::Instant::now() > deadline {
                let _ = child.kill();
                let _ = child.wait();
                panic!(
                    "{}: a run over {} with an abort after {abort:?} abort points does not end within \
                     {PROCESS_DEADLINE:?}\n{}",
                    self.label(),
                    file.map_or("no checkpoint directory".into(), |file| file
                        .display()
                        .to_string()),
                    std::fs::read_to_string(&stderr).unwrap_or_default()
                );
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        };
        Output {
            status,
            stdout: std::fs::read(&stdout).expect("stdout file"),
            stderr: std::fs::read(&stderr).expect("stderr file"),
        }
    }

    /// Runs the program durably to `file` with an abort after `points` abort points.
    fn crash(&self, file: &Path, points: usize) -> Ran {
        let output = self.run(Some(file), Some(points));
        if output.status.signal() == Some(libc::SIGABRT) {
            // The hook prints the requested point immediately before aborting the process.
            let injected = format!("aborting after abort point {points} to exercise recovery");
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                stderr.lines().any(|line| line == injected),
                "{}: a run with an abort after abort point {points} aborts elsewhere\n{stderr}",
                self.label(),
            );
            return Ran::Crashed(Printed::of(&output));
        }
        match output.status.code() {
            Some(0) => Ran::Finished(Printed::of(&output)),
            _ => panic!(
                "{}: a run with an abort after abort point {points} ends with {} or aborts\n{}",
                self.label(),
                output.status,
                String::from_utf8_lossy(&output.stderr)
            ),
        }
    }

    /// Runs the program durably to `file` to its end, and returns what it printed and the breaker
    /// records it started from. A recovered run prints nothing where an earlier process sent the
    /// output its answer and recorded that durably.
    fn recover(&self, file: &Path) -> (Printed, usize) {
        let output = self.run(Some(file), None);
        assert!(
            output.status.success(),
            "{}: recovery from {} fails\n{}",
            self.label(),
            file.display(),
            String::from_utf8_lossy(&output.stderr)
        );
        (Printed::of(&output), restored_breakers(&output))
    }

    fn label(&self) -> String {
        format!("{} at {} workers", self.program.display(), self.workers)
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// How a durable run ended.
enum Ran {
    /// The run aborted, after printing the answer where it got that far.
    Crashed(Printed),
    /// The run ended, and printed the answer where no earlier process over its checkpoint directory
    /// had recorded sending it.
    Finished(Printed),
}

impl Ran {
    fn printed(&self) -> &Printed {
        let (Self::Crashed(printed) | Self::Finished(printed)) = self;
        printed
    }
}

/// What one process over a checkpoint directory printed, and what its recovery logged about the
/// answer.
struct Printed {
    answer: Option<i64>,
    /// Whether the recovered stdout subscription had already released the answer.
    already_sent: bool,
}

impl Printed {
    fn of(output: &Output) -> Self {
        Self {
            answer: printed(output),
            already_sent: String::from_utf8_lossy(&output.stderr)
                .lines()
                .any(|line| line.contains("an earlier run already sent its answer")),
        }
    }
}

/// The one integer a program prints.
fn answer(output: &Output) -> i64 {
    printed(output).unwrap_or_else(|| {
        panic!(
            "a program prints its answer\n{}",
            String::from_utf8_lossy(&output.stdout)
        )
    })
}

/// The integer a process printed, if it printed one.
fn printed(output: &Output) -> Option<i64> {
    let values: Vec<i64> = std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .map(|line| line.parse().expect("an integer line"))
        .collect();
    match values[..] {
        [] => None,
        [answer] => Some(answer),
        ref printed => panic!(
            "a program prints one integer, not {printed:?}\n{}",
            String::from_utf8_lossy(&output.stdout)
        ),
    }
}

/// The breaker records a durable run started from, from the line
/// `durable run starts from K breaker records` it logs.
fn restored_breakers(output: &Output) -> usize {
    let stderr = String::from_utf8_lossy(&output.stderr);
    let restored = stderr
        .lines()
        .find_map(|line| line.split_once("durable run starts from "))
        .and_then(|(_, rest)| rest.split_once(' '))
        .map(|(restored, _)| restored.parse().expect("a count of records"));
    restored.unwrap_or_else(|| panic!("a durable run logs the records it starts from\n{stderr}"))
}

/// An uncrashed run, plain and durable, prints `expected`.
fn check_uncrashed(case: &Case, expected: i64) {
    let plain = case.run(None, None);
    assert!(
        plain.status.success(),
        "{}: the plain run fails",
        case.label()
    );
    assert_eq!(answer(&plain), expected, "{}: the plain run", case.label());
    let file = case.file("uncrashed");
    let (durable, restored) = case.recover(&file);
    assert_eq!(
        durable.answer,
        Some(expected),
        "{}: the uncrashed durable run",
        case.label()
    );
    assert_eq!(
        restored,
        0,
        "{}: a fresh checkpoint directory holds no records",
        case.label()
    );
    // A finished run commits every batch as its committer closes, so a second process over the file
    // restores records whatever the commit interval left undone during the run, and prints nothing.
    let (again, restored) = case.recover(&file);
    assert!(
        restored > 0,
        "{}: a second process over a finished run's checkpoint directory restored no breaker \
         record",
        case.label()
    );
    assert!(
        again.answer.is_none() && again.already_sent,
        "{}: a second process over a finished run's checkpoint directory sends no answer again",
        case.label()
    );
}

/// Checks what a sequence of processes over one checkpoint directory printed: the answer at least
/// once, and every printed answer `expected`. A process that crashes after printing the answer and
/// before recording that durably makes the recovering process print it again.
///
/// A process that ends printing nothing recovered a record of an earlier process sending the
/// answer, and a process that prints the answer recovered no such record. A crashed process that
/// printed nothing is not checked against the record: it can abort before sending the answer.
fn check_printed(case: &Case, expected: i64, runs: &[Ran], sequence: &str) {
    let label = case.label();
    assert!(
        runs.iter().any(|run| run.printed().answer.is_some()),
        "{label}: {sequence} prints no answer"
    );
    for (at, run) in runs.iter().enumerate() {
        let printed = run.printed();
        if let Some(answer) = printed.answer {
            assert_eq!(answer, expected, "{label}: {sequence}");
            assert!(
                !printed.already_sent,
                "{label}: process {at} of {sequence} prints an answer an earlier process recorded \
                 sending"
            );
        } else if let Ran::Finished(_) = run {
            assert!(
                printed.already_sent,
                "{label}: process {at} of {sequence} ends printing nothing, and recovered no \
                 record of an earlier process sending the answer"
            );
        }
    }
}

/// Crash a fresh run at each point and check the recovered answer. With `until_finished`,
/// stop at the first point past the run's end and check that run's answer too.
/// A short run can reach every abort point before the first timed commit. A completed run
/// and a transaction that waited for its commit both guarantee a record to restore.
///
/// `CAMBRA_ABORT_AFTER_POINTS` counts the morsels acknowledged and the pipelines finished on every
/// thread of the run (`crate::interpreter::durability::abort_point`). Each of these programs takes
/// more than [`EARLY_POINTS_THROUGH`] of them at one worker and at four.
fn crash_at_each_point(
    case: &Case,
    expected: i64,
    points: impl Iterator<Item = usize>,
    until_finished: bool,
) {
    let mut crashed = 0;
    let mut restored = 0;
    let mut finished = None;
    for point in points {
        let file = case.file(&format!("crash-{point}"));
        match case.crash(&file, point) {
            before @ Ran::Crashed(_) => {
                crashed += 1;
                let (recovered, records) = case.recover(&file);
                check_printed(
                    case,
                    expected,
                    &[before, Ran::Finished(recovered)],
                    &format!("a crash at point {point} and its recovery"),
                );
                restored += usize::from(records > 0);
            }
            ended @ Ran::Finished(_) => {
                check_printed(
                    case,
                    expected,
                    &[ended],
                    &format!("a run that finished before point {point}"),
                );
                finished.get_or_insert(point);
                if until_finished {
                    break;
                }
            }
        }
    }
    eprintln!(
        "{}: {crashed} runs crashed, {restored} recoveries restored a breaker record, first finished \
         run at point {finished:?}",
        case.label()
    );
    assert!(
        until_finished || finished.is_none(),
        "{}: every early point crashes the run, but it finished before point {:?}",
        case.label(),
        finished
    );
    assert!(
        crashed > 0,
        "{}: the sweep reaches an abort point",
        case.label()
    );
}

#[rstest::rstest]
#[case::loop_sum("loop", LOOP, 55)]
#[case::txn("txn", TXN, 79)]
#[case::txn_map("txn_map", TXN_MAP, 216)]
#[case::txn_repeat("txn_repeat", TXN_REPEAT, 12)]
#[case::txn_fields("txn_fields", TXN_FIELDS, 90)]
#[case::p_plain("p_plain", P_PLAIN, 36)]
#[case::p_comp("p_comp", P_COMP, 99)]
#[case::p_gb("p_gb", P_GB, 360)]
#[case::p_gbcount("p_gbcount", P_GBCOUNT, 29)]
#[case::variants("variants", VARIANTS, 78)]
#[case::ints("ints", INTS, 78)]
#[case::nested("nested", NESTED, 60)]
#[case::nested_accumulator("nested_accumulator", NESTED_ACCUMULATOR, 116)]
#[case::nested_filter("nested_filter", NESTED_FILTER, 35)]
#[case::triple("triple", TRIPLE, 54)]
#[case::loop_filter("loop_filter", LOOP_FILTER, 45)]
#[case::zip("zip", ZIP, 585)]
#[case::loop_zip("loop_zip", LOOP_ZIP, 1200)]
#[case::loop_gb_filter("loop_gb_filter", LOOP_GB_FILTER, 249)]
#[case::transaction_seed("txn_seed", TXN_SEED, 85)]
fn a_crash_at_an_early_step_recovers_the_answer(
    #[case] name: &str,
    #[case] source: &str,
    #[case] expected: i64,
    #[values(1, 4)] workers: usize,
) {
    let case = Case::new(name, source, workers);
    check_uncrashed(&case, expected);
    // A batch becomes durable when a writer waits for it or within the commit interval, so whether
    // an early crash leaves a record depends on timing; `check_uncrashed` restores records
    // without a crash.
    crash_at_each_point(&case, expected, early_points(), false);
}

/// A crash after a transaction committed, and before the answer, leaves a durable breaker record
/// that the next process restores, and that process prints the answer. A transaction store
/// publishes a commit only once a durable batch covers it (`docs/durability.md`, "Transaction validation while
/// a checkpoint commits"), so the second transaction starts only after the first's record is durable, and a crash
/// at some abort point before the answer recovers from it whatever the commit interval does. The
/// points are tried in order until one such crash; a run that finishes first fails the test.
#[test]
fn a_crash_after_a_durable_commit_recovers_from_its_record() {
    let case = Case::new("txn_restored", TXN, 1);
    for point in 1.. {
        let file = case.file(&format!("crash-{point}"));
        let before = case.crash(&file, point);
        let Ran::Crashed(printed) = &before else {
            panic!(
                "{}: the run finished at point {point} with no crash before its answer restoring \
                 a transaction tick after the seed",
                case.label()
            );
        };
        if printed.answer.is_some() {
            continue;
        }
        let output = case.run(Some(&file), None);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success(),
            "{}: recovery failed\n{stderr}",
            case.label()
        );
        let committed = stderr
            .lines()
            .filter_map(|line| {
                line.split_once("restored transaction store at commit tick u")
                    .map(|(_, tick)| tick.parse::<u64>().expect("a commit tick is a UInt"))
            })
            .any(|tick| tick > 0);
        if !committed {
            continue;
        }
        check_printed(
            &case,
            79,
            &[before, Ran::Finished(Printed::of(&output))],
            &format!("a crash at point {point} and its recovery"),
        );
        return;
    }
}

// Disabling the opening poll's retained output on restart exposed both
// cases. Only the writers must wait for a commit before reaching the cut.
// The pure loop may restart cold if it outruns the commit thread. The
// loop_body_at_each_boundary test restores the captured rounds directly.
#[rstest::rstest]
#[case::nested_round(NESTED_ACCUMULATOR, 100, 116, false)]
#[case::seeded_writers(TXN_SEED, 60, 85, true)]
fn retained_output_on_restart(
    #[case] source: &str,
    #[case] point: usize,
    #[case] expected: i64,
    #[case] requires_commit: bool,
) {
    let case = Case::new("retained", source, 1);
    let file = case.file("retained");
    let before = case.crash(&file, point);
    assert!(
        matches!(before, Ran::Crashed(_)),
        "the run must reach the requested cut"
    );
    assert!(
        before.printed().answer.is_none(),
        "the answer must still be pending at the cut"
    );
    let (after, restored) = case.recover(&file);
    if requires_commit {
        assert!(
            restored > 0,
            "the writers cannot pass the cut without durable progress"
        );
    }
    check_printed(
        &case,
        expected,
        &[before, Ran::Finished(after)],
        "retained output on restart",
    );
}

/// `--durable DIR`, the path as the next argument, runs durably as `--durable=DIR` does: the
/// run logs the records it starts from, and the next argument is not taken for the program.
#[test]
fn the_directory_may_follow_the_flag_as_its_own_argument() {
    let case = Case::new("separate_file", LOOP, 1);
    let file = case.file("separate");
    let output = crate::it::cli::command()
        .arg("--durable")
        .arg(&file)
        .arg(&case.program)
        .env("CAMBRA_LOCAL_DOP", case.workers.to_string())
        .env("RUST_MIN_STACK", "67108864")
        .env("RUST_LOG", "cambra::interpreter::durability=info")
        .env_remove("CAMBRA_ABORT_AFTER_POINTS")
        .output()
        .expect("run the command line");
    assert!(output.status.success(), "{output:?}");
    assert_eq!(answer(&output), 55);
    assert_eq!(
        restored_breakers(&output),
        0,
        "a first run restores nothing"
    );
    assert!(file.exists(), "the run writes its checkpoint directory");
}

/// A program that ends within [`EARLY_POINTS_THROUGH`] points crashes at each point until a run
/// finishes. Whether any of its crashes keeps a breaker record depends on whether the commit thread
/// committed a batch before the abort, so this checks only the recovered answers;
/// [`check_uncrashed`] requires a restored record.
#[rstest::rstest]
#[case::gb_filter("gb_filter", GB_FILTER, 41)]
#[case::converse("converse", CONVERSE, 5)]
fn a_crash_at_each_step_of_a_short_run_recovers_the_answer(
    #[case] name: &str,
    #[case] source: &str,
    #[case] expected: i64,
    #[values(1, 4)] workers: usize,
) {
    let case = Case::new(name, source, workers);
    check_uncrashed(&case, expected);
    crash_at_each_point(&case, expected, 1.., true);
}

/// Each process after the first recovers the checkpoint directory and crashes again, counting its
/// points from its own start. A recovered run that ends before its abort point ends the sequence.
#[rstest::rstest]
#[case::txn("txn", TXN, 79)]
#[case::p_gb("p_gb", P_GB, 360)]
#[case::variants("variants", VARIANTS, 78)]
#[case::ints("ints", INTS, 78)]
#[case::nested("nested", NESTED, 60)]
fn repeated_crashes_recover_the_answer(
    #[case] name: &str,
    #[case] source: &str,
    #[case] expected: i64,
    #[values(&[4, 7][..], &[4, 7, 10][..], &[2, 2, 2][..])] crashes: &[usize],
    #[values(1, 4)] workers: usize,
) {
    let case = Case::new(name, source, workers);
    let file = case.file("chain");
    let sequence = format!("crashes at points {crashes:?} and the recovery");
    let mut printed = Vec::new();
    for (at, &point) in crashes.iter().enumerate() {
        match case.crash(&file, point) {
            crashed @ Ran::Crashed(_) => printed.push(crashed),
            finished @ Ran::Finished(_) => {
                assert!(at > 0, "{}: the first run crashes", case.label());
                printed.push(finished);
                check_printed(&case, expected, &printed, &sequence);
                return;
            }
        }
    }
    // A batch becomes durable when a writer waits for it or within the commit interval, so a
    // sequence of crashes that each end sooner leaves the recovery no record. This checks the
    // answers only; `check_uncrashed` requires a restored record.
    let (recovered, _) = case.recover(&file);
    printed.push(Ran::Finished(recovered));
    check_printed(&case, expected, &printed, &sequence);
}

#[rstest::rstest]
#[case::loop_sum("loop", LOOP, 55)]
#[case::txn("txn", TXN, 79)]
#[case::txn_map("txn_map", TXN_MAP, 216)]
#[case::txn_repeat("txn_repeat", TXN_REPEAT, 12)]
#[case::txn_fields("txn_fields", TXN_FIELDS, 90)]
#[case::p_plain("p_plain", P_PLAIN, 36)]
#[case::p_comp("p_comp", P_COMP, 99)]
#[case::p_gb("p_gb", P_GB, 360)]
#[case::p_gbcount("p_gbcount", P_GBCOUNT, 29)]
#[case::variants("variants", VARIANTS, 78)]
#[case::ints("ints", INTS, 78)]
#[case::nested("nested", NESTED, 60)]
#[case::nested_accumulator("nested_accumulator", NESTED_ACCUMULATOR, 116)]
#[case::nested_filter("nested_filter", NESTED_FILTER, 35)]
#[case::triple("triple", TRIPLE, 54)]
#[ignore = "crashes at every point of each run, about 2,100 processes"]
fn a_crash_at_every_step_recovers_the_answer(
    #[case] name: &str,
    #[case] source: &str,
    #[case] expected: i64,
    #[values(1, 4)] workers: usize,
) {
    let case = Case::new(name, source, workers);
    check_uncrashed(&case, expected);
    crash_at_each_point(&case, expected, 1.., true);
}

/// A fresh line after a crash gets a new index. The first print can repeat if its
/// sink checkpoint was still in flight. Once EOF is committed the stream stays closed.
#[rstest::rstest]
fn durable_stdin_continues_after_an_admitted_line(#[values(1, 4)] workers: usize) {
    use std::io::Write;
    let case = Case::new(
        "stdin",
        r#"import std::io::stdin
import std::io::stdout
for line in stdin::lines():
    stdout::writeln("> " + line)"#,
        workers,
    );
    let file = case.file("durable");
    for (n, line) in ["first", "second", "late"].into_iter().enumerate() {
        let output = case.dir.join(format!("stdin-{n}.out"));
        let error = case.dir.join(format!("stdin-{n}.err"));
        let mut child = crate::it::cli::command()
            .arg(format!("--durable={}", file.display()))
            .arg(&case.program)
            .env("RUST_MIN_STACK", "67108864")
            .env("CAMBRA_LOCAL_DOP", workers.to_string())
            .env_remove("CAMBRA_ABORT_AFTER_POINTS")
            .stdin(std::process::Stdio::piped())
            .stdout(std::fs::File::create(&output).unwrap())
            .stderr(std::fs::File::create(&error).unwrap())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        writeln!(input, "{line}").unwrap();
        let _keep_open = (n == 0).then_some(input);
        let deadline = std::time::Instant::now() + PROCESS_DEADLINE;
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if n == 0
                && std::fs::read_to_string(&output)
                    .unwrap()
                    .contains("> first")
            {
                child.kill().unwrap();
                break child.wait().unwrap();
            }
            if std::time::Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                panic!(
                    "stdin step {n} timed out: {}",
                    std::fs::read_to_string(&error).unwrap()
                );
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        };
        let printed = std::fs::read_to_string(&output).unwrap();
        let errors = std::fs::read_to_string(&error).unwrap();
        if n == 0 {
            assert_eq!(
                status.signal(),
                Some(9),
                "the process was killed after printing its admitted input: {errors}"
            );
        } else {
            assert!(status.success(), "stdin step {n}: {errors}");
            if n == 1 {
                assert_eq!(
                    printed.matches("> second").count(),
                    1,
                    "a new line cannot reuse a released position: {printed}"
                );
            } else {
                assert!(
                    printed.is_empty(),
                    "a terminal output cannot reopen on a later invocation: {printed}"
                );
            }
        }
    }
}

#[test]
fn changed_program_cannot_resume_or_damage_the_original() {
    let case = Case::new("identity", "sum([1, 2, 3])", 1);
    let path = case.file("identity");
    let _ = case.recover(&path);
    std::fs::write(&case.program, printing("sum([1, 2, 4])")).unwrap();
    let refused = case.run(Some(&path), None);
    assert!(
        !refused.status.success()
            && String::from_utf8_lossy(&refused.stderr).contains("another program"),
        "a changed program must be refused before recovery"
    );
    std::fs::write(&case.program, printing("sum([1, 2, 3])")).unwrap();
    let (printed, _) = case.recover(&path);
    assert!(
        printed.answer.is_none(),
        "a refused open preserves the original terminal record"
    );
}

#[test]
fn durable_requires_a_directory_and_excludes_control_flags() {
    let case = Case::new("durable-flags", "42", 1);
    for args in [
        vec!["--durable="],
        vec!["--durable", ""],
        vec!["--durable", "--inspect"],
        vec!["--durable=dir", "--control"],
    ] {
        let out = crate::it::cli::command()
            .current_dir(&case.dir)
            .args(&args)
            .arg(&case.program)
            .output()
            .unwrap();
        assert!(
            !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("Usage:"),
            "invalid flags {args:?} must fail before storage opens"
        );
    }
    assert_eq!(
        std::fs::read_dir(&case.dir).unwrap().count(),
        1,
        "a refused command leaves only the input program"
    );
}
