//! The `cambra` command line, run as the package's own executable, and the lifetime of the
//! processes a test spawns.
//!
//! A test spawns `target/<profile>/cambra`, which `cargo test` builds because the package has an
//! integration-test target (`tests/cli.rs`). `cargo test --lib` builds no executable: a run that
//! passes it finds the one an earlier build of the same profile left, and [`executable`] panics
//! when there is none or when a source it compiles from changed since.

use std::{
    collections::HashMap,
    fs::{self, File},
    net::TcpStream,
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Output},
    sync::{
        OnceLock,
        atomic::{AtomicU64, Ordering},
    },
    thread,
    time::{Duration, Instant, SystemTime},
};

/// The `cambra` executable of this test build's profile: in the directory above `deps/`, which
/// holds this test executable. Panics when there is none, or when a source it compiles from
/// changed after it was built ([`assert_current`]).
pub(crate) fn executable() -> PathBuf {
    static EXECUTABLE: OnceLock<PathBuf> = OnceLock::new();
    EXECUTABLE.get_or_init(find_executable).clone()
}

fn find_executable() -> PathBuf {
    let test_executable = std::env::current_exe().expect("the test executable has a path");
    let mut dir = test_executable
        .parent()
        .expect("the test executable is in a directory")
        .to_path_buf();
    if dir.ends_with("deps") {
        dir.pop();
    }
    let path = dir.join(format!("cambra{}", std::env::consts::EXE_SUFFIX));
    assert!(
        path.is_file(),
        "no `cambra` executable at {}: `cargo test --lib` does not build it. Run \
         `cargo it <name>`, which builds it, or `cargo test` without `--lib`.",
        path.display()
    );
    assert_current(
        &path,
        &dir.join("deps"),
        Path::new(env!("CARGO_MANIFEST_DIR")),
    );
    path
}

/// The libraries the executable links whose sources are this repository's.
const LOCAL_LIBRARIES: [&str; 3] = ["cambra", "chl_parser", "cambra_lsp"];

/// Panics when a source of `executable` changed after it was built, which is what a run that
/// builds no executable sees: `cargo test --lib` runs the one an earlier build left.
///
/// The sources are the files the dependency file of each library it links lists, relative to the
/// workspace `root`: `<library>-<hash>.d` in `deps`, beside the `lib<library>-<hash>.rlib` it
/// describes. Of each library, the executable linked the newest built no later than it. A file
/// only the test build compiles is in none of these lists, so editing one does not count.
fn assert_current(executable: &Path, deps: &Path, root: &Path) {
    let built = modified(executable).expect("the executable has a modification time");
    let mut linked: HashMap<&str, (SystemTime, PathBuf)> = HashMap::new();
    for entry in fs::read_dir(deps).expect("read the build's `deps` directory") {
        let rlib = entry.expect("read a `deps` entry").path();
        let Some(stem) = rlib
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(|name| name.strip_prefix("lib")?.strip_suffix(".rlib"))
        else {
            continue;
        };
        let Some((name, _hash)) = stem.rsplit_once('-') else {
            continue;
        };
        let Some(&library) = LOCAL_LIBRARIES.iter().find(|&&library| library == name) else {
            continue;
        };
        let Some(at) = modified(&rlib).filter(|at| *at <= built) else {
            continue;
        };
        if linked.get(library).is_none_or(|(newest, _)| at > *newest) {
            linked.insert(library, (at, deps.join(format!("{stem}.d"))));
        }
    }
    for (_, dependency_file) in linked.into_values() {
        let Ok(rules) = fs::read_to_string(&dependency_file) else {
            continue;
        };
        // Each source is also a rule of its own with no prerequisites, `path:`. A source outside
        // the workspace is an absolute path: a registry crate's, which no edit here changes.
        let sources = rules
            .lines()
            .filter(|line| !line.starts_with('#'))
            .filter_map(|line| line.strip_suffix(':'))
            .filter(|path| !path.starts_with('/'));
        for source in sources {
            let source = root.join(source.replace("\\ ", " "));
            assert!(
                modified(&source).is_none_or(|at| at <= built),
                "the `cambra` executable at {} is older than {}, which it compiles from: this run \
                 did not build it, as `cargo test --lib` does not. Run `cargo it <name>`, which \
                 builds it, or `cargo test` without `--lib`.",
                executable.display(),
                source.display()
            );
        }
    }
}

fn modified(path: &Path) -> Option<SystemTime> {
    fs::metadata(path).and_then(|meta| meta.modified()).ok()
}

/// `cambra`, with no arguments yet.
pub(crate) fn command() -> Command {
    Command::new(executable())
}

/// A unique directory for staged source, input and captured output.
pub(crate) struct ScratchDir(PathBuf);

impl ScratchDir {
    pub(crate) fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let dir = std::env::temp_dir().join(format!(
                "cambra-cli-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed),
            ));
            match fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create scratch directory: {e}"),
            }
        }
    }

    pub(crate) fn path(&self) -> &Path {
        &self.0
    }

    pub(crate) fn write(&self, name: &str, content: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, content).expect("write scratch file");
        path
    }

    pub(crate) fn create(&self, name: &str) -> File {
        File::create(self.0.join(name)).expect("create scratch file")
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A child that is killed and reaped before its scratch directory is removed, also on panic.
pub(crate) struct RunningProgram {
    pub(crate) child: Child,
    pub(crate) dir: ScratchDir,
}

impl RunningProgram {
    pub(crate) fn spawn(command: &mut Command, dir: ScratchDir) -> Self {
        let child = command.spawn().expect("spawn cambra");
        Self { child, dir }
    }

    /// Wait for the program to exit, bounded even if a regression leaves a source live.
    pub(crate) fn wait_for_exit(&mut self, within: Duration) -> ExitStatus {
        let deadline = Instant::now() + within;
        loop {
            if let Some(status) = self.child.try_wait().expect("wait on cambra") {
                return status;
            }
            assert!(
                Instant::now() < deadline,
                "the program did not exit within {within:?}\n{}",
                self.stderr(),
            );
            thread::sleep(Duration::from_millis(20));
        }
    }

    pub(crate) fn wait_for_success(&mut self, within: Duration) {
        let status = self.wait_for_exit(within);
        assert!(
            status.success(),
            "cambra exited with {status}\n{}",
            self.stderr()
        );
    }

    /// A port opened by this program is ready for requests.
    pub(crate) fn wait_for_port(&mut self, port: u16, within: Duration) {
        let deadline = Instant::now() + within;
        loop {
            if let Some(status) = self.child.try_wait().expect("wait on cambra") {
                panic!(
                    "cambra exited with {status} before opening port {port}\n{}",
                    self.stderr()
                );
            }
            if TcpStream::connect(("127.0.0.1", port)).is_ok() {
                return;
            }
            assert!(
                Instant::now() < deadline,
                "port {port} never opened\n{}",
                self.stderr(),
            );
            thread::sleep(Duration::from_millis(20));
        }
    }

    fn stderr(&self) -> String {
        fs::read_to_string(self.dir.path().join("stderr")).unwrap_or_default()
    }
}

impl Drop for RunningProgram {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Run a finite command line and capture both streams. Files let the child write without
/// waiting for the parent to drain a pipe.
pub(crate) fn run_output(command: Command, dir: ScratchDir, input: &str) -> Output {
    run_output_within(command, dir, input, Duration::from_secs(30))
}

/// The limit covers startup, compilation and all input through process exit.
pub(crate) fn run_output_within(
    mut command: Command,
    dir: ScratchDir,
    input: &str,
    limit: Duration,
) -> Output {
    command
        .stdin(File::open(dir.write("stdin", input)).expect("open stdin"))
        .stdout(dir.create("stdout"))
        .stderr(dir.create("stderr"));
    let mut program = RunningProgram::spawn(&mut command, dir);
    let status = program.wait_for_exit(limit);
    Output {
        status,
        stdout: fs::read(program.dir.path().join("stdout")).expect("read stdout"),
        stderr: fs::read(program.dir.path().join("stderr")).expect("read stderr"),
    }
}

/// Compare complete stdout rows without imposing an order.
pub(crate) fn assert_stdout_lines(stdout: &[u8], expected: &[&str]) {
    let mut actual: Vec<_> = std::str::from_utf8(stdout)
        .expect("stdout is UTF-8")
        .split_inclusive('\n')
        .collect();
    actual.sort_unstable();
    let mut expected: Vec<_> = expected.iter().map(|line| format!("{line}\n")).collect();
    expected.sort_unstable();
    assert_eq!(actual, expected);
}

mod tests {
    use super::{ScratchDir, assert_current};
    use std::fs::File;
    use std::path::Path;
    use std::time::{Duration, SystemTime};

    /// A build directory holding an executable built at a fixed time, and the workspace `root`
    /// its libraries' dependency files resolve against.
    struct Build {
        dir: ScratchDir,
    }

    impl Build {
        const BUILT: u64 = 1_700_000_000;

        fn new() -> Self {
            let build = Self {
                dir: ScratchDir::new(),
            };
            std::fs::create_dir_all(build.dir.path().join("deps")).unwrap();
            std::fs::create_dir_all(build.dir.path().join("root/src")).unwrap();
            build.file("cambra", 0);
            build
        }

        /// Writes `path` under the build directory, modified `offset` seconds after the
        /// executable was built.
        fn file(&self, path: &str, offset: i64) {
            let path = self.dir.path().join(path);
            std::fs::write(&path, "").unwrap();
            let at = SystemTime::UNIX_EPOCH + Duration::from_secs(Self::BUILT);
            let at = if offset < 0 {
                at - Duration::from_secs(offset.unsigned_abs())
            } else {
                at + Duration::from_secs(offset.unsigned_abs())
            };
            File::options()
                .write(true)
                .open(&path)
                .unwrap()
                .set_modified(at)
                .unwrap();
        }

        /// The library `lib<stem>.rlib`, built `offset` seconds after the executable, whose
        /// dependency file lists `sources`.
        fn library(&self, stem: &str, offset: i64, sources: &[&str]) {
            self.file(&format!("deps/lib{stem}.rlib"), offset);
            let mut rules = format!("{stem}.rlib: {}\n\n", sources.join(" "));
            for source in sources {
                rules.push_str(&format!("{source}:\n"));
            }
            std::fs::write(self.dir.path().join(format!("deps/{stem}.d")), rules).unwrap();
        }

        fn check(&self) {
            let dir = self.dir.path();
            assert_current(&dir.join("cambra"), &dir.join("deps"), &dir.join("root"));
        }
    }

    fn source(path: &str) -> String {
        Path::new("root").join(path).to_str().unwrap().to_owned()
    }

    /// A run that builds no executable finds one older than an edited source.
    #[test]
    #[should_panic(expected = "is older than")]
    fn a_source_edited_after_the_executable_was_built_fails_the_check() {
        let build = Build::new();
        build.file(&source("src/lib.rs"), 1);
        build.library("cambra-1", -1, &["src/lib.rs"]);
        build.check();
    }

    /// The executable does not compile a file only the test build does, so editing one leaves
    /// it current.
    #[test]
    fn a_file_only_the_test_build_compiles_does_not_count() {
        let build = Build::new();
        build.file(&source("src/lib.rs"), -2);
        build.file(&source("src/tests.rs"), 1);
        build.library("cambra-1", -1, &["src/lib.rs"]);
        build.check();
    }

    /// A library built after the executable, with other features, is not the one it linked.
    #[test]
    fn a_library_built_after_the_executable_does_not_count() {
        let build = Build::new();
        build.file(&source("src/lib.rs"), -2);
        build.file(&source("src/feature.rs"), 1);
        build.library("cambra-1", -1, &["src/lib.rs"]);
        build.library("cambra-2", 5, &["src/lib.rs", "src/feature.rs"]);
        build.check();
    }
}
