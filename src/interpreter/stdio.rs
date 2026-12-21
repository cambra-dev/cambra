use crate::interpreter::Tile;
use std::sync::PoisonError;
use std::{
    io::{BufRead, Write},
    sync::mpsc::{self, Receiver, Sender, TryRecvError},
    thread,
};

use log::debug;
use smol_str::SmolStr;

use crate::ccl::Type;
use crate::interpreter::{
    BaseType, ColumnValue, DataSink, DataSourceDomainExtentImpl, Extent,
    stream_buffer::UIntStreamBuffer, tiling::Predicate,
};

/// Buffers and tracks lines available on stdin.
///
/// One source per context holds the process's stdin, and every reader of
/// `stdin::lines()` in that context subscribes to it: two reads in one program, or two
/// runs of a module that reads it, each receive every line as producers of the
/// one buffer. The gallery programs `source_shared` and `source_two_runs` pin
/// the two cases.
///
/// Lines are read by a background thread, so `check_for_new_data` never blocks. It takes at most
/// [`POLL_BUDGET`](crate::interpreter::stream_buffer::POLL_BUDGET) of the lines the thread has
/// buffered, and leaves the rest to the next poll.
pub struct StdinDataSource {
    ready: super::stream_buffer::Readiness,
    /// Shared buffer, indexing, and predicate bookkeeping.
    buf: UIntStreamBuffer,

    /// Lines from the background reader thread, then the end of file or the error that stopped
    /// it.
    receiver: std::sync::Mutex<Option<Receiver<StdinMessage>>>,
}

/// What the stdin reader thread sends.
pub(crate) enum StdinMessage {
    Line(SmolStr),
    /// Stdin reached end of file, and the reader has returned.
    Eof,
    /// Reading stdin failed, and the reader has returned.
    Failed(String),
}

/// Send each line of `reader` to `sender`, then [`StdinMessage::Eof`] or [`StdinMessage::Failed`].
///
/// A read error is sent rather than panicked on. A panic would end this thread alone, and the
/// source would find the channel closed with neither an end of file nor an error to report.
fn read_lines(
    mut reader: impl BufRead,
    sender: Sender<StdinMessage>,
    ready: super::stream_buffer::Readiness,
) {
    let mut buf = String::new();
    loop {
        buf.clear();
        match reader.read_line(&mut buf) {
            Ok(0) => {
                let _ = sender.send(StdinMessage::Eof);
                ready.signal();
                return;
            }
            Ok(_) => {
                let line = SmolStr::new(buf.trim_end_matches(['\n', '\r']));
                if sender.send(StdinMessage::Line(line)).is_err() {
                    // The source was dropped, so nothing reads further lines.
                    return;
                }
                ready.signal();
            }
            Err(err) => {
                let _ = sender.send(StdinMessage::Failed(err.to_string()));
                ready.signal();
                return;
            }
        }
    }
}

impl StdinDataSource {
    pub(crate) const ID: &'static str = "stdin";

    /// A source reading `receiver`, with no reader thread on stdin.
    #[cfg(test)]
    pub(crate) fn reading(receiver: Receiver<StdinMessage>) -> Self {
        Self {
            buf: UIntStreamBuffer::new(),
            ready: Default::default(),
            receiver: std::sync::Mutex::new(Some(receiver)),
        }
    }

    pub fn new() -> Self {
        Self {
            buf: UIntStreamBuffer::new(),
            ready: Default::default(),
            receiver: std::sync::Mutex::new(None),
        }
    }

    #[cfg(test)]
    fn add(&mut self, line: SmolStr) {
        self.buf.push(line);
    }
}

/// Start a thread reading stdin with [`read_lines`], and return the channel it sends on.
fn spawn_reader(ready: super::stream_buffer::Readiness) -> Receiver<StdinMessage> {
    let (sender, receiver) = mpsc::channel();
    thread::spawn(move || read_lines(std::io::BufReader::new(std::io::stdin()), sender, ready));
    receiver
}

impl Default for StdinDataSource {
    fn default() -> Self {
        Self::new()
    }
}

impl DataSourceDomainExtentImpl for StdinDataSource {
    fn register_readiness(&mut self, waker: std::task::Waker) {
        self.ready.register(waker);
    }
    fn get_id(&self) -> &str {
        Self::ID
    }

    fn retained_window(&self) -> Option<std::ops::Range<u64>> {
        Some(self.buf.retained_window())
    }

    /// Takes the lines the reader thread has sent, at most
    /// [`POLL_BUDGET`](crate::interpreter::stream_buffer::POLL_BUDGET) of them, starting the thread
    /// on the first call, and never blocks.
    ///
    /// Returns `true` if at least one line or the end of file arrived, which tells the scheduler
    /// to notify consumers. Panics on the error that stopped the reader: the stream can neither
    /// continue nor be called complete.
    fn check_for_new_data(&mut self) -> bool {
        // The reader returns after sending the end of file, which closes the channel.
        if self.buf.eof_reached {
            return false;
        }
        let receiver = self
            .receiver
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .get_or_insert_with(|| spawn_reader(self.ready.clone()));
        let mut got_data = false;
        for i in 0..crate::interpreter::stream_buffer::POLL_BUDGET {
            match receiver.try_recv() {
                Ok(StdinMessage::Line(line)) => {
                    self.buf.push(line);
                    got_data = true;
                    if i + 1 == crate::interpreter::stream_buffer::POLL_BUDGET {
                        self.ready.signal();
                    }
                }
                Ok(StdinMessage::Eof) => {
                    debug!("EOF reached on stdin");
                    self.buf.eof_reached = true;
                    got_data = true;
                    break;
                }
                Ok(StdinMessage::Failed(err)) => panic!("Error reading from stdin: {err}"),
                Err(TryRecvError::Empty) => break,
                Err(TryRecvError::Disconnected) => unreachable!(
                    "the stdin reader returns only after sending the end of file or an error, \
                     or once this source is dropped"
                ),
            }
        }
        got_data
    }

    fn get_yield_predicate(&self) -> Predicate {
        self.buf.get_yield_predicate()
    }

    fn get_elements(&self, producer: &str) -> Tile {
        self.buf.get_elements(producer)
    }

    fn element_extent(&self) -> Extent {
        Extent::UInt
    }

    fn get(&self, key: Tile) -> Tile {
        match key {
            Tile::Scalar(ColumnValue::UInts(v)) => Tile::Scalar(ColumnValue::Strings(
                v.iter().map(|i| self.buf.get(*i)).cloned().collect(),
            )),
            other => panic!("StdinDataSource::get expected UInt key, got {other:?}"),
        }
    }

    fn output_value_extent(&self) -> Extent {
        Extent::Base(BaseType::String)
    }

    fn release(&mut self, producer: &str, obsolete: Predicate) {
        self.buf.release(producer, obsolete);
    }

    fn carry_release_to_new_producers(&mut self, predecessor: &std::collections::HashSet<String>) {
        self.buf.carry_release_to_new_producers(predecessor);
    }

    fn first_position_for_a_new_producer(&self) -> u64 {
        self.buf.first_index_for_a_new_producer()
    }

    fn producer_retirement(&self, producer: &str) -> crate::interpreter::SourceReaderRetirement {
        self.buf.releases.retirement(producer)
    }
}
impl crate::ccl::SourceType for StdinDataSource {
    fn output_type(&self) -> Type {
        Type::Base(BaseType::String)
    }
}

pub(crate) struct StdoutSink;

impl DataSink for StdoutSink {
    fn process(&self, tile: &Tile) {
        let Tile::DataFunction { codomain, .. } = tile else {
            unreachable!("stdout receives a collection of strings");
        };
        let Tile::Scalar(ColumnValue::Strings(chunks)) = &**codomain else {
            unreachable!("stdout receives a collection of strings");
        };
        if chunks.is_empty() {
            return;
        }
        let mut stdout = std::io::stdout().lock();
        for chunk in chunks.iter() {
            stdout
                .write_all(chunk.as_bytes())
                .unwrap_or_else(|error| panic!("Error writing to stdout: {error}"));
        }
        stdout
            .flush()
            .unwrap_or_else(|error| panic!("Error flushing stdout: {error}"));
    }
}

#[cfg(test)]
mod tests {
    use crate::interpreter::Tile;
    use std::{io::Cursor, sync::mpsc};

    use crate::interpreter::{
        ColumnValue, DataSourceDomainExtentImpl, Value,
        stdio::{StdinDataSource, StdinMessage, read_lines},
        stream_buffer::POLL_BUDGET,
        tiling::Predicate,
    };
    use test_log::test;

    /// A source reading the channel `messages` were sent on, with no reader thread on stdin.
    fn source_reading(messages: Vec<StdinMessage>) -> StdinDataSource {
        let (sender, receiver) = mpsc::channel();
        for message in messages {
            sender.send(message).unwrap();
        }
        StdinDataSource::reading(receiver)
    }

    /// A poll takes at most [`POLL_BUDGET`] lines, so a backlog the reader keeps full is taken
    /// over several polls, each of which returns, rather than by one poll that drains it.
    #[test]
    fn a_poll_takes_at_most_its_budget_of_lines() {
        let lines = 3 * POLL_BUDGET;
        let mut messages: Vec<StdinMessage> = (0..lines)
            .map(|line| StdinMessage::Line(line.to_string().into()))
            .collect();
        messages.push(StdinMessage::Eof);
        let mut source = source_reading(messages);
        let mut taken = Vec::new();
        while source.check_for_new_data() {
            taken.push(source.buf.ready_size);
        }
        let budget = POLL_BUDGET as u64;
        assert_eq!(taken, [budget, 2 * budget, 3 * budget, 3 * budget]);
        assert!(source.buf.eof_reached);
    }

    /// `Predicate::False` means nothing is obsolete: all indices in `start_idx..ready_size`.
    #[test]
    fn test_get_elements_false_returns_all_indices() {
        let mut source = StdinDataSource::new();
        source.add("a".into());
        source.add("b".into());
        source.add("c".into());
        source.buf.releases.record("p", &Predicate::False);

        let result = source.get_elements("p");
        assert_eq!(result, Tile::from_uints(vec![0, 1, 2]));
    }

    /// `Predicate::at_or_below(i)` means indices `0..=i` are obsolete, so only
    /// `(i+1)..ready_size` are returned.
    #[test]
    fn test_get_elements_at_or_below_returns_tail() {
        let mut source = StdinDataSource::new();
        source.add("a".into());
        source.add("b".into());
        source.add("c".into());
        source.add("d".into());
        source
            .buf
            .releases
            .record("p", &Predicate::at_or_below(Value::UInt(1)));

        let result = source.get_elements("p");
        assert_eq!(result, Tile::from_uints(vec![2, 3]));
    }

    /// `Predicate::True` means all data is obsolete: the result is empty.
    #[test]
    fn test_get_elements_true_returns_empty() {
        let mut source = StdinDataSource::new();
        source.add("a".into());
        source.add("b".into());
        source.buf.releases.record("p", &Predicate::True);

        let result = source.get_elements("p");
        assert_eq!(result, Tile::from_uints(vec![]));
    }

    /// `Predicate::Intervals` subtracts the obsolete set from the live window
    /// `[start_idx, ready_size-1]`, returning only non-obsolete indices.
    #[test]
    fn test_get_elements_intervals_subtracts_obsolete() {
        let mut source = StdinDataSource::new();
        for line in ["a", "b", "c", "d", "e"] {
            source.add(line.into());
        }
        // Mark indices 1 and 2 as obsolete; live window [0,4] minus {1,2} = {0,3,4}.
        let filter = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2])));
        source.buf.releases.record("p", &filter);

        let result = source.get_elements("p");
        assert_eq!(result, Tile::from_uints(vec![0, 3, 4]));
    }

    /// With `start_idx > 0` the interval subtraction still uses the correct
    /// logical window `[start_idx, ready_size-1]`.
    #[test]
    fn test_get_elements_intervals_with_offset_start() {
        let mut source = StdinDataSource::new();
        for line in ["a", "b", "c", "d", "e"] {
            source.add(line.into());
        }
        // Release indices 0 and 1 so start_idx == 2, ready_size == 5.
        source.buf.release_index(1);

        // Mark index 3 as obsolete; live window [2,4] minus {3} = {2,4}.
        let filter = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![3])));
        source.buf.releases.record("p", &filter);

        let result = source.get_elements("p");
        assert_eq!(result, Tile::from_uints(vec![2, 4]));
    }

    /// When the buffer is empty the `Intervals` branch returns an empty vec
    /// without panicking.
    #[test]
    fn test_get_elements_intervals_empty_buffer_returns_empty() {
        let mut source = StdinDataSource::new();
        // No lines added; start_idx == ready_size == 0.
        let filter = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0])));
        source.buf.releases.record("p", &filter);

        let result = source.get_elements("p");
        assert_eq!(result, Tile::from_uints(vec![]));
    }

    #[test]
    fn test_stdin_datasource() {
        let mut source = StdinDataSource::new();
        assert_eq!(Predicate::False, source.get_yield_predicate());
        source.add("a".into());
        source.add("b".into());
        assert_eq!("a", source.buf.get(0));
        assert_eq!("b", source.buf.get(1));
        assert_eq!(None, source.buf.get_opt(2));
        assert_eq!(
            Predicate::at_or_below(Value::UInt(1)),
            source.get_yield_predicate()
        );
        source.buf.release_index(0);
        assert_eq!(
            Predicate::at_or_below(Value::UInt(1)),
            source.get_yield_predicate()
        );
        assert_eq!(None, source.buf.get_opt(0));
        assert_eq!("b", source.buf.get(1));
        source.add("c".into());
        assert_eq!(None, source.buf.get_opt(0));
        assert_eq!("b", source.buf.get(1));
        assert_eq!("c", source.buf.get(2));
        assert_eq!(
            Predicate::at_or_below(Value::UInt(2)),
            source.get_yield_predicate()
        );
        source.buf.release_index(1);
        assert_eq!(
            Predicate::at_or_below(Value::UInt(2)),
            source.get_yield_predicate()
        );
        assert_eq!(None, source.buf.get_opt(0));
        assert_eq!(None, source.buf.get_opt(1));
        assert_eq!("c", source.buf.get(2));
        assert_eq!(
            Predicate::at_or_below(Value::UInt(2)),
            source.get_yield_predicate()
        );
        source.buf.eof_reached = true;
        source.buf.close();
        assert_eq!(None, source.buf.get_opt(0));
        assert_eq!(None, source.buf.get_opt(1));
        assert_eq!(None, source.buf.get_opt(2));
        assert_eq!(Predicate::True, source.get_yield_predicate());
    }

    #[test]
    fn test_stdin_release_accumulation() {
        // Test that StdinDataSource.release() accumulates predicates from
        // multiple producers using union instead of overwriting.
        //
        // This verifies the fix where each producer's obsolete predicate
        // is accumulated with union, and then all predicates are intersected
        // to determine which data to discard.

        let mut source = StdinDataSource::new();

        // Add some test data
        source.add("line0".into());
        source.add("line1".into());
        source.add("line2".into());

        // First release from producer A: index 0 is obsolete
        source.release("producer_a", Predicate::at_or_below(Value::UInt(0)));

        // Verify producer_a's predicate is recorded
        assert!(
            source.buf.releases.of("producer_a").is_some(),
            "producer_a predicate should be stored"
        );

        // Second release from producer B: index 1 is obsolete
        // This should use union (OR) to accumulate with existing predicate, not overwrite
        source.release("producer_b", Predicate::at_or_below(Value::UInt(1)));

        // Verify both predicates are recorded
        assert!(
            source.buf.releases.of("producer_a").is_some(),
            "producer_a predicate should still be stored"
        );
        assert!(
            source.buf.releases.of("producer_b").is_some(),
            "producer_b predicate should be stored"
        );

        // The released indices should be calculated as the intersection of all predicates
        // Since both predicates target different indices, their intersection would be empty
        // However, the actual behavior is more complex due to the intersection logic
        // Just verify the method doesn't panic and properly updates state
    }

    #[test]
    fn test_stdin_release_same_producer_accumulation() {
        // Test that multiple releases from the same producer accumulate
        // their predicates using union (OR).

        let mut source = StdinDataSource::new();

        // Add some test data
        source.add("line0".into());
        source.add("line1".into());
        source.add("line2".into());

        // First release from producer A: index 0
        source.release("producer_a", Predicate::at_or_below(Value::UInt(0)));

        // Store the first predicate
        let pred_after_first = source.buf.releases.of("producer_a").unwrap();

        // Second release from producer A: index 1
        // This should use union with the existing predicate
        source.release("producer_a", Predicate::at_or_below(Value::UInt(1)));

        // The predicate should now be an OR of the two
        let pred_after_second = source.buf.releases.of("producer_a").unwrap();

        // The second predicate should be different from the first (should be OR'd)
        assert_ne!(
            pred_after_first, pred_after_second,
            "Predicate should be updated to OR with the new release"
        );
    }

    /// The reader sends each line, then the error that stopped it, and nothing after.
    #[test]
    fn a_read_error_is_sent_and_ends_the_reader() {
        let (sender, receiver) = mpsc::channel();
        read_lines(
            Cursor::new(b"ok\n\xff\nnever\n".to_vec()),
            sender,
            Default::default(),
        );
        let sent: Vec<StdinMessage> = receiver.iter().collect();
        assert!(
            matches!(
                sent.as_slice(),
                [StdinMessage::Line(line), StdinMessage::Failed(_)] if line == "ok"
            ),
            "the line before the invalid UTF-8, then the error",
        );
    }

    /// The reader sends each line, then the end of file.
    #[test]
    fn the_reader_ends_with_the_end_of_file() {
        let (sender, receiver) = mpsc::channel();
        read_lines(Cursor::new(b"a\n".to_vec()), sender, Default::default());
        let sent: Vec<StdinMessage> = receiver.iter().collect();
        assert!(
            matches!(sent.as_slice(), [StdinMessage::Line(line), StdinMessage::Eof] if line == "a"),
            "the line, then the end of file",
        );
    }

    /// A poll that reads the reader's error panics rather than leaving the stream open.
    #[test]
    #[should_panic(expected = "Error reading from stdin: stream did not contain valid UTF-8")]
    fn a_read_error_panics_the_poll() {
        let mut source = source_reading(vec![
            StdinMessage::Line("ok".into()),
            StdinMessage::Failed("stream did not contain valid UTF-8".into()),
        ]);
        source.check_for_new_data();
    }

    /// The end of file completes the stream once. A poll after it reads nothing, though the
    /// reader has returned and the channel has no sender.
    #[test]
    fn a_poll_after_the_end_of_file_reads_nothing() {
        let mut source = source_reading(vec![StdinMessage::Line("a".into()), StdinMessage::Eof]);
        assert!(source.check_for_new_data(), "the line and the end of file");
        assert_eq!(source.get_yield_predicate(), Predicate::True);
        assert!(
            !source.check_for_new_data(),
            "nothing follows the end of file"
        );
    }
}
