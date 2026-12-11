//! The observation log for one process (`docs/durability.md`, "The observation log").
//!
//! An entry is a key and the bytes its observation point needs to recover the observation
//! at that key. The log assigns each entry the next log sequence number and does not
//! assign that number again. A commit syncs every entry and drop taken since the previous
//! commit, in one write, then replaces the record of the sequence number through which
//! that prefix is durable. The record is durable once the directory entry that names it
//! is synced. Recovery reads the prefix and truncates a torn tail. The next entry takes
//! the sequence number of an entry the crash lost. A record or a prefix that does not
//! parse refuses recovery.
//!
//! An output produced when [`ObservationLog::appended_through`] was `b` escapes once
//! [`ObservationLog::escapes`] is true of `b`. One commit releases every output waiting
//! on that write.
//!
//! A process takes the directory's exclusive lock before recovery and holds it until the
//! log is dropped. A second open of the directory fails.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

const MAGIC: &[u8; 4] = b"CMOL";
const VERSION: u32 = 1;
const TAG_ENTRY: u8 = 1;
const TAG_DROP: u8 = 2;
const META: &str = "durable";
const DATA: &str = "data";
const LOCK: &str = "lock";

/// A log sequence number.
///
/// The first entry takes [`Lsn::FIRST`]. An empty log is durable through that same
/// value: every entry before it is persisted, and there is none.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lsn(u64);

impl Lsn {
    /// The sequence number of the first entry, and the durable point of an empty log.
    pub const FIRST: Lsn = Lsn(1);

    /// The number recorded in the log.
    pub const fn get(self) -> u64 {
        self.0
    }

    fn checked_next(self) -> Option<Lsn> {
        self.0.checked_add(1).map(Lsn)
    }
}

impl std::fmt::Display for Lsn {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// One observation the log holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The sequence number assigned when the observation was taken.
    pub lsn: Lsn,
    /// The observation's key. The observation point chooses it.
    pub key: Vec<u8>,
    /// The bytes the observation point needs to recover the observation.
    pub payload: Vec<u8>,
}

/// A failure of the observation log.
#[derive(Debug)]
pub enum LogError {
    /// A filesystem operation failed.
    Io(io::Error),
    /// Another open log holds the directory.
    HeldByAnotherProcess,
    /// `append` named a key the log already holds.
    DuplicateKey,
    /// `append` named a key whose entry was dropped.
    SpentKey,
    /// `drop_key` named a key the log does not hold.
    AbsentKey,
    /// A sequence number or a length did not fit.
    Exhausted,
    /// The durable prefix is not a well-formed log.
    Corrupt(&'static str),
}

impl std::fmt::Display for LogError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LogError::Io(error) => write!(f, "{error}"),
            LogError::HeldByAnotherProcess => write!(f, "observation log lock is held"),
            LogError::DuplicateKey => write!(f, "observation key is already in the log"),
            LogError::SpentKey => write!(f, "observation key was dropped"),
            LogError::AbsentKey => write!(f, "observation key is not in the log"),
            LogError::Exhausted => write!(f, "observation log sequence space is exhausted"),
            LogError::Corrupt(detail) => write!(f, "observation log is corrupt: {detail}"),
        }
    }
}

impl std::error::Error for LogError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            LogError::Io(error) => Some(error),
            _ => None,
        }
    }
}

impl From<io::Error> for LogError {
    fn from(error: io::Error) -> Self {
        LogError::Io(error)
    }
}

enum Pending {
    Append(Entry),
    Drop(Vec<u8>),
}

struct Inner {
    dir: PathBuf,
    data: File,
    durable_through: Lsn,
    next_lsn: Lsn,
    durable_offset: u64,
    // The record last renamed into place. It matches `durable_through` once the directory
    // entry is synced. A retry syncs that entry before it shortens the data file:
    // shortening first deletes bytes the renamed record already names.
    renamed_through: Lsn,
    renamed_offset: u64,
    entries: BTreeMap<Lsn, Entry>,
    by_key: HashMap<Vec<u8>, Lsn>,
    dropped: HashSet<Vec<u8>>,
    pending: Vec<Pending>,
    #[cfg(test)]
    dir_sync_faults: u32,
    #[cfg(test)]
    data_write_faults: u32,
    // Held open for the value's life. The field is otherwise unread: dropping it
    // releases the exclusive lock. It is declared last so it outlives the data file.
    #[allow(dead_code)]
    lock: File,
}

/// The observation log of one run, held by one process.
///
/// `open` takes the directory's exclusive lock before it reads. The lock is released
/// when this value is dropped. Dropping does not commit: an entry not yet committed
/// is lost, and its sequence number is the next one a later open assigns.
pub struct ObservationLog {
    inner: Mutex<Inner>,
}

impl ObservationLog {
    /// Recovers the durable prefix in `dir`, creating the log when the directory is empty.
    ///
    /// Fails when another process holds the log, and when the durable prefix does not
    /// parse. Bytes past the prefix are discarded.
    pub fn open(dir: &Path) -> Result<Self, LogError> {
        fs::create_dir_all(dir)?;
        let lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(dir.join(LOCK))?;
        match lock.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => return Err(LogError::HeldByAnotherProcess),
            Err(TryLockError::Error(error)) => return Err(LogError::Io(error)),
        }

        let (durable_through, durable_offset) = read_meta(dir)?;
        if (durable_offset == 0) != (durable_through == Lsn::FIRST) {
            return Err(LogError::Corrupt("durable prefix does not match its end"));
        }
        let mut data = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(dir.join(DATA))?;
        let len = data.metadata()?.len();
        if len < durable_offset {
            return Err(LogError::Corrupt(
                "durable prefix extends past the data file",
            ));
        }
        if len > durable_offset {
            data.set_len(durable_offset)?;
        }
        data.seek(SeekFrom::Start(0))?;
        let mut bytes = vec![0; usize::try_from(durable_offset).map_err(|_| LogError::Exhausted)?];
        if durable_offset > 0 {
            data.read_exact(&mut bytes)?;
        }
        let prefix = parse(&bytes)?;
        if prefix
            .entries
            .keys()
            .any(|lsn| *lsn < Lsn::FIRST || *lsn >= durable_through)
        {
            return Err(LogError::Corrupt("entry lies outside the durable prefix"));
        }

        Ok(ObservationLog {
            inner: Mutex::new(Inner {
                dir: dir.to_path_buf(),
                data,
                durable_through,
                next_lsn: durable_through,
                durable_offset,
                renamed_through: durable_through,
                renamed_offset: durable_offset,
                entries: prefix.entries,
                by_key: prefix.by_key,
                dropped: prefix.dropped,
                pending: Vec::new(),
                #[cfg(test)]
                dir_sync_faults: 0,
                #[cfg(test)]
                data_write_faults: 0,
                lock,
            }),
        })
    }

    /// Appends an observation and returns its sequence number.
    ///
    /// The entry is held in this process and is not durable until [`commit`](Self::commit).
    /// `payload` is stored as given. An empty payload is the record that a position was
    /// taken when the system the source reads still holds the element.
    pub fn append(&self, key: &[u8], payload: &[u8]) -> Result<Lsn, LogError> {
        let mut inner = self.lock();
        if inner.dropped.contains(key) {
            return Err(LogError::SpentKey);
        }
        if inner.by_key.contains_key(key) {
            return Err(LogError::DuplicateKey);
        }
        let lsn = inner.next_lsn;
        inner.next_lsn = lsn.checked_next().ok_or(LogError::Exhausted)?;
        let entry = Entry {
            lsn,
            key: key.to_vec(),
            payload: payload.to_vec(),
        };
        inner.by_key.insert(entry.key.clone(), lsn);
        inner.entries.insert(lsn, entry.clone());
        inner.pending.push(Pending::Append(entry));
        Ok(lsn)
    }

    /// Drops the entry at `key`.
    ///
    /// The sequence number stays assigned, and a later append of `key` is refused. The
    /// drop survives a crash only once [`commit`](Self::commit) has persisted it. The
    /// caller persists the summary that replaces the entry before that commit: a crash
    /// before the commit returns the entry.
    pub fn drop_key(&self, key: &[u8]) -> Result<(), LogError> {
        let mut inner = self.lock();
        if inner.dropped.contains(key) || !inner.by_key.contains_key(key) {
            return Err(LogError::AbsentKey);
        }
        let lsn = inner.by_key.remove(key).expect("the key was present");
        inner.entries.remove(&lsn);
        inner.dropped.insert(key.to_vec());
        inner
            .pending
            .retain(|pending| !matches!(pending, Pending::Append(entry) if entry.key == key));
        inner.pending.push(Pending::Drop(key.to_vec()));
        Ok(())
    }

    /// Persists every entry and drop taken since the previous commit, in one write.
    ///
    /// `Ok` means the prefix is durable through the returned sequence number, which is
    /// [`appended_through`](Self::appended_through) when the commit wrote a tail. The
    /// record is durable once the directory entry that names it is synced. A commit that
    /// fails after the rename leaves that record for the retry: the retry syncs the
    /// directory entry and does not write the tail again. A commit with nothing pending
    /// and no renamed record waiting for that sync leaves the prefix where it is.
    pub fn commit(&self) -> Result<Lsn, LogError> {
        let mut inner = self.lock();
        inner.finish_directory_sync()?;
        if inner.pending.is_empty() {
            return Ok(inner.durable_through);
        }
        let frames = encode(&inner.pending)?;
        let new_offset = inner
            .durable_offset
            .checked_add(u64::try_from(frames.len()).map_err(|_| LogError::Exhausted)?)
            .ok_or(LogError::Exhausted)?;
        let new_through = inner.next_lsn;
        // Armed only when a test is checking that a retry does not rewrite a record
        // that was already renamed. Firing after `set_len` would delete that prefix.
        #[cfg(test)]
        if inner.data_write_faults > 0 {
            inner.data_write_faults -= 1;
            return Err(LogError::Io(io::Error::other("injected data write fault")));
        }
        debug_assert_eq!(inner.renamed_offset, inner.durable_offset);
        debug_assert_eq!(inner.renamed_through, inner.durable_through);
        let offset = inner.durable_offset;
        inner.data.set_len(offset)?;
        inner.data.seek(SeekFrom::Start(offset))?;
        inner.data.write_all(&frames)?;
        inner.data.sync_all()?;
        install_meta(&inner.dir, new_through, new_offset)?;
        inner.renamed_through = new_through;
        inner.renamed_offset = new_offset;
        inner.pending.clear();
        inner.finish_directory_sync()?;
        Ok(new_through)
    }

    /// The sequence number through which every earlier entry is persisted.
    pub fn durable_through(&self) -> Lsn {
        self.lock().durable_through
    }

    /// The sequence number the next entry will take.
    ///
    /// An output produced now escapes once the log is durable through this value.
    pub fn appended_through(&self) -> Lsn {
        self.lock().next_lsn
    }

    /// Whether every entry before `barrier` is in the durable prefix.
    pub fn escapes(&self, barrier: Lsn) -> bool {
        self.durable_through() >= barrier
    }

    /// The entry at `key`, including one not yet committed, or `None` when the log does not hold it.
    pub fn get(&self, key: &[u8]) -> Option<Entry> {
        let inner = self.lock();
        let lsn = *inner.by_key.get(key)?;
        inner.entries.get(&lsn).cloned()
    }

    /// The entries this process holds, in sequence order.
    ///
    /// An entry whose sequence number is below [`durable_through`](Self::durable_through)
    /// is in the durable prefix. Any other entry is taken and not yet persisted.
    pub fn entries(&self) -> Vec<Entry> {
        self.lock().entries.values().cloned().collect()
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Inner> {
        self.inner.lock().expect("observation log lock")
    }

    #[cfg(test)]
    fn fail_next_directory_sync(&self) {
        self.lock().dir_sync_faults = 1;
    }

    #[cfg(test)]
    fn fail_next_data_write(&self) {
        self.lock().data_write_faults = 1;
    }
}

impl Inner {
    /// Syncs the directory entry of a record that was renamed and not yet synced, then
    /// adopts that record as the durable prefix.
    fn finish_directory_sync(&mut self) -> Result<(), LogError> {
        if self.renamed_through == self.durable_through
            && self.renamed_offset == self.durable_offset
        {
            return Ok(());
        }
        #[cfg(test)]
        if self.dir_sync_faults > 0 {
            self.dir_sync_faults -= 1;
            return Err(LogError::Io(io::Error::other(
                "injected directory sync fault",
            )));
        }
        File::open(&self.dir)?.sync_all()?;
        self.durable_through = self.renamed_through;
        self.durable_offset = self.renamed_offset;
        Ok(())
    }
}

fn read_meta(dir: &Path) -> Result<(Lsn, u64), LogError> {
    match fs::read(dir.join(META)) {
        Ok(bytes) => decode_meta(&bytes),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok((Lsn::FIRST, 0)),
        Err(error) => Err(LogError::Io(error)),
    }
}

fn decode_meta(bytes: &[u8]) -> Result<(Lsn, u64), LogError> {
    if bytes.len() != 4 + 4 + 8 + 8 + 4 {
        return Err(LogError::Corrupt("durable record has the wrong length"));
    }
    if &bytes[..4] != MAGIC {
        return Err(LogError::Corrupt("durable record has the wrong magic"));
    }
    let version = u32::from_le_bytes(bytes[4..8].try_into().expect("four bytes"));
    if version != VERSION {
        return Err(LogError::Corrupt("durable record has the wrong version"));
    }
    let through = u64::from_le_bytes(bytes[8..16].try_into().expect("eight bytes"));
    let offset = u64::from_le_bytes(bytes[16..24].try_into().expect("eight bytes"));
    let recorded = u32::from_le_bytes(bytes[24..28].try_into().expect("four bytes"));
    if recorded != crc32(&bytes[..24]) {
        return Err(LogError::Corrupt("durable record checksum"));
    }
    if through < Lsn::FIRST.get() {
        return Err(LogError::Corrupt(
            "durable prefix ends before the first entry",
        ));
    }
    Ok((Lsn(through), offset))
}

fn install_meta(dir: &Path, through: Lsn, offset: u64) -> Result<(), LogError> {
    let mut body = Vec::with_capacity(24);
    body.extend_from_slice(MAGIC);
    body.extend_from_slice(&VERSION.to_le_bytes());
    body.extend_from_slice(&through.get().to_le_bytes());
    body.extend_from_slice(&offset.to_le_bytes());
    let crc = crc32(&body);
    body.extend_from_slice(&crc.to_le_bytes());

    let tmp = dir.join("durable.tmp");
    {
        let mut file = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp)?;
        file.write_all(&body)?;
        file.sync_all()?;
    }
    // The caller syncs the directory after this rename and adopts the record only then.
    // Syncing here returns the failure after the record is already visible, and the
    // retry shortens the file that record names.
    fs::rename(&tmp, dir.join(META))?;
    Ok(())
}

fn encode(pending: &[Pending]) -> Result<Vec<u8>, LogError> {
    let mut buf = Vec::new();
    for item in pending {
        let start = buf.len();
        match item {
            Pending::Append(entry) => {
                buf.push(TAG_ENTRY);
                buf.extend_from_slice(&entry.lsn.get().to_le_bytes());
                push_len(&mut buf, entry.key.len())?;
                push_len(&mut buf, entry.payload.len())?;
                buf.extend_from_slice(&entry.key);
                buf.extend_from_slice(&entry.payload);
            }
            Pending::Drop(key) => {
                buf.push(TAG_DROP);
                push_len(&mut buf, key.len())?;
                buf.extend_from_slice(key);
            }
        }
        let crc = crc32(&buf[start..]);
        buf.extend_from_slice(&crc.to_le_bytes());
    }
    Ok(buf)
}

fn push_len(buf: &mut Vec<u8>, len: usize) -> Result<(), LogError> {
    let len = u32::try_from(len).map_err(|_| LogError::Exhausted)?;
    buf.extend_from_slice(&len.to_le_bytes());
    Ok(())
}

struct Prefix {
    entries: BTreeMap<Lsn, Entry>,
    by_key: HashMap<Vec<u8>, Lsn>,
    dropped: HashSet<Vec<u8>>,
}

fn parse(bytes: &[u8]) -> Result<Prefix, LogError> {
    let mut entries = BTreeMap::new();
    let mut by_key = HashMap::new();
    let mut dropped = HashSet::new();
    let mut cursor = 0;
    while cursor < bytes.len() {
        let start = cursor;
        let tag = *bytes
            .get(cursor)
            .ok_or(LogError::Corrupt("frame extends past the durable prefix"))?;
        cursor += 1;
        match tag {
            TAG_ENTRY => {
                let lsn = Lsn(read_u64(bytes, &mut cursor)?);
                let key_len = read_u32(bytes, &mut cursor)? as usize;
                let payload_len = read_u32(bytes, &mut cursor)? as usize;
                let key = read_bytes(bytes, &mut cursor, key_len)?.to_vec();
                let payload = read_bytes(bytes, &mut cursor, payload_len)?.to_vec();
                check_crc(bytes, start, &mut cursor)?;
                if lsn < Lsn::FIRST
                    || entries.contains_key(&lsn)
                    || by_key.contains_key(&key)
                    || dropped.contains(&key)
                {
                    return Err(LogError::Corrupt(
                        "entry repeats a sequence number or a key",
                    ));
                }
                by_key.insert(key.clone(), lsn);
                entries.insert(lsn, Entry { lsn, key, payload });
            }
            TAG_DROP => {
                let key_len = read_u32(bytes, &mut cursor)? as usize;
                let key = read_bytes(bytes, &mut cursor, key_len)?.to_vec();
                check_crc(bytes, start, &mut cursor)?;
                if dropped.contains(&key) {
                    return Err(LogError::Corrupt("drop repeats a key"));
                }
                if let Some(lsn) = by_key.remove(&key) {
                    entries.remove(&lsn);
                }
                dropped.insert(key);
            }
            _ => return Err(LogError::Corrupt("frame has an unknown tag")),
        }
    }
    Ok(Prefix {
        entries,
        by_key,
        dropped,
    })
}

fn read_u32(bytes: &[u8], cursor: &mut usize) -> Result<u32, LogError> {
    let slice = read_bytes(bytes, cursor, 4)?;
    Ok(u32::from_le_bytes(slice.try_into().expect("four bytes")))
}

fn read_u64(bytes: &[u8], cursor: &mut usize) -> Result<u64, LogError> {
    let slice = read_bytes(bytes, cursor, 8)?;
    Ok(u64::from_le_bytes(slice.try_into().expect("eight bytes")))
}

fn read_bytes<'a>(bytes: &'a [u8], cursor: &mut usize, len: usize) -> Result<&'a [u8], LogError> {
    let end = cursor
        .checked_add(len)
        .ok_or(LogError::Corrupt("frame extends past the durable prefix"))?;
    let slice = bytes
        .get(*cursor..end)
        .ok_or(LogError::Corrupt("frame extends past the durable prefix"))?;
    *cursor = end;
    Ok(slice)
}

fn check_crc(bytes: &[u8], start: usize, cursor: &mut usize) -> Result<(), LogError> {
    let recorded = read_u32(bytes, cursor)?;
    if recorded != crc32(&bytes[start..*cursor - 4]) {
        return Err(LogError::Corrupt("frame checksum"));
    }
    Ok(())
}

/// CRC-32/ISO-HDLC.
fn crc32(bytes: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &byte in bytes {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    struct Dir(PathBuf);

    impl Dir {
        fn new() -> Self {
            static N: AtomicU64 = AtomicU64::new(0);
            let path = std::env::temp_dir().join(format!(
                "cambra-oblog-{}-{}",
                std::process::id(),
                N.fetch_add(1, Ordering::Relaxed)
            ));
            let _ = fs::remove_dir_all(&path);
            fs::create_dir_all(&path).unwrap();
            Dir(path)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn reopen(dir: &Path) -> ObservationLog {
        ObservationLog::open(dir).unwrap()
    }

    #[test]
    fn an_empty_log_is_durable_through_the_first_sequence_number() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        assert_eq!(log.durable_through(), Lsn::FIRST);
        assert_eq!(log.appended_through(), Lsn::FIRST);
        assert!(log.escapes(Lsn::FIRST));
        assert!(log.entries().is_empty());
        assert!(log.get(b"k").is_none());
    }

    #[test]
    fn an_append_is_not_durable_until_commit() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        let first = log.append(b"a", b"one").unwrap();
        let second = log.append(b"b", b"two").unwrap();
        let third = log.append(b"c", b"three").unwrap();
        assert_eq!((first.get(), second.get(), third.get()), (1, 2, 3));
        assert_eq!(log.durable_through(), Lsn::FIRST);
        assert!(!log.escapes(log.appended_through()));
        assert_eq!(log.get(b"b").unwrap().payload, b"two");

        let through = log.commit().unwrap();
        assert_eq!(through, Lsn(4));
        assert_eq!(log.durable_through(), Lsn(4));
        assert!(log.escapes(Lsn(4)));
        assert!(!log.escapes(Lsn(5)));
        assert_eq!(log.commit().unwrap(), Lsn(4));
    }

    #[test]
    fn one_commit_releases_every_output_waiting_on_the_batch() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"1").unwrap();
        let after_a = log.appended_through();
        log.append(b"b", b"2").unwrap();
        let after_b = log.appended_through();
        log.append(b"c", &[7; 64 * 1024]).unwrap();
        let after_c = log.appended_through();
        assert!(!log.escapes(after_a));
        assert!(!log.escapes(after_b));
        assert!(!log.escapes(after_c));

        log.commit().unwrap();
        assert!(log.escapes(after_a));
        assert!(log.escapes(after_b));
        assert!(log.escapes(after_c));
        drop(log);

        let recovered = reopen(dir.path());
        let entries = recovered.entries();
        assert_eq!(entries.len(), 3);
        assert_eq!(entries[2].payload, vec![7; 64 * 1024]);
        assert!(recovered.escapes(after_c));
    }

    #[test]
    fn an_output_does_not_wait_for_an_entry_appended_after_it() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"kept").unwrap();
        let barrier = log.appended_through();
        log.commit().unwrap();
        log.append(b"b", b"later").unwrap();
        assert!(log.escapes(barrier));
        assert!(!log.escapes(log.appended_through()));
        drop(log);

        let log = reopen(dir.path());
        assert!(log.escapes(barrier));
        assert_eq!(log.get(b"a").unwrap().payload, b"kept");
        assert!(log.get(b"b").is_none());
        assert_eq!(log.append(b"c", b"reused").unwrap(), Lsn(2));
        assert_eq!(log.entries().len(), 2);
    }

    #[test]
    fn a_crash_reuses_the_sequence_number_of_the_lost_tail() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"1").unwrap();
        log.append(b"b", b"2").unwrap();
        log.commit().unwrap();
        assert_eq!(log.append(b"c", b"lost").unwrap(), Lsn(3));
        drop(log);

        let log = reopen(dir.path());
        assert_eq!(
            log.entries()
                .into_iter()
                .map(|entry| entry.lsn.get())
                .collect::<Vec<_>>(),
            vec![1, 2]
        );
        assert_eq!(log.append(b"d", b"").unwrap(), Lsn(3));
        log.commit().unwrap();
        drop(log);

        let log = reopen(dir.path());
        assert_eq!(log.get(b"d").unwrap().payload, b"");
        assert!(log.get(b"c").is_none());
    }

    #[test]
    fn a_torn_tail_past_the_durable_prefix_is_discarded() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"kept").unwrap();
        log.commit().unwrap();
        let durable_len = fs::metadata(dir.path().join(DATA)).unwrap().len();
        drop(log);

        OpenOptions::new()
            .append(true)
            .open(dir.path().join(DATA))
            .unwrap()
            .write_all(b"torn-tail")
            .unwrap();
        let log = reopen(dir.path());
        assert_eq!(log.get(b"a").unwrap().payload, b"kept");
        assert_eq!(log.appended_through(), Lsn(2));
        assert_eq!(
            fs::metadata(dir.path().join(DATA)).unwrap().len(),
            durable_len
        );
    }

    #[test]
    fn a_checksum_failure_inside_the_durable_prefix_is_refused() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"kept").unwrap();
        log.commit().unwrap();
        drop(log);

        let path = dir.path().join(DATA);
        let mut bytes = fs::read(&path).unwrap();
        let checksum = bytes.len() - 1;
        bytes[checksum] ^= 0xff;
        fs::write(&path, bytes).unwrap();
        assert!(matches!(
            ObservationLog::open(dir.path()),
            Err(LogError::Corrupt("frame checksum"))
        ));
    }

    #[test]
    fn a_durable_prefix_past_the_data_file_is_refused() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"kept").unwrap();
        log.commit().unwrap();
        drop(log);

        fs::write(dir.path().join(DATA), []).unwrap();
        assert!(matches!(
            ObservationLog::open(dir.path()),
            Err(LogError::Corrupt(
                "durable prefix extends past the data file"
            ))
        ));
    }

    #[test]
    fn a_dropped_entry_keeps_its_sequence_number_out_of_later_entries() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"1").unwrap();
        log.append(b"b", b"2").unwrap();
        log.append(b"c", b"3").unwrap();
        log.commit().unwrap();
        log.drop_key(b"b").unwrap();
        assert!(log.get(b"b").is_none());
        log.commit().unwrap();
        assert!(matches!(
            log.append(b"b", b"again"),
            Err(LogError::SpentKey)
        ));
        assert_eq!(log.append(b"d", b"4").unwrap(), Lsn(4));
        log.commit().unwrap();
        drop(log);

        let log = reopen(dir.path());
        assert_eq!(
            log.entries()
                .into_iter()
                .map(|entry| (entry.lsn.get(), entry.key))
                .collect::<Vec<_>>(),
            vec![(1, b"a".to_vec()), (3, b"c".to_vec()), (4, b"d".to_vec())]
        );
        assert!(matches!(log.append(b"b", b"x"), Err(LogError::SpentKey)));
        assert!(matches!(log.drop_key(b"b"), Err(LogError::AbsentKey)));
    }

    #[test]
    fn a_drop_of_an_uncommitted_entry_is_lost_with_the_entry_on_a_crash() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"1").unwrap();
        log.commit().unwrap();
        log.append(b"b", b"2").unwrap();
        log.drop_key(b"b").unwrap();
        drop(log);

        let log = reopen(dir.path());
        assert_eq!(log.append(b"b", b"again").unwrap(), Lsn(2));
    }

    #[test]
    fn a_committed_drop_of_an_uncommitted_entry_spends_the_key_and_the_sequence_number() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"1").unwrap();
        log.drop_key(b"a").unwrap();
        log.commit().unwrap();
        assert_eq!(log.durable_through(), Lsn(2));
        assert!(log.entries().is_empty());
        drop(log);

        let log = reopen(dir.path());
        assert!(matches!(log.append(b"a", b"x"), Err(LogError::SpentKey)));
        assert_eq!(log.append(b"b", b"y").unwrap(), Lsn(2));
    }

    #[test]
    fn a_second_append_of_a_held_key_is_refused() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"1").unwrap();
        assert!(matches!(
            log.append(b"a", b"2"),
            Err(LogError::DuplicateKey)
        ));
        assert!(matches!(log.drop_key(b"missing"), Err(LogError::AbsentKey)));
    }

    #[test]
    fn a_second_open_fails_while_the_lock_is_held_and_succeeds_after_it_is_released() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"kept").unwrap();
        log.commit().unwrap();
        assert!(matches!(
            ObservationLog::open(dir.path()),
            Err(LogError::HeldByAnotherProcess)
        ));
        drop(log);

        let log = reopen(dir.path());
        assert_eq!(log.get(b"a").unwrap().payload, b"kept");
    }

    fn dir_with_one_entry() -> Dir {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"kept").unwrap();
        log.commit().unwrap();
        drop(log);
        dir
    }

    fn refused(dir: &Path, detail: &str) {
        match ObservationLog::open(dir) {
            Err(LogError::Corrupt(got)) => assert_eq!(got, detail),
            Err(error) => panic!("expected corrupt prefix ({detail}), got {error}"),
            Ok(_) => panic!("expected corrupt prefix ({detail})"),
        }
    }

    fn recrc(frame: &mut [u8]) {
        let n = frame.len();
        let crc = crc32(&frame[..n - 4]);
        frame[n - 4..].copy_from_slice(&crc.to_le_bytes());
    }

    #[test]
    fn a_retry_finishes_a_directory_sync_without_rewriting_the_prefix() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"kept").unwrap();
        log.fail_next_directory_sync();
        assert!(matches!(
            log.commit(),
            Err(LogError::Io(error)) if error.to_string() == "injected directory sync fault"
        ));
        assert_eq!(log.durable_through(), Lsn::FIRST);
        assert!(!log.escapes(Lsn(2)));
        let (through, offset) = decode_meta(&fs::read(dir.path().join(META)).unwrap()).unwrap();
        assert_eq!(
            (through, offset),
            (Lsn(2), fs::metadata(dir.path().join(DATA)).unwrap().len())
        );
        let len = offset;

        log.fail_next_data_write();
        assert_eq!(log.commit().unwrap(), Lsn(2));
        assert!(log.escapes(Lsn(2)));
        assert_eq!(fs::metadata(dir.path().join(DATA)).unwrap().len(), len);
        log.append(b"b", b"next").unwrap();
        assert_eq!(
            log.commit().unwrap_err().to_string(),
            "injected data write fault"
        );
        assert!(log.escapes(Lsn(2)));
        assert!(!log.escapes(Lsn(3)));
        drop(log);

        let log = reopen(dir.path());
        assert_eq!(log.get(b"a").unwrap().payload, b"kept");
    }

    #[test]
    fn an_append_after_a_failed_directory_sync_keeps_the_renamed_prefix() {
        let dir = Dir::new();
        let log = reopen(dir.path());
        log.append(b"a", b"1").unwrap();
        log.fail_next_directory_sync();
        assert!(log.commit().is_err());
        assert_eq!(log.append(b"b", b"2").unwrap(), Lsn(2));
        assert_eq!(log.commit().unwrap(), Lsn(3));
        drop(log);

        let log = reopen(dir.path());
        assert_eq!(
            log.entries()
                .into_iter()
                .map(|entry| (entry.lsn.get(), entry.key))
                .collect::<Vec<_>>(),
            vec![(1, b"a".to_vec()), (2, b"b".to_vec())]
        );
    }

    #[test]
    fn a_durable_record_checksum_failure_is_refused() {
        let dir = dir_with_one_entry();
        let path = dir.path().join(META);
        let mut bytes = fs::read(&path).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 0xff;
        fs::write(&path, bytes).unwrap();
        refused(dir.path(), "durable record checksum");
    }

    #[test]
    fn a_durable_record_with_the_wrong_magic_is_refused() {
        let dir = dir_with_one_entry();
        let path = dir.path().join(META);
        let mut bytes = fs::read(&path).unwrap();
        bytes[0] = b'X';
        fs::write(&path, bytes).unwrap();
        refused(dir.path(), "durable record has the wrong magic");
    }

    #[test]
    fn a_durable_record_with_the_wrong_version_is_refused() {
        let dir = dir_with_one_entry();
        let path = dir.path().join(META);
        let mut bytes = fs::read(&path).unwrap();
        bytes[4..8].copy_from_slice(&2u32.to_le_bytes());
        fs::write(&path, bytes).unwrap();
        refused(dir.path(), "durable record has the wrong version");
    }

    #[test]
    fn a_frame_with_an_unknown_tag_is_refused() {
        let dir = dir_with_one_entry();
        let path = dir.path().join(DATA);
        let mut bytes = fs::read(&path).unwrap();
        bytes[0] = 0;
        fs::write(&path, bytes).unwrap();
        refused(dir.path(), "frame has an unknown tag");
    }

    #[test]
    fn a_prefix_that_repeats_a_key_is_refused() {
        let dir = Dir::new();
        let frames = encode(&[
            Pending::Append(Entry {
                lsn: Lsn(1),
                key: b"a".to_vec(),
                payload: b"1".to_vec(),
            }),
            Pending::Append(Entry {
                lsn: Lsn(2),
                key: b"a".to_vec(),
                payload: b"2".to_vec(),
            }),
        ])
        .unwrap();
        fs::write(dir.path().join(DATA), &frames).unwrap();
        install_meta(dir.path(), Lsn(3), u64::try_from(frames.len()).unwrap()).unwrap();
        refused(dir.path(), "entry repeats a sequence number or a key");
    }

    #[test]
    fn a_prefix_that_repeats_a_sequence_number_is_refused() {
        let dir = Dir::new();
        let first = encode(&[Pending::Append(Entry {
            lsn: Lsn(1),
            key: b"a".to_vec(),
            payload: b"1".to_vec(),
        })])
        .unwrap();
        let mut second = encode(&[Pending::Append(Entry {
            lsn: Lsn(2),
            key: b"b".to_vec(),
            payload: b"2".to_vec(),
        })])
        .unwrap();
        second[1..9].copy_from_slice(&1u64.to_le_bytes());
        recrc(&mut second);
        let mut frames = first;
        frames.extend(second);
        fs::write(dir.path().join(DATA), &frames).unwrap();
        install_meta(dir.path(), Lsn(3), u64::try_from(frames.len()).unwrap()).unwrap();
        refused(dir.path(), "entry repeats a sequence number or a key");
    }

    #[test]
    fn an_entry_outside_the_recorded_prefix_is_refused() {
        let dir = dir_with_one_entry();
        let path = dir.path().join(DATA);
        let mut bytes = fs::read(&path).unwrap();
        bytes[1..9].copy_from_slice(&5u64.to_le_bytes());
        recrc(&mut bytes);
        fs::write(&path, bytes).unwrap();
        refused(dir.path(), "entry lies outside the durable prefix");
    }
}
