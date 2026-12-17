//! A run binds the dispatcher's discovered breakers once, before the first source poll.
//! One logical group owns all members of a store cycle. Independent breakers
//! have their own groups. A sink commits its delivery separately.
use super::{
    ReleaseGate,
    committer::CheckpointCommitter,
    records::{self, Batch, CheckpointError, CheckpointFile, CheckpointKey, Manifest},
};
use crate::interpreter::{
    TileGuard,
    dispatcher::BreakerHandle,
    sinks::{ProducerSlot, SinkConsumer},
    tile_operators::{BreakingProducer, StoreCell, TileProducer, checkpoint},
};
use std::{
    collections::{HashMap, HashSet},
    sync::{
        Arc, Mutex, Weak,
        atomic::{AtomicBool, Ordering},
    },
};

pub(crate) type Gates = Vec<Vec<Option<Arc<ReleaseGate>>>>;
type Edge = (Arc<ReleaseGate>, TileGuard);
type Records = HashMap<CheckpointKey, Vec<u8>>;
pub(crate) fn edges(inputs: &[Option<Arc<ReleaseGate>>], bytes: &[u8]) -> Vec<Edge> {
    let guards: Vec<TileGuard> = checkpoint::decode("input guards", bytes);
    assert_eq!(
        guards.len(),
        inputs.len(),
        "a checkpoint covers each declared input once"
    );
    inputs
        .iter()
        .zip(guards)
        .filter_map(|(gate, guard)| Some((gate.clone()?, guard)))
        .collect()
}

/// Breakers captured in one atomic checkpoint, independent of storage placement.
pub(crate) struct CheckpointGroup {
    /// The recurrence fan identifying this group's store, including feedback reads.
    pub(crate) fan: Option<usize>,
    /// Settle nested rows on recovery only when every path to each driver crosses this store.
    pub(crate) settle: bool,
    pub(crate) store: Option<StoreCell>,
    pub(crate) members: Vec<BreakerHandle>,
    pub(crate) pipelines: Vec<usize>,
}
impl CheckpointGroup {
    /// An input may reclaim immediately only when every path ends inside
    /// the same atomic cut. A mixed input has one release guard, so any
    /// external dependency keeps the entire subscription gated.
    pub(crate) fn internal(&self, input: &dyn TileProducer) -> bool {
        let mut local = false;
        self.contains_paths(input, &mut local) && local
    }

    /// Constants do not add a checkpoint dependency. At least one real
    /// endpoint must belong to this cut before a subscription can bypass
    /// its gate. In particular a standalone fold still checkpoints abandonment.
    fn contains_paths(&self, input: &dyn TileProducer, local: &mut bool) -> bool {
        if let Some(reader) = input.shared_breaker() {
            *local = true;
            return self.members.iter().any(|m| Arc::ptr_eq(m, reader));
        }
        if let Some(fan) = input
            .recurrence_of()
            .or_else(|| input.store_read().map(|r| r.fan))
        {
            *local = true;
            return self.fan == Some(fan);
        }
        if input.translated_input().is_some()
            || input.as_breaking().is_some()
            || input.releases_source_rows()
        {
            return false;
        }
        let mut contained = true;
        input.visit_chain_inputs(&mut |_, child| {
            contained = contained && self.contains_paths(child, local);
        });
        contained
    }

    fn each(&self, mut visit: impl FnMut(&dyn BreakingProducer)) {
        for member in &self.members {
            visit(&**member);
        }
        if let Some(store) = &self.store {
            let held = store.write();
            visit(held.as_breaking().expect("a planned store is a breaker"));
        }
    }
    fn transaction(&self) -> bool {
        self.store
            .as_ref()
            .is_some_and(|s| s.read().as_transaction_store().is_some())
    }
}
struct BoundGroup {
    plan: CheckpointGroup,
    first: usize,
    gates: Gates,
    busy: AtomicBool,
    dirty: AtomicBool,
    transaction: bool,
}

fn attach(p: &dyn TileProducer) -> Arc<ReleaseGate> {
    let g = Arc::new(ReleaseGate::new(p.obsolete_guard()));
    g.subscribe();
    assert!(
        p.base().release_gate.set(g.clone()).is_ok(),
        "each input belongs to exactly one durable consumer"
    );
    g
}
pub(crate) fn advance(p: &dyn TileProducer) {
    if let Some(gate) = p.base().release_gate.get()
        && let Some(g) = gate.advance()
    {
        p.deliver_release(g);
    }
}

impl BoundGroup {
    fn forward(&self) -> bool {
        let mut retry = false;
        let mut apply = |p: &dyn BreakingProducer, inputs: &[Option<Arc<ReleaseGate>>]| {
            if inputs.iter().flatten().any(|g| g.ready()) {
                retry |= !p.visit_diagnostic_inputs(&mut |_, input| advance(input));
            }
        };
        for (m, inputs) in self.plan.members.iter().zip(&self.gates) {
            apply(&**m, inputs);
        }
        if let Some(store) = &self.plan.store {
            let Ok(s) = store.try_read() else { return true };
            apply(s.as_breaking().unwrap(), self.gates.last().unwrap());
        }
        retry
    }
    fn snapshot(&self, writer: &CheckpointCommitter) -> Result<bool, CheckpointError> {
        if self.busy.swap(true, Ordering::AcqRel) {
            return Ok(false);
        }
        if !self.dirty.swap(false, Ordering::AcqRel) {
            self.busy.swap(false, Ordering::AcqRel);
            return Ok(self.dirty.load(Ordering::Acquire));
        }
        let copies = if let Some(store) = &self.plan.store {
            let Some(copies) = checkpoint::detach_group(store, &self.plan.members) else {
                self.dirty.store(true, Ordering::Release);
                self.busy.swap(false, Ordering::AcqRel);
                return Ok(true);
            };
            copies
        } else {
            let mut reserve = self.plan.members[0]
                .reserve_checkpoint(checkpoint::Reservation::Independent)
                .expect("one independent reservation can wait for its local lock");
            vec![reserve()]
        };
        let mut batch = Batch::default();
        let mut released = Vec::new();
        for (offset, copy) in copies.into_iter().enumerate() {
            let snapshot = copy();
            released.extend(edges(&self.gates[offset], &snapshot.guards));
            batch.snapshot(self.first + offset, snapshot);
        }
        writer.write_for(
            CheckpointFile::Group(self.first),
            batch,
            Some(self.first),
            released,
        )?;
        Ok(false)
    }
}

/// One root entry per sink subscription. No callback owns the subscribed graph.
pub(crate) struct Root {
    writer: Weak<CheckpointCommitter>,
    key: usize,
    index: usize,
    gate: Arc<ReleaseGate>,
}
impl Root {
    pub(crate) fn record(
        &self,
        terminal: bool,
        done: Option<&crate::interpreter::sinks::DoneNotifier>,
    ) -> Result<(), CheckpointError> {
        let guard = self.gate.issued();
        let encoded = checkpoint::encode("sink", &(&guard, terminal));
        let writer = self.writer.upgrade().ok_or(CheckpointError::Stopped)?;
        let written = writer.write_for(
            CheckpointFile::Sink(self.index),
            Batch::of(vec![(CheckpointKey::Sink(self.index), Some(encoded))]),
            Some(self.key),
            vec![(self.gate.clone(), guard)],
        )?;
        if terminal && let Some(done) = done.cloned() {
            writer.subscribe(
                written,
                Box::new(move |result| {
                    if result.is_ok() {
                        done.signal();
                    }
                }),
            );
        }
        Ok(())
    }
}

// Group membership by value is lost when the input row is reclaimed. Persist
// only the exact translated input guard before allowing reclamation.
struct Translation {
    input: Arc<dyn TileProducer>,
    gate: Arc<ReleaseGate>,
    // shared-state-ok: last guard enqueued by the serialized commit callback.
    submitted: Mutex<TileGuard>,
}
fn translations(
    roots: &[ProducerSlot],
    checkpoint_groups: &[CheckpointGroup],
) -> Vec<Arc<dyn TileProducer>> {
    fn walk(
        p: &dyn TileProducer,
        seen: &mut HashSet<usize>,
        found: &mut Vec<Arc<dyn TileProducer>>,
    ) {
        if p.as_breaking().is_some()
            || p.store_read().is_some()
            || !seen.insert(std::ptr::from_ref(p.base()).addr())
        {
            return;
        }
        if let Some(input) = p.translated_input() {
            found.push(input)
        }
        p.visit_chain_inputs(&mut |_, child| walk(child, seen, found));
    }
    let mut seen = HashSet::new();
    let mut found = Vec::new();
    for root in roots {
        walk(
            &**root.read().unwrap().as_ref().unwrap(),
            &mut seen,
            &mut found,
        )
    }
    for plan in checkpoint_groups {
        plan.each(|p| p.visit_input_producers(&mut |_, child| walk(child, &mut seen, &mut found)))
    }
    found
}

/// Only external readers can prove that a nested row is no longer needed.
/// Releasing its body can settle another loop. Gather again until no
/// driver advances. Actual reclamation still includes the recurrence slot.
fn settle_rows(roots: &[ProducerSlot], checkpoint_groups: &[CheckpointGroup]) {
    use crate::interpreter::{CurryLevel, Predicate, Projection};
    fn walk(
        p: &dyn TileProducer,
        seen: &mut HashSet<usize>,
        releases: &mut HashMap<usize, TileGuard>,
    ) {
        if p.recurrence_of().is_some() {
            return;
        }
        if let Some(read) = p.store_read() {
            let g = p.obsolete_guard();
            releases
                .entry(read.fan)
                .and_modify(|held| *held = held.intersect(&g))
                .or_insert(g);
            return;
        }
        if p.shared_breaker().is_some()
            || p.as_breaking().is_some()
            || !seen.insert(std::ptr::from_ref(p.base()).addr())
        {
            return;
        }
        p.visit_chain_inputs(&mut |_, input| walk(input, seen, releases));
    }
    let mut applied = HashMap::<usize, Predicate>::new();
    if !checkpoint_groups.iter().any(|group| group.settle) {
        return;
    }
    loop {
        let mut releases = HashMap::new();
        let mut seen = HashSet::new();
        for root in roots {
            walk(
                &**root.read().unwrap().as_ref().unwrap(),
                &mut seen,
                &mut releases,
            );
        }
        for plan in checkpoint_groups {
            plan.each(|p| {
                p.visit_input_producers(&mut |_, input| walk(input, &mut seen, &mut releases))
            });
        }
        let mut changed = false;
        for plan in checkpoint_groups {
            if !plan.settle {
                continue;
            }
            let fan = plan
                .fan
                .expect("only a group with a recurrence store settles nested rows");
            let Some(guard) = releases.get(&fan) else {
                continue;
            };
            let store = plan.store.as_ref().unwrap().read();
            let Some(depth) = store.tiling().levels().checked_sub(1) else {
                continue;
            };
            let level = CurryLevel::new(depth);
            let keys = Projection::of(guard)
                .expect("a store release names rows or history positions")
                .whole_keys_at(level);
            if keys.is_false() || applied.get(&fan).is_some_and(|prior| prior.subsumes(&keys)) {
                continue;
            }
            let rows = Projection::keys_at(level, keys.clone());
            store
                .as_induction_store()
                .expect("only induction drivers settle enclosing rows")
                .settle_recovered_rows(&rows);
            drop(store);
            for h in &plan.members {
                if h.induction_recurrence() == Some(fan) {
                    h.settle_recovered_rows(&rows);
                }
            }
            applied.insert(fan, keys);
            changed = true;
        }
        if !changed {
            break;
        }
    }
}

pub(crate) struct Session {
    translations: Vec<Translation>,
    pub(crate) writer: Arc<CheckpointCommitter>,
    groups: HashMap<usize, BoundGroup>,
    roots: Vec<ProducerSlot>,
    root_start: usize,
    owner: Vec<Option<usize>>,
    // shared-state-ok: retries name the groups whose reservations or releases were busy.
    retry: Mutex<HashSet<usize>>,
}
fn mismatch(reason: impl Into<Arc<str>>) -> CheckpointError {
    CheckpointError::Mismatch(reason.into())
}

fn kind(p: &dyn TileProducer) -> String {
    let mut name = p.name();
    if let Some(at) = name.rfind('#') {
        name.truncate(at);
    }
    name
}

impl Session {
    pub(crate) fn install(
        writer: Arc<CheckpointCommitter>,
        mut records: Records,
        mut checkpoint_groups: Vec<CheckpointGroup>,
        sinks: &[Arc<SinkConsumer>],
        sources: &[crate::interpreter::tile_operators::ExternalSource],
        count: usize,
    ) -> Result<Arc<Self>, CheckpointError> {
        checkpoint_groups.sort_by_key(|l| !l.transaction());
        let mut owner = vec![None; count];
        let nonempty = !records.is_empty();
        log::info!(
            "durable run starts from {} breaker records",
            records
                .keys()
                .filter(|k| matches!(k, CheckpointKey::State(_)))
                .count()
        );
        let mut manifest = Manifest::new();
        let admissions = super::admission::prepare(sources, &writer, &mut manifest, &mut records)
            .map_err(mismatch)?;
        let mut id = 0;
        for plan in &checkpoint_groups {
            let first = id;
            for &pipeline in &plan.pipelines {
                owner[pipeline] = Some(first);
            }
            plan.each(|p| {
                let mut roles = Vec::new();
                p.visit_input_producers(&mut |role, input| {
                    roles.push((role.to_owned(), kind(input)))
                });
                manifest.insert(
                    (records::BREAKER, id as u64),
                    checkpoint::encode("identity", &(first, kind(p), roles)),
                );
                id += 1;
            });
        }
        let root_start = id;
        let roots: Vec<_> = sinks.iter().map(|s| s.producer_slot().clone()).collect();
        for (i, root) in roots.iter().enumerate() {
            let slot = root.read().unwrap();
            let p = &**slot.as_ref().unwrap();
            manifest.insert(
                (records::SINK, i as u64),
                checkpoint::encode("root", &kind(p)),
            );
        }
        let translated = translations(&roots, &checkpoint_groups);
        let mut restored = Vec::new();
        for (i, p) in translated.iter().enumerate() {
            manifest.insert(
                (records::TRANSLATION, i as u64),
                checkpoint::encode("translation", &kind(&**p)),
            );
            let guard = records
                .remove(&CheckpointKey::Translation(i))
                .map(|bytes| checkpoint::try_decode::<TileGuard>("translation", &bytes))
                .transpose()
                .map_err(mismatch)?;
            if let Some(g) = &guard
                && !g.check_from(p.tiling())
            {
                return Err(mismatch("a translated guard must fit its input"));
            }
            restored.push(guard);
        }
        writer.manifest(&manifest, nonempty)?;
        let mut saved = Vec::new();
        for i in 0..root_start {
            let entry = match (
                records.remove(&CheckpointKey::State(i)),
                records.remove(&CheckpointKey::Released(i)),
            ) {
                (None, None) => None,
                (Some(state), Some(bytes)) => {
                    let inputs: Vec<TileGuard> =
                        checkpoint::try_decode("inputs", &bytes).map_err(mismatch)?;
                    Some((state, inputs))
                }
                _ => return Err(mismatch("a breaker needs both state and input guards")),
            };
            saved.push(entry);
        }
        let mut answers = Vec::new();
        for (i, root) in roots.iter().enumerate() {
            let saved = records
                .remove(&CheckpointKey::Sink(i))
                .map(|bytes| checkpoint::try_decode::<(TileGuard, bool)>("sink", &bytes))
                .transpose()
                .map_err(mismatch)?;
            if let Some((g, _)) = &saved
                && !g.check_from(root.read().unwrap().as_ref().unwrap().tiling())
            {
                return Err(mismatch("a sink release must fit its input"));
            }
            answers.push(saved);
        }
        let mut keyed = vec![Vec::new(); root_start];
        for (key, value) in records {
            match key {
                CheckpointKey::Part(owner, key)
                    if saved.get(owner).is_some_and(Option::is_some) =>
                {
                    keyed[owner].push((key, value))
                }
                _ => return Err(mismatch("unknown checkpoint records")),
            }
        }
        id = 0;
        for plan in &checkpoint_groups {
            let n = plan.members.len() + usize::from(plan.store.is_some());
            if saved[id..id + n].iter().any(Option::is_some)
                && saved[id..id + n].iter().any(Option::is_none)
            {
                return Err(mismatch("a store checkpoint must cover every member"));
            }
            let mut valid = true;
            plan.each(|p| {
                if let Some((_, inputs)) = &saved[id] {
                    let mut iter = inputs.iter();
                    p.visit_input_producers(&mut |_, input| {
                        valid &= iter.next().is_some_and(|g| g.check_from(input.tiling()))
                    });
                    valid &= iter.next().is_none();
                }
                id += 1;
            });
            if !valid {
                return Err(mismatch("checkpoint inputs differ from the planned graph"));
            }
        }
        // The freshly built graph is private until installation succeeds. Restore
        // every state before an input release can re-enter an upstream member.
        id = 0;
        for plan in &checkpoint_groups {
            let mut restored = Ok(());
            plan.each(|p| {
                if let Some((state, guards)) = &saved[id]
                    && restored.is_ok()
                {
                    restored = p.restore_parts(state, std::mem::take(&mut keyed[id]), guards);
                }
                id += 1;
            });
            restored.map_err(mismatch)?;
            if let Some(store) = &plan.store
                && let Some(tx) = store.read().as_transaction_store()
            {
                tx.restore_attempt_rows(&plan.members);
            }
        }
        super::admission::install(admissions).map_err(mismatch)?;
        id = 0;
        for plan in &checkpoint_groups {
            plan.each(|p| {
                if let Some((_, guards)) = &saved[id] {
                    let mut iter = guards.iter();
                    p.visit_input_producers(&mut |_, input| {
                        let g = iter.next().unwrap();
                        if !g.is_empty() {
                            input.release(g.clone());
                        }
                    });
                }
                id += 1;
            });
        }
        for (p, g) in translated.iter().zip(restored) {
            if let Some(g) = g {
                p.release(g)
            }
        }
        for (root, answer) in roots.iter().zip(&answers) {
            if let Some((guard, _)) = answer {
                root.read()
                    .unwrap()
                    .as_ref()
                    .unwrap()
                    .release(guard.clone());
            }
        }
        for plan in &checkpoint_groups {
            plan.each(|p| p.recovered());
        }
        if nonempty {
            settle_rows(&roots, &checkpoint_groups);
        }
        // Check every reader that can replay releases before its first pull.
        // Validate after replay, including translated releases, before scheduling.
        for source in sources {
            if let Some(input) = source.write().unwrap().admission() {
                input.0.validate_retained().map_err(mismatch)?;
            }
        }
        for source in sources {
            if let Some(input) = source.write().unwrap().admission() {
                input.0.finish_restore();
            }
        }
        let mut discharge = Vec::new();
        let mut groups = HashMap::new();
        let mut transactions = Vec::new();
        id = 0;
        for plan in checkpoint_groups {
            let first = id;
            let transaction = plan.transaction();
            let mut gates = Vec::new();
            let mut advanced = false;
            plan.each(|p| {
                let mut inputs = Vec::new();
                p.visit_input_producers(&mut |_, input| {
                    if nonempty && plan.settle {
                        let release = input.obsolete_guard();
                        advanced |= !release.is_empty()
                            && saved[id]
                                .as_ref()
                                .is_none_or(|(_, guards)| !guards[inputs.len()].subsumes(&release));
                    }
                    let direct = plan.internal(input);
                    inputs.push((!direct).then(|| attach(input)));
                });
                gates.push(inputs);
                id += 1;
            });
            if advanced {
                discharge.push(plan.pipelines[0]);
            }
            if transaction {
                transactions.push((plan.store.clone().unwrap(), plan.members.clone()));
            }
            groups.insert(
                first,
                BoundGroup {
                    plan,
                    first,
                    gates,
                    transaction,
                    busy: AtomicBool::new(false),
                    dirty: AtomicBool::new(false),
                },
            );
        }
        for (index, (sink, answer)) in sinks.iter().zip(answers).enumerate() {
            let gate = attach(&**roots[index].read().unwrap().as_ref().unwrap());
            // A named sink can release its entire input before its finish claim commits.
            // Only a terminal record completes the subscription on restart.
            let terminal = answer.as_ref().is_some_and(|(_, done)| *done);
            if terminal || answer.is_some_and(|(released, _)| released.is_universal()) {
                log::info!("recovered sink {index}: an earlier run already sent its answer");
            }
            sink.bind_root(
                Root {
                    writer: Arc::downgrade(&writer),
                    key: root_start + index,
                    index,
                    gate,
                },
                terminal,
            );
        }
        super::bind_transactions(writer.clone(), &transactions);
        super::protect_versions(&roots);
        let translations = translated
            .into_iter()
            .map(|input| Translation {
                submitted: Mutex::new(input.obsolete_guard()),
                gate: attach(&*input),
                input,
            })
            .collect();
        let session = Arc::new(Self {
            translations,
            writer: writer.clone(),
            groups,
            roots,
            root_start,
            owner,
            retry: Default::default(),
        });
        let weak = Arc::downgrade(&session);
        writer.after_commit(Box::new(move || {
            weak.upgrade().is_some_and(|s| s.forward())
        }));
        // An output release can abandon an idle fold. No new input morsel
        // need arrive to make its newly released input durable.
        for (&id, group) in &session.groups {
            if group.plan.store.is_some() {
                continue;
            }
            let weak = Arc::downgrade(&session);
            let owner = &group.plan.members[0];
            assert!(
                owner
                    .base()
                    .reclaimed
                    .set(Box::new(move || {
                        if let Some(session) = weak.upgrade() {
                            let group = &session.groups[&id];
                            if group.gates.iter().flatten().flatten().any(|g| g.pending()) {
                                group.dirty.store(true, Ordering::Release);
                                session.schedule(id);
                            }
                        }
                    }))
                    .is_ok(),
                "an independent breaker has one checkpoint owner"
            );
        }
        for (i, translation) in session.translations.iter().enumerate() {
            let weak = Arc::downgrade(&session);
            let id = root_start + session.roots.len() + i;
            assert!(
                translation
                    .gate
                    .notify
                    .set(Box::new(move || {
                        if let Some(session) = weak.upgrade() {
                            session.schedule(id)
                        }
                    }))
                    .is_ok(),
                "each translated input has one subscription"
            );
        }
        // A settled nested row may never receive another claim. Include
        // its reconstructed input guards in the next durable cut now.
        for pipeline in discharge {
            session.changed(pipeline)?;
        }
        Ok(session)
    }

    fn schedule(&self, id: usize) {
        if self.retry.lock().unwrap().insert(id) {
            self.writer.schedule_pass()
        }
    }
    pub(crate) fn changed(&self, pipeline: usize) -> Result<(), CheckpointError> {
        if let Some(id) = self.owner[pipeline] {
            let group = &self.groups[&id];
            if !group.transaction {
                group.dirty.store(true, Ordering::Release);
                if group.snapshot(&self.writer)? {
                    self.retry.lock().unwrap().insert(id);
                    self.writer.schedule_pass();
                }
            }
        }
        Ok(())
    }
    fn forward(&self) -> bool {
        let complete = self.writer.take_deliveries().subscriptions;
        let mut pending = std::mem::take(&mut *self.retry.lock().unwrap());
        for &id in &complete {
            if let Some(group) = self.groups.get(&id) {
                group.busy.swap(false, Ordering::AcqRel);
            }
            pending.insert(id);
        }
        for id in pending {
            if id >= self.root_start + self.roots.len() {
                let index = id - self.root_start - self.roots.len();
                let t = &self.translations[index];
                let guard = t.gate.issued();
                {
                    let mut submitted = t.submitted.lock().unwrap();
                    if *submitted != guard {
                        let bytes = checkpoint::encode("translation", &guard);
                        if self
                            .writer
                            .write_for(
                                CheckpointFile::Translation(index),
                                Batch::of(vec![(CheckpointKey::Translation(index), Some(bytes))]),
                                Some(id),
                                vec![(t.gate.clone(), guard.clone())],
                            )
                            .is_ok()
                        {
                            *submitted = guard;
                        }
                    }
                }
                advance(&*t.input);
            } else if id >= self.root_start {
                let root = self.roots[id - self.root_start].read().unwrap();
                if let Some(p) = root.as_ref() {
                    advance(&**p);
                }
            } else {
                let group = &self.groups[&id];
                // Transaction publication orders the body release before the next attempt.
                if group.transaction {
                    continue;
                }
                let busy = group.forward();
                let dirty = group.dirty.load(Ordering::Acquire)
                    && group.snapshot(&self.writer).unwrap_or(false);
                if busy || dirty {
                    self.retry.lock().unwrap().insert(id);
                }
            }
        }
        !self.retry.lock().unwrap().is_empty()
    }
}
