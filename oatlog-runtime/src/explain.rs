//! Opt-in proof-producing union-find and congruence explanation forest.

use crate::{FxHasher, HashMap, HashSet};
use std::{
    collections::VecDeque,
    fmt,
    hash::{Hash, Hasher as _},
};

/// An e-class ID tagged with its sort name so explanations work across multi-sort theories.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TaggedId {
    pub sort: String,
    pub id: u32,
}

impl TaggedId {
    #[must_use]
    pub fn new(sort: &str, id: u32) -> Self {
        Self {
            sort: sort.to_owned(),
            id,
        }
    }
}

impl fmt::Display for TaggedId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}#{}", self.sort, self.id)
    }
}

/// Raw justification stored on an edge in the proof forest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawReason {
    Explicit(String),
    Rule(String),
    Congruence {
        table: String,
        lhs_args: Vec<TaggedId>,
        rhs_args: Vec<TaggedId>,
    },
}

/// Resolved justification step in an [`Explanation`], with recursive sub-proofs for congruence.
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum ProofStepReason {
    Explicit(String),
    Rule(String),
    Congruence {
        table: String,
        child_proofs: Vec<Explanation>,
    },
}

/// A single equality step `from == to` justified by [`ProofStepReason`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ProofStep {
    pub from: TaggedId,
    pub to: TaggedId,
    pub reason: ProofStepReason,
}

/// A proof tree explaining why `lhs` and `rhs` belong to the same equivalence class.
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Explanation {
    pub lhs: TaggedId,
    pub rhs: TaggedId,
    pub steps: Vec<ProofStep>,
}

impl Explanation {
    /// Format this explanation as an indented multi-line proof trace.
    #[must_use]
    pub fn to_flat_string(&self) -> String {
        let mut out = String::new();
        self.write_indented(&mut out, 0);
        out
    }

    fn write_indented(&self, out: &mut String, indent: usize) {
        use std::fmt::Write as _;
        let pad = "  ".repeat(indent);
        if self.steps.is_empty() {
            let _ = writeln!(out, "{pad}{} == {} (reflexivity)", self.lhs, self.rhs);
            return;
        }
        let _ = writeln!(out, "{pad}{} == {}:", self.lhs, self.rhs);
        for step in &self.steps {
            match &step.reason {
                ProofStepReason::Explicit(label) => {
                    let _ = writeln!(
                        out,
                        "{pad}  {} == {} [explicit: {label}]",
                        step.from, step.to
                    );
                }
                ProofStepReason::Rule(label) => {
                    let _ = writeln!(out, "{pad}  {} == {} [rule: {label}]", step.from, step.to);
                }
                ProofStepReason::Congruence {
                    table,
                    child_proofs,
                } => {
                    let _ = writeln!(
                        out,
                        "{pad}  {} == {} [congruence on {table}]",
                        step.from, step.to
                    );
                    for child in child_proofs {
                        child.write_indented(out, indent + 2);
                    }
                }
            }
        }
    }
}

impl fmt::Display for Explanation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_flat_string())
    }
}

/// Compute a deterministic 64-bit fingerprint for an FD table key tuple.
#[inline]
pub fn hash_key<K: Hash>(key: &K) -> u64 {
    let mut hasher = FxHasher::default();
    key.hash(&mut hasher);
    hasher.finish()
}

/// Compact 8-byte `Copy` internal node ID using an interned sort index.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct InternedId {
    sort: u16,
    id: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum InternalReason {
    Explicit(String),
    Rule(String),
    Congruence {
        table: u16,
        lhs_args: Vec<InternedId>,
        rhs_args: Vec<InternedId>,
    },
}

type StoredRow = (Vec<InternedId>, u32);

#[derive(Clone, Debug)]
struct ExplainCheckpoint {
    undo_edges_pos: usize,
    undo_table_rows_pos: usize,
    id_to_sort_len: usize,
    id_to_table_len: usize,
}

/// Spanning-forest proof recorder stored optionally on `Unification`.
#[allow(clippy::module_name_repetitions)]
#[derive(Clone, Debug, Default)]
pub struct ExplainForest {
    sort_to_id: HashMap<String, u16>,
    id_to_sort: Vec<String>,
    table_to_id: HashMap<String, u16>,
    id_to_table: Vec<String>,
    edges: HashMap<InternedId, Vec<(InternedId, InternalReason)>>,
    table_rows: HashMap<(u16, u64), StoredRow>,
    staged_by_key: HashMap<(u16, u64, u32), VecDeque<StoredRow>>,
    staged_by_out: HashMap<(u16, u32), VecDeque<StoredRow>>,
    checkpoints: Vec<ExplainCheckpoint>,
    undo_edges: Vec<InternedId>,
    undo_table_rows: Vec<((u16, u64), Option<StoredRow>)>,
}

impl ExplainForest {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn clear(&mut self) {
        self.sort_to_id.clear();
        self.id_to_sort.clear();
        self.table_to_id.clear();
        self.id_to_table.clear();
        self.edges.clear();
        self.table_rows.clear();
        self.staged_by_key.clear();
        self.staged_by_out.clear();
        self.checkpoints.clear();
        self.undo_edges.clear();
        self.undo_table_rows.clear();
    }

    /// Push a lightweight `O(1)` checkpoint for undo-log rollback.
    #[inline]
    pub fn checkpoint(&mut self) {
        self.checkpoints.push(ExplainCheckpoint {
            undo_edges_pos: self.undo_edges.len(),
            undo_table_rows_pos: self.undo_table_rows.len(),
            id_to_sort_len: self.id_to_sort.len(),
            id_to_table_len: self.id_to_table.len(),
        });
    }

    /// Discard the most recent checkpoint, keeping all recorded proof edges and rows.
    #[inline]
    pub fn commit_checkpoint(&mut self) {
        self.checkpoints.pop();
        if self.checkpoints.is_empty() {
            self.undo_edges.clear();
            self.undo_table_rows.clear();
        }
    }

    /// Roll back to the most recent checkpoint in `O(Δ)` time.
    /// Returns `true` if a checkpoint was present and rolled back, or `false` if none existed.
    pub fn rollback(&mut self) -> bool {
        let Some(cp) = self.checkpoints.pop() else {
            return false;
        };
        for node in self.undo_edges.drain(cp.undo_edges_pos..).rev() {
            if let Some(list) = self.edges.get_mut(&node) {
                list.pop();
                if list.is_empty() {
                    self.edges.remove(&node);
                }
            }
        }
        for (key, old_val) in self.undo_table_rows.drain(cp.undo_table_rows_pos..).rev() {
            match old_val {
                Some(v) => {
                    self.table_rows.insert(key, v);
                }
                None => {
                    self.table_rows.remove(&key);
                }
            }
        }
        self.staged_by_key.clear();
        self.staged_by_out.clear();
        while self.id_to_sort.len() > cp.id_to_sort_len {
            if let Some(name) = self.id_to_sort.pop() {
                self.sort_to_id.remove(&name);
            }
        }
        while self.id_to_table.len() > cp.id_to_table_len {
            if let Some(name) = self.id_to_table.pop() {
                self.table_to_id.remove(&name);
            }
        }
        true
    }

    #[inline]
    fn intern_sort(&mut self, sort: &str) -> u16 {
        if let Some(&id) = self.sort_to_id.get(sort) {
            return id;
        }
        let id = u16::try_from(self.id_to_sort.len()).expect("ExplainForest sort overflow");
        let owned = sort.to_owned();
        self.id_to_sort.push(owned.clone());
        self.sort_to_id.insert(owned, id);
        id
    }

    #[inline]
    fn intern_table(&mut self, table: &str) -> u16 {
        if let Some(&id) = self.table_to_id.get(table) {
            return id;
        }
        let id = u16::try_from(self.id_to_table.len()).expect("ExplainForest table overflow");
        let owned = table.to_owned();
        self.id_to_table.push(owned.clone());
        self.table_to_id.insert(owned, id);
        id
    }

    #[inline]
    fn intern_tagged(&mut self, t: &TaggedId) -> InternedId {
        InternedId {
            sort: self.intern_sort(&t.sort),
            id: t.id,
        }
    }

    #[inline]
    fn resolve_tagged(&self, id: InternedId) -> TaggedId {
        TaggedId {
            sort: self.id_to_sort[id.sort as usize].clone(),
            id: id.id,
        }
    }

    #[inline]
    fn push_edge(&mut self, from: InternedId, to: InternedId, reason: InternalReason) {
        if !self.checkpoints.is_empty() {
            self.undo_edges.push(from);
        }
        self.edges.entry(from).or_default().push((to, reason));
    }

    fn record_union_internal(&mut self, ta: InternedId, tb: InternedId, reason: InternalReason) {
        if ta == tb {
            return;
        }
        let rev_reason = match &reason {
            InternalReason::Congruence {
                table,
                lhs_args,
                rhs_args,
            } => InternalReason::Congruence {
                table: *table,
                lhs_args: rhs_args.clone(),
                rhs_args: lhs_args.clone(),
            },
            InternalReason::Explicit(s) => InternalReason::Explicit(s.clone()),
            InternalReason::Rule(s) => InternalReason::Rule(s.clone()),
        };
        self.push_edge(ta, tb, reason);
        self.push_edge(tb, ta, rev_reason);
    }

    /// Record a direct union edge (from a rule or explicit `theory.union` call).
    pub fn record_union(&mut self, sort: &str, a: u32, b: u32, reason: RawReason) {
        if a == b {
            return;
        }
        let sort_id = self.intern_sort(sort);
        let ta = InternedId {
            sort: sort_id,
            id: a,
        };
        let tb = InternedId {
            sort: sort_id,
            id: b,
        };
        let internal = match reason {
            RawReason::Explicit(s) => InternalReason::Explicit(s),
            RawReason::Rule(s) => InternalReason::Rule(s),
            RawReason::Congruence {
                table,
                lhs_args,
                rhs_args,
            } => {
                let tid = self.intern_table(&table);
                let lhs = lhs_args.iter().map(|t| self.intern_tagged(t)).collect();
                let rhs = rhs_args.iter().map(|t| self.intern_tagged(t)).collect();
                InternalReason::Congruence {
                    table: tid,
                    lhs_args: lhs,
                    rhs_args: rhs,
                }
            }
        };
        self.record_union_internal(ta, tb, internal);
    }

    /// Stage the original raw row of an uprooted FD entry keyed by its new canonical key hash
    /// and current output e-class, avoiding provenance ambiguity when multiple rows share an output.
    pub fn stage_uprooted_for_key(
        &mut self,
        table: &str,
        old_key_hash: u64,
        new_canon_key_hash: u64,
        current_out: u32,
    ) {
        let Some(&tid) = self.table_to_id.get(table) else {
            return;
        };
        let key = (tid, old_key_hash);
        if let Some(orig) = self.table_rows.remove(&key) {
            if !self.checkpoints.is_empty() {
                self.undo_table_rows.push((key, Some(orig.clone())));
            }
            self.staged_by_key
                .entry((tid, new_canon_key_hash, current_out))
                .or_default()
                .push_back(orig);
        }
    }

    /// Stage the original raw row of an uprooted FD entry so re-insertion preserves its provenance.
    pub fn stage_uprooted(&mut self, table: &str, old_key_hash: u64, current_out: u32) {
        let Some(&tid) = self.table_to_id.get(table) else {
            return;
        };
        let key = (tid, old_key_hash);
        if let Some(orig) = self.table_rows.remove(&key) {
            if !self.checkpoints.is_empty() {
                self.undo_table_rows.push((key, Some(orig.clone())));
            }
            self.staged_by_out
                .entry((tid, current_out))
                .or_default()
                .push_back(orig);
        }
    }

    /// Clear any remaining staged uproots for `table` after a rebuild pass.
    pub fn clear_staged(&mut self, table: &str) {
        let Some(&tid) = self.table_to_id.get(table) else {
            return;
        };
        if !self.staged_by_key.is_empty() {
            self.staged_by_key.retain(|&(t, _, _), _| t != tid);
        }
        if !self.staged_by_out.is_empty() {
            self.staged_by_out.retain(|&(t, _), _| t != tid);
        }
    }

    fn nodes_connected(&self, a: InternedId, b: InternedId) -> bool {
        if a == b {
            return true;
        }
        let mut visited: HashSet<InternedId> = HashSet::default();
        let mut queue: VecDeque<InternedId> = VecDeque::new();
        visited.insert(a);
        queue.push_back(a);
        while let Some(cur) = queue.pop_front() {
            if let Some(neighbors) = self.edges.get(&cur) {
                for &(next, _) in neighbors {
                    if next == b {
                        return true;
                    }
                    if visited.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
        }
        false
    }

    fn args_compatible(&self, orig_args: &[InternedId], raw_args: &[InternedId]) -> bool {
        orig_args.len() == raw_args.len()
            && orig_args
                .iter()
                .zip(raw_args.iter())
                .all(|(&o, &r)| self.nodes_connected(o, r))
    }

    fn resolve_orig(
        &mut self,
        tid: u16,
        canon_key_hash: u64,
        raw_args: Vec<InternedId>,
        raw_out: u32,
    ) -> StoredRow {
        if let Some(queue) = self.staged_by_key.get_mut(&(tid, canon_key_hash, raw_out))
            && let Some(orig) = queue.pop_front()
        {
            return orig;
        }
        if let Some(queue) = self.staged_by_out.get(&(tid, raw_out))
            && !queue.is_empty()
        {
            let matched_idx = if queue.len() == 1 {
                Some(0)
            } else {
                queue
                    .iter()
                    .position(|(orig_args, _)| self.args_compatible(orig_args, &raw_args))
                    .or(Some(0))
            };
            if let Some(idx) = matched_idx
                && let Some(queue) = self.staged_by_out.get_mut(&(tid, raw_out))
                && let Some(orig) = queue.remove(idx)
            {
                return orig;
            }
        }
        (raw_args, raw_out)
    }

    /// Register a newly inserted canonical row's original raw arguments and output e-class.
    pub fn register_row(
        &mut self,
        table: &str,
        canon_key_hash: u64,
        raw_args: Vec<TaggedId>,
        raw_out: u32,
    ) {
        let tid = self.intern_table(table);
        let interned_args: Vec<InternedId> =
            raw_args.iter().map(|t| self.intern_tagged(t)).collect();
        let orig = self.resolve_orig(tid, canon_key_hash, interned_args, raw_out);
        let key = (tid, canon_key_hash);
        if !self.table_rows.contains_key(&key) {
            if !self.checkpoints.is_empty() {
                self.undo_table_rows.push((key, None));
            }
            self.table_rows.insert(key, orig);
        }
    }

    /// Record a congruence merge when two distinct e-classes collide on the same canonical key.
    pub fn record_congruence(
        &mut self,
        table: &str,
        out_sort: &str,
        canon_key_hash: u64,
        raw_args: Vec<TaggedId>,
        raw_out: u32,
        existing_out: u32,
    ) {
        let tid = self.intern_table(table);
        let out_sort_id = self.intern_sort(out_sort);
        let interned_args: Vec<InternedId> =
            raw_args.iter().map(|t| self.intern_tagged(t)).collect();
        let (rhs_args, rhs_out) = self.resolve_orig(tid, canon_key_hash, interned_args, raw_out);
        let (lhs_args, lhs_out) = self
            .table_rows
            .get(&(tid, canon_key_hash))
            .cloned()
            .unwrap_or_else(|| (rhs_args.clone(), existing_out));
        self.record_union_internal(
            InternedId {
                sort: out_sort_id,
                id: lhs_out,
            },
            InternedId {
                sort: out_sort_id,
                id: rhs_out,
            },
            InternalReason::Congruence {
                table: tid,
                lhs_args,
                rhs_args,
            },
        );
    }

    /// Explain why `TaggedId(sort, a)` and `TaggedId(sort, b)` are equivalent, returning `None`
    /// if no recorded proof path connects them.
    #[must_use]
    pub fn explain(&self, sort: &str, a: u32, b: u32) -> Option<Explanation> {
        if a == b {
            let tid = TaggedId::new(sort, a);
            return Some(Explanation {
                lhs: tid.clone(),
                rhs: tid,
                steps: Vec::new(),
            });
        }
        let &sort_id = self.sort_to_id.get(sort)?;
        let start = InternedId {
            sort: sort_id,
            id: a,
        };
        let goal = InternedId {
            sort: sort_id,
            id: b,
        };
        let mut active: HashSet<(InternedId, InternedId)> = HashSet::default();
        let mut memo: HashMap<(InternedId, InternedId), Option<Explanation>> = HashMap::default();
        self.explain_tagged(start, goal, &mut active, &mut memo)
    }

    fn explain_tagged(
        &self,
        start: InternedId,
        goal: InternedId,
        active: &mut HashSet<(InternedId, InternedId)>,
        memo: &mut HashMap<(InternedId, InternedId), Option<Explanation>>,
    ) -> Option<Explanation> {
        if start == goal {
            let t = self.resolve_tagged(start);
            return Some(Explanation {
                lhs: t.clone(),
                rhs: t,
                steps: Vec::new(),
            });
        }
        let pair = (start, goal);
        if let Some(cached) = memo.get(&pair) {
            return cached.clone();
        }
        if !active.insert(pair) {
            return None;
        }

        // BFS over the proof forest for the shortest path from `start` to `goal`.
        let mut parent: HashMap<InternedId, (InternedId, &InternalReason)> = HashMap::default();
        let mut visited: HashSet<InternedId> = HashSet::default();
        let mut queue: VecDeque<InternedId> = VecDeque::new();
        visited.insert(start);
        queue.push_back(start);

        let mut found = false;
        while let Some(cur) = queue.pop_front() {
            if cur == goal {
                found = true;
                break;
            }
            if let Some(neighbors) = self.edges.get(&cur) {
                for (next, reason) in neighbors {
                    if visited.insert(*next) {
                        parent.insert(*next, (cur, reason));
                        queue.push_back(*next);
                    }
                }
            }
        }

        if !found {
            active.remove(&pair);
            memo.insert(pair, None);
            return None;
        }

        // Reconstruct path from `start` to `goal`.
        let mut raw_steps = Vec::new();
        let mut cur = goal;
        while cur != start {
            let (prev, reason) = parent.remove(&cur)?;
            raw_steps.push((prev, cur, reason));
            cur = prev;
        }
        raw_steps.reverse();

        let mut steps = Vec::with_capacity(raw_steps.len());
        for (from, to, raw_reason) in raw_steps {
            let reason = match raw_reason {
                InternalReason::Explicit(label) => ProofStepReason::Explicit(label.clone()),
                InternalReason::Rule(label) => ProofStepReason::Rule(label.clone()),
                InternalReason::Congruence {
                    table,
                    lhs_args,
                    rhs_args,
                } => {
                    let mut child_proofs = Vec::new();
                    for (&la, &ra) in lhs_args.iter().zip(rhs_args.iter()) {
                        if la != ra
                            && let Some(sub) = self.explain_tagged(la, ra, active, memo)
                        {
                            child_proofs.push(sub);
                        }
                    }
                    ProofStepReason::Congruence {
                        table: self.id_to_table[*table as usize].clone(),
                        child_proofs,
                    }
                }
            };
            steps.push(ProofStep {
                from: self.resolve_tagged(from),
                to: self.resolve_tagged(to),
                reason,
            });
        }

        active.remove(&pair);
        let exp = Explanation {
            lhs: self.resolve_tagged(start),
            rhs: self.resolve_tagged(goal),
            steps,
        };
        memo.insert(pair, Some(exp.clone()));
        Some(exp)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explain_rollback_and_nested_checkpoints() {
        let mut ex = ExplainForest::new();
        assert!(!ex.rollback());

        ex.record_union("Expr", 0, 1, RawReason::Explicit("base".to_owned()));
        assert!(ex.explain("Expr", 0, 1).is_some());

        ex.checkpoint();
        ex.record_union("Expr", 1, 2, RawReason::Rule("r1".to_owned()));
        ex.register_row("F", hash_key(&(0_u32,)), vec![TaggedId::new("Expr", 0)], 10);
        assert!(ex.explain("Expr", 0, 2).is_some());

        ex.checkpoint();
        ex.record_union("Expr", 2, 3, RawReason::Rule("r2".to_owned()));
        ex.record_congruence(
            "F",
            "Expr",
            hash_key(&(0_u32,)),
            vec![TaggedId::new("Expr", 1)],
            11,
            10,
        );
        assert!(ex.explain("Expr", 0, 3).is_some());
        assert!(ex.explain("Expr", 10, 11).is_some());

        // Rollback inner checkpoint
        assert!(ex.rollback());
        assert!(ex.explain("Expr", 0, 2).is_some());
        assert!(ex.explain("Expr", 0, 3).is_none());
        assert!(ex.explain("Expr", 10, 11).is_none());

        // Commit / rollback outer checkpoint
        assert!(ex.rollback());
        assert!(ex.explain("Expr", 0, 1).is_some());
        assert!(ex.explain("Expr", 0, 2).is_none());
        assert!(!ex.rollback());
    }

    #[test]
    fn multi_uproot_same_output_preserves_exact_provenance() {
        // Two distinct rows F(a1) = r and F(a2) = r are both uprooted in the same pass:
        // a1 -> k1, a2 -> k2 (with k1 != k2), and re-inserted in REVERSED order (k2 then k1).
        // Later F(k1) collides with F(b1) = out_other (where b1 == k1).
        // Congruence proof MUST explain a1 == b1 (NOT a2 == b1!).
        let mut ex = ExplainForest::new();
        let (a1, a2, k1, k2, b1, r, out_other) = (10, 20, 1, 2, 30, 100, 200);
        ex.register_row("F", hash_key(&(a1,)), vec![TaggedId::new("E", a1)], r);
        ex.register_row("F", hash_key(&(a2,)), vec![TaggedId::new("E", a2)], r);

        ex.record_union("E", a1, k1, RawReason::Rule("a1_to_k1".to_owned()));
        ex.record_union("E", a2, k2, RawReason::Rule("a2_to_k2".to_owned()));
        ex.record_union("E", b1, k1, RawReason::Rule("b1_to_k1".to_owned()));

        // Stage both uproots using legacy stage_uprooted (no new_canon_key_hash)
        ex.stage_uprooted("F", hash_key(&(a1,)), r);
        ex.stage_uprooted("F", hash_key(&(a2,)), r);

        // Re-insert in REVERSED order: k2 first, then k1!
        ex.register_row("F", hash_key(&(k2,)), vec![TaggedId::new("E", k2)], r);
        ex.register_row("F", hash_key(&(k1,)), vec![TaggedId::new("E", k1)], r);
        ex.clear_staged("F");

        // Now F(b1) = out_other collides at canonical key k1:
        ex.record_congruence(
            "F",
            "E",
            hash_key(&(k1,)),
            vec![TaggedId::new("E", b1)],
            out_other,
            r,
        );

        let exp = ex.explain("E", r, out_other).expect("congruence proof");
        assert_eq!(exp.steps.len(), 1);
        match &exp.steps[0].reason {
            ProofStepReason::Congruence {
                table,
                child_proofs,
            } => {
                assert_eq!(table, "F");
                assert_eq!(child_proofs.len(), 1);
                // Child proof connects a1 (10) to b1 (30), NOT a2 (20)!
                assert_eq!(child_proofs[0].lhs, TaggedId::new("E", a1));
                assert_eq!(child_proofs[0].rhs, TaggedId::new("E", b1));
            }
            other => panic!("expected congruence, got {other:?}"),
        }
    }

    #[test]
    fn stage_uprooted_for_key_exact_matching() {
        let mut ex = ExplainForest::new();
        let (a1, a2, k1, k2, b1, r, out_other) = (10, 20, 1, 2, 30, 100, 200);
        ex.register_row("F", hash_key(&(a1,)), vec![TaggedId::new("E", a1)], r);
        ex.register_row("F", hash_key(&(a2,)), vec![TaggedId::new("E", a2)], r);
        ex.record_union("E", a1, k1, RawReason::Rule("a1_to_k1".to_owned()));
        ex.record_union("E", a2, k2, RawReason::Rule("a2_to_k2".to_owned()));
        ex.record_union("E", b1, k1, RawReason::Rule("b1_to_k1".to_owned()));

        ex.stage_uprooted_for_key("F", hash_key(&(a1,)), hash_key(&(k1,)), r);
        ex.stage_uprooted_for_key("F", hash_key(&(a2,)), hash_key(&(k2,)), r);

        ex.register_row("F", hash_key(&(k2,)), vec![TaggedId::new("E", k2)], r);
        ex.register_row("F", hash_key(&(k1,)), vec![TaggedId::new("E", k1)], r);
        ex.clear_staged("F");

        ex.record_congruence(
            "F",
            "E",
            hash_key(&(k1,)),
            vec![TaggedId::new("E", b1)],
            out_other,
            r,
        );

        let exp = ex.explain("E", r, out_other).expect("congruence proof");
        match &exp.steps[0].reason {
            ProofStepReason::Congruence { child_proofs, .. } => {
                assert_eq!(child_proofs.len(), 1);
                assert_eq!(child_proofs[0].lhs, TaggedId::new("E", a1));
                assert_eq!(child_proofs[0].rhs, TaggedId::new("E", b1));
            }
            other => panic!("expected congruence, got {other:?}"),
        }
    }

    #[test]
    fn shared_congruence_dag_memoizes_cleanly() {
        let mut ex = ExplainForest::new();
        // Build a 40-step base chain: 0 == 1 == ... == 40
        for i in 0_u32..40 {
            ex.record_union("E", i, i + 1, RawReason::Rule("step".to_owned()));
        }
        // Build a 10-level binary congruence diamond over (0, 40):
        // level k: lhs_k = Pair(lhs_{k-1}, lhs_{k-1}), rhs_k = Pair(rhs_{k-1}, rhs_{k-1})
        let mut prev_l = 0_u32;
        let mut prev_r = 40_u32;
        for level in 1_u32..=10 {
            let cur_l = 100 + level * 2;
            let cur_r = 100 + level * 2 + 1;
            ex.record_union(
                "E",
                cur_l,
                cur_r,
                RawReason::Congruence {
                    table: "Pair".to_owned(),
                    lhs_args: vec![TaggedId::new("E", prev_l), TaggedId::new("E", prev_l)],
                    rhs_args: vec![TaggedId::new("E", prev_r), TaggedId::new("E", prev_r)],
                },
            );
            prev_l = cur_l;
            prev_r = cur_r;
        }
        let exp = ex.explain("E", prev_l, prev_r).expect("diamond proof");
        assert_eq!(exp.steps.len(), 1);
        match &exp.steps[0].reason {
            ProofStepReason::Congruence {
                table,
                child_proofs,
            } => {
                assert_eq!(table, "Pair");
                assert_eq!(child_proofs.len(), 2);
                assert_eq!(child_proofs[0], child_proofs[1]);
            }
            other => panic!("expected congruence, got {other:?}"),
        }
    }
}
