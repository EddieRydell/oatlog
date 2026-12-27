//! Opt-in proof-producing union-find and congruence explanation forest.

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fmt,
    hash::{DefaultHasher, Hash, Hasher as _},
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

/// Compute a 64-bit fingerprint for an FD table key tuple.
#[inline]
pub fn hash_key<K: Hash>(key: &K) -> u64 {
    let mut hasher = DefaultHasher::new();
    key.hash(&mut hasher);
    hasher.finish()
}

/// Spanning-forest proof recorder stored optionally on `Unification`.
#[allow(clippy::module_name_repetitions)]
#[derive(Clone, Debug, Default)]
pub struct ExplainForest {
    edges: BTreeMap<TaggedId, Vec<(TaggedId, RawReason)>>,
    table_rows: BTreeMap<(String, u64), (Vec<TaggedId>, u32)>,
    staged_uproots: BTreeMap<(String, u32), Vec<(Vec<TaggedId>, u32)>>,
}

impl ExplainForest {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn clear(&mut self) {
        self.edges.clear();
        self.table_rows.clear();
        self.staged_uproots.clear();
    }

    /// Record a direct union edge (from a rule or explicit `theory.union` call).
    pub fn record_union(&mut self, sort: &str, a: u32, b: u32, reason: RawReason) {
        if a == b {
            return;
        }
        let ta = TaggedId::new(sort, a);
        let tb = TaggedId::new(sort, b);
        self.edges
            .entry(ta.clone())
            .or_default()
            .push((tb.clone(), reason.clone()));
        let rev_reason = match reason {
            RawReason::Congruence {
                table,
                lhs_args,
                rhs_args,
            } => RawReason::Congruence {
                table,
                lhs_args: rhs_args,
                rhs_args: lhs_args,
            },
            other => other,
        };
        self.edges.entry(tb).or_default().push((ta, rev_reason));
    }

    /// Stage the original raw row of an uprooted FD entry so re-insertion preserves its provenance.
    pub fn stage_uprooted(&mut self, table: &str, old_key_hash: u64, current_out: u32) {
        if let Some(orig) = self.table_rows.remove(&(table.to_owned(), old_key_hash)) {
            self.staged_uproots
                .entry((table.to_owned(), current_out))
                .or_default()
                .push(orig);
        }
    }

    /// Clear any remaining staged uproots for `table` after a rebuild pass.
    pub fn clear_staged(&mut self, table: &str) {
        self.staged_uproots.retain(|(t, _), _| t != table);
    }

    fn resolve_orig(
        &mut self,
        table: &str,
        raw_args: Vec<TaggedId>,
        raw_out: u32,
    ) -> (Vec<TaggedId>, u32) {
        if let Some(queue) = self.staged_uproots.get_mut(&(table.to_owned(), raw_out))
            && let Some(orig) = queue.pop()
        {
            return orig;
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
        let orig = self.resolve_orig(table, raw_args, raw_out);
        self.table_rows
            .entry((table.to_owned(), canon_key_hash))
            .or_insert(orig);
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
        let (rhs_args, rhs_out) = self.resolve_orig(table, raw_args, raw_out);
        let (lhs_args, lhs_out) = self
            .table_rows
            .get(&(table.to_owned(), canon_key_hash))
            .cloned()
            .unwrap_or_else(|| (rhs_args.clone(), existing_out));
        self.record_union(
            out_sort,
            lhs_out,
            rhs_out,
            RawReason::Congruence {
                table: table.to_owned(),
                lhs_args,
                rhs_args,
            },
        );
    }

    /// Explain why `TaggedId(sort, a)` and `TaggedId(sort, b)` are equivalent, returning `None`
    /// if no recorded proof path connects them.
    #[must_use]
    pub fn explain(&self, sort: &str, a: u32, b: u32) -> Option<Explanation> {
        let start = TaggedId::new(sort, a);
        let goal = TaggedId::new(sort, b);
        self.explain_tagged(&start, &goal, &mut BTreeSet::new())
    }

    fn explain_tagged(
        &self,
        start: &TaggedId,
        goal: &TaggedId,
        active: &mut BTreeSet<(TaggedId, TaggedId)>,
    ) -> Option<Explanation> {
        if start == goal {
            return Some(Explanation {
                lhs: start.clone(),
                rhs: goal.clone(),
                steps: Vec::new(),
            });
        }
        let pair = (start.clone(), goal.clone());
        if !active.insert(pair.clone()) {
            return None;
        }

        // BFS over the proof forest for the shortest path from `start` to `goal`.
        let mut parent: BTreeMap<TaggedId, (TaggedId, RawReason)> = BTreeMap::new();
        let mut visited: BTreeSet<TaggedId> = BTreeSet::new();
        let mut queue: VecDeque<TaggedId> = VecDeque::new();
        visited.insert(start.clone());
        queue.push_back(start.clone());

        let mut found = false;
        while let Some(cur) = queue.pop_front() {
            if &cur == goal {
                found = true;
                break;
            }
            if let Some(neighbors) = self.edges.get(&cur) {
                for (next, reason) in neighbors {
                    if visited.insert(next.clone()) {
                        parent.insert(next.clone(), (cur.clone(), reason.clone()));
                        queue.push_back(next.clone());
                    }
                }
            }
        }

        if !found {
            active.remove(&pair);
            return None;
        }

        // Reconstruct path from `start` to `goal`.
        let mut raw_steps = Vec::new();
        let mut cur = goal.clone();
        while &cur != start {
            let (prev, reason) = parent.remove(&cur)?;
            raw_steps.push((prev.clone(), cur, reason));
            cur = prev;
        }
        raw_steps.reverse();

        let mut steps = Vec::with_capacity(raw_steps.len());
        for (from, to, raw_reason) in raw_steps {
            let reason = match raw_reason {
                RawReason::Explicit(label) => ProofStepReason::Explicit(label),
                RawReason::Rule(label) => ProofStepReason::Rule(label),
                RawReason::Congruence {
                    table,
                    lhs_args,
                    rhs_args,
                } => {
                    let mut child_proofs = Vec::new();
                    for (la, ra) in lhs_args.iter().zip(rhs_args.iter()) {
                        if la != ra
                            && let Some(sub) = self.explain_tagged(la, ra, active)
                        {
                            child_proofs.push(sub);
                        }
                    }
                    ProofStepReason::Congruence {
                        table,
                        child_proofs,
                    }
                }
            };
            steps.push(ProofStep { from, to, reason });
        }

        active.remove(&pair);
        Some(Explanation {
            lhs: start.clone(),
            rhs: goal.clone(),
            steps,
        })
    }
}
