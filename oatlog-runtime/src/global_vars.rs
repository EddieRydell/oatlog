use crate::{EclassRepr, RelationElement, TimeStamp, UnionFind};

#[derive(Clone, Default, Debug)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct GlobalVars<T>(Vec<Option<GlobalVar<T>>>);

#[derive(Copy, Clone, Debug)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
struct GlobalVar<T> {
    val: T,
    ts: TimeStamp,
    next: Option<T>,
}

impl<T: RelationElement> GlobalVars<T> {
    pub fn define(&mut self, id: usize, val: T) {
        if id >= self.0.len() {
            self.0.resize(id + 1, None);
        }
        self.0[id] = Some(GlobalVar {
            val,
            ts: TimeStamp(0),
            next: Some(val),
        });
    }
    pub fn set(&mut self, id: usize, val: T, merge: impl FnOnce(T, T) -> T) {
        let x = self.0[id].as_mut().expect("unset global variable");
        if val == x.val {
            return;
        }
        x.next = Some(merge(x.next.unwrap_or(x.val), val));
    }
    #[must_use]
    pub fn has_pending(&self) -> bool {
        self.0.iter().flatten().any(|x| x.next.is_some())
    }
    pub fn update_finalize(&mut self, latest_timestamp: TimeStamp) -> bool {
        let mut changed = false;
        for GlobalVar { val, ts, next } in self.0.iter_mut().flatten() {
            if let Some(val2) = next.take() {
                *val = val2;
                *ts = latest_timestamp;
                changed = true;
            }
        }
        changed
    }
    #[must_use]
    pub fn get(&self, id: usize) -> T {
        self.0[id].expect("unset global variable").val
    }
    #[must_use]
    pub fn get_since(&self, id: usize, since: TimeStamp) -> Option<T> {
        let x = self.0.get(id).copied().flatten()?;
        (x.ts > since).then_some(x.val)
    }
    #[must_use]
    pub fn get_old(&self, id: usize, since: TimeStamp) -> Option<T> {
        let x = self.0.get(id).copied().flatten()?;
        (x.ts <= since).then_some(x.val)
    }
    #[inline]
    #[must_use]
    pub fn last_modified(&self, id: usize) -> TimeStamp {
        self.0
            .get(id)
            .copied()
            .flatten()
            .map_or(TimeStamp(0), |x| x.ts)
    }
    #[inline]
    pub fn clear(&mut self) {
        self.0.clear();
    }
    pub fn update_with(&mut self, mut canon: impl FnMut(T) -> T) {
        for GlobalVar { val, ts: _, next } in self.0.iter_mut().flatten() {
            if let Some(n) = next {
                *n = canon(*n);
            } else {
                let c = canon(*val);
                if *val != c {
                    *next = Some(c);
                }
            }
        }
    }
}
impl<T: EclassRepr> GlobalVars<T> {
    pub fn update(&mut self, uf: &mut UnionFind<T>) {
        for GlobalVar { val, ts: _, next } in self.0.iter_mut().flatten() {
            if let Some(next) = next {
                *next = uf.find(*next);
            } else if *val != uf.find(*val) {
                *next = Some(uf.find(*val));
            }
        }
    }
}
