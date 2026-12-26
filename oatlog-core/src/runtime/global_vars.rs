use crate::runtime::{EclassRepr, RelationElement, TimeStamp, UnionFind};

#[derive(Default, Debug)]
pub struct GlobalVars<T>(Vec<GlobalVar<T>>);

#[derive(Copy, Clone, Debug)]
struct GlobalVar<T> {
    val: T,
    ts: TimeStamp,
    next: Option<T>,
}

impl<T: RelationElement> GlobalVars<T> {
    pub fn define(&mut self, id: usize, val: T) {
        assert_eq!(id, self.0.len());
        self.0.push(GlobalVar {
            val,
            ts: TimeStamp(0),
            next: Some(val),
        });
    }
    pub fn set(&mut self, id: usize, val: T, merge: impl FnOnce(T, T) -> T) {
        let x = &mut self.0[id];
        if val == x.val {
            return;
        }
        x.next = Some(merge(x.next.unwrap_or(x.val), val));
    }
    #[must_use]
    pub fn has_pending(&self) -> bool {
        self.0.iter().any(|x| x.next.is_some())
    }
    pub fn update_finalize(&mut self, latest_timestamp: TimeStamp) -> bool {
        let mut changed = false;
        for GlobalVar { val, ts, next } in &mut self.0 {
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
        self.0[id].val
    }
    #[must_use]
    pub fn get_since(&self, id: usize, since: TimeStamp) -> Option<T> {
        let x = self.0[id];
        (x.ts > since).then_some(x.val)
    }
    #[must_use]
    pub fn get_old(&self, id: usize, since: TimeStamp) -> Option<T> {
        let x = self.0[id];
        (x.ts <= since).then_some(x.val)
    }
}
impl<T: EclassRepr> GlobalVars<T> {
    pub fn update(&mut self, uf: &mut UnionFind<T>) {
        for GlobalVar { val, ts: _, next } in &mut self.0 {
            if let Some(next) = next {
                *next = uf.find(*next);
            } else if *val != uf.find(*val) {
                *next = Some(uf.find(*val));
            }
        }
    }
}
