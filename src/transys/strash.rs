use super::{Transys, certify::Restore};
use giputils::hash::{GHashMap, GHashSet};
use log::info;
use logicrs::{Lit, LitFixedVec, VarLMap};
use std::{collections::hash_map::Entry, time::Instant};

// Partition clauses by the polarity of the output, omitting the output ID.
// Sorting the two partitions also gives complemented definitions the same key.
#[derive(PartialEq, Eq, Hash)]
struct Definition([Vec<Vec<Lit>>; 2]);

impl Definition {
    fn new(rel: &[LitFixedVec], replace: &VarLMap) -> (Self, bool) {
        let mut parts = [Vec::new(), Vec::new()];
        for clause in rel {
            let (&output, inputs) = clause.split_last().unwrap();
            let mut body: Vec<_> = inputs
                .iter()
                .copied()
                .filter(|&l| l != output)
                .map(|l| replace.map_lit(l).unwrap_or(l))
                .collect();
            body.sort_unstable();
            body.dedup();
            if body.contains(&Lit::TRUE)
                || body.contains(&!output)
                || body.windows(2).any(|w| w[0] == !w[1])
            {
                continue;
            }
            body.retain(|&l| l != Lit::FALSE);
            parts[output.polarity() as usize].push(body);
        }
        for part in &mut parts {
            part.sort_unstable();
            part.dedup();
        }
        let inverted = parts[0] > parts[1];
        if inverted {
            parts.swap(0, 1);
        }
        (Self(parts), inverted)
    }
}

impl Transys {
    // Internal relations here are combinational gate definitions.
    pub(super) fn strash(&mut self, rst: &mut Restore) {
        let start = Instant::now();
        let mut replace = VarLMap::new();
        let mut table = GHashMap::new();
        let interface: GHashSet<_> = self.input.iter().chain(&self.latch).copied().collect();
        for v in self.rel.var_iter_woc() {
            if self.rel.is_leaf(v) || interface.contains(&v) {
                continue;
            }
            let (key, inverted) = Definition::new(&self.rel[v], &replace);
            match table.entry(key) {
                Entry::Vacant(entry) => {
                    entry.insert(v.lit().not_if(inverted));
                }
                Entry::Occupied(entry) => {
                    replace.insert(v, entry.get().not_if(inverted));
                }
            }
        }
        drop(table);
        if !replace.is_empty() {
            self.replace(&replace, rst);
            self.rearrange(rst);
        }
        info!(
            "dagcnf strash: merged {} nodes in {:.3}s",
            replace.len(),
            start.elapsed().as_secs_f64()
        );
    }
}
