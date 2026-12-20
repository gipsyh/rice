use super::IC3;
use crate::{
    BlCex,
    ic3::IC3Config,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use giputils::hash::{GHashMap, GHashSet};
use log::{debug, info};
use logicrs::{LitVec, Var, satif::Satif};
use rand::seq::SliceRandom;

pub struct LocalAbs {
    refine: GHashSet<Var>,
    uts: TransysUnroll<Transys>,
    solver: Box<dyn Satif>,
    opt: GHashMap<Var, Var>,
    opt_rev: GHashMap<Var, Var>,
    foundcex: bool,
}

impl LocalAbs {
    pub fn new(ts: &Transys, cfg: &IC3Config) -> Self {
        let mut refine = GHashSet::new();
        refine.insert(Var::CONST);
        refine.extend(ts.bad.iter().map(|l| l.var()));
        if !cfg.abs_cst {
            refine.extend(ts.constraint.iter().map(|l| l.var()))
        }
        if !cfg.abs_trans {
            refine.extend(ts.next.values().map(|l| l.var()));
        }
        Self::with_refinement(ts, cfg, refine)
    }

    fn with_refinement(ts: &Transys, cfg: &IC3Config, refine: GHashSet<Var>) -> Self {
        let mut uts = TransysUnroll::new(ts);
        if cfg.abs_trans {
            uts.enable_optional_connect();
        }
        if cfg.abs_cst {
            uts.enable_optional_constraint();
        }
        let mut solver: Box<dyn Satif> = Box::new(cadical::CaDiCaL::new());
        uts.load_trans(solver.as_mut(), 0, !cfg.abs_cst);
        uts.ts.load_init(solver.as_mut());
        let opt = uts.opt.clone();
        let opt_rev: GHashMap<Var, Var> = opt.iter().map(|(k, v)| (*v, *k)).collect();
        for r in refine.iter() {
            if let Some(o) = opt.get(r) {
                solver.add_clause(&[o.lit()]);
            }
        }
        Self {
            refine,
            uts,
            solver,
            opt,
            opt_rev,
            foundcex: false,
        }
    }

    pub fn clear_cex(&mut self) {
        self.foundcex = false;
    }

    pub fn cex(&self) -> Option<BlCex> {
        if !self.foundcex {
            return None;
        }
        Some(self.uts.cex(self.solver.as_ref()))
    }

    #[inline]
    pub fn refine_has(&self, x: Var) -> bool {
        self.refine.contains(&x)
    }

    fn check(&mut self, prop: usize, mut assumps: LitVec) -> Option<LitVec> {
        let olen = assumps.len();
        assumps.push(self.uts.lit_next(self.uts.bad[prop], self.uts.num_unroll));
        if self.solver.solve(&assumps) {
            None
        } else {
            assumps.truncate(olen);
            assumps.retain(|&l| self.solver.unsat_has(l));
            Some(assumps)
        }
    }
}

impl IC3 {
    pub(super) fn check_cex_by_bmc(&mut self, depth: usize) -> bool {
        debug!("localabs: checking cex by bmc with depth {depth}");
        // A new obligation (or property) can be shallower. Constraints
        // loaded beyond its endpoint could rule out a real finite witness.
        // Keep the refined transition variables, but discard that suffix.
        if depth < self.localabs.uts.num_unroll {
            let refine = std::mem::take(&mut self.localabs.refine);
            self.localabs = LocalAbs::with_refinement(&self.ts, &self.cfg, refine);
        }
        for k in self.localabs.uts.num_unroll + 1..=depth {
            self.localabs.uts.unroll();
            self.localabs
                .uts
                .load_trans(self.localabs.solver.as_mut(), k, !self.cfg.abs_cst);
        }
        let mut assump = LitVec::new();
        for (k, v) in self.localabs.opt.iter() {
            if !self.localabs.refine.contains(k) {
                assump.push(v.lit());
            }
        }
        assump.shuffle(&mut self.rng);
        if let Some(assump) = self.localabs.check(self.prop, assump) {
            for l in assump {
                let ln = self.localabs.opt_rev[&l.var()];
                assert!(!self.localabs.refine.contains(&ln));
                self.localabs.refine.insert(ln);
                self.localabs.solver.add_clause(&[l]);
            }
            info!("localabs: refine size: {}", self.localabs.refine.len());
            false
        } else {
            info!("localabs: cex checking passed");
            self.localabs.foundcex = true;
            true
        }
    }
}
