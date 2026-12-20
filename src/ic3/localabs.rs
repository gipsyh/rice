use super::{IC3, proofoblig::ProofObligation};
use crate::{
    BlCex,
    ic3::IC3Config,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use giputils::hash::{GHashMap, GHashSet};
use log::{debug, info};
use logicrs::{Lit, LitVec, Var, satif::Satif};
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

    fn extend(&mut self, depth: usize) {
        assert!(depth >= self.uts.num_unroll);
        while self.uts.num_unroll < depth {
            self.uts.unroll();
            self.uts.load_trans(
                self.solver.as_mut(),
                self.uts.num_unroll,
                self.uts.optcst.is_none(),
            );
        }
    }

    /// Complete a lifted path in the same incremental solver for all targets.
    /// A model of the frontier alone can contain unreachable bad outputs.
    pub(super) fn replay(&mut self, head: &ProofObligation, bad: Lit) {
        debug_assert!(self.opt.is_empty());
        self.extend(head.depth);
        let mut path = LitVec::new();
        let mut node = Some(head);
        for k in 0..=head.depth {
            let po = node.unwrap();
            path.extend(self.uts.lits_next(po.state.iter().chain(&po.input[0]), k));
            node = po.next.as_ref();
        }
        path.push(self.uts.lit_next(bad, head.depth));
        assert!(self.solver.solve(&path), "unreachable IC3 counterexample");
        self.foundcex = true;
    }

    pub(super) fn hits(&self, bad: Lit) -> bool {
        debug_assert!(self.foundcex);
        self.solver
            .sat_value(self.uts.lit_next(bad, self.uts.num_unroll))
            == Some(true)
    }

    fn check(&mut self, mut assumps: LitVec, bad: Lit) -> Option<LitVec> {
        let olen = assumps.len();
        assumps.push(self.uts.lit_next(bad, self.uts.num_unroll));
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
    pub(super) fn check_cex_by_bmc(&mut self, depth: usize, bad: Lit) -> bool {
        debug!("localabs: checking cex by bmc with depth {depth}");
        if depth < self.localabs.uts.num_unroll {
            // A shorter abstract suffix must not be constrained by later frames.
            let mut fresh = LocalAbs::new(&self.ts, &self.cfg);
            for &v in self.localabs.refine.iter() {
                if fresh.refine.insert(v) {
                    fresh.solver.add_clause(&[fresh.opt[&v].lit()]);
                }
            }
            self.localabs = fresh;
        }
        self.localabs.extend(depth);
        let mut assump = LitVec::new();
        for (k, v) in self.localabs.opt.iter() {
            if !self.localabs.refine.contains(k) {
                assump.push(v.lit());
            }
        }
        assump.shuffle(&mut self.rng);
        if let Some(assump) = self.localabs.check(assump, bad) {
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
