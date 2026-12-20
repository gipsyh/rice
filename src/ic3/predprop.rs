use crate::{
    gipsat::TransysSolver,
    ic3::{IC3, proofoblig::ProofObligation},
    transys::{Transys, lift::TsLift, unroll::TransysUnroll},
};
use giputils::ptr::Grc;
use log::info;
use logicrs::{Lit, LitOrdVec, LitVec, satif::Satif};
use rand::seq::SliceRandom;
use std::time::Instant;

pub struct PredProp {
    bts: Transys,
    slv: TransysSolver,
    lift: TsLift,
}

impl PredProp {
    pub fn new(uts: TransysUnroll<Transys>) -> Self {
        let mut bts = uts.compile();
        bts.constraint.extend(uts.output.iter().map(|&b| !b));
        let slv = TransysSolver::new(&Grc::new(bts.ctx()));
        let lift = TsLift::new(uts);
        Self { bts, slv, lift }
    }

    pub fn add_lemma(&mut self, lemma: &LitVec) {
        self.slv.add_clause(&!lemma);
    }

    pub fn extend<'a>(&'a mut self, lemmas: impl IntoIterator<Item = &'a LitVec>) {
        self.slv = TransysSolver::new(&Grc::new(self.bts.ctx()));
        for l in lemmas.into_iter() {
            self.slv.add_clause(&!l);
        }
    }
}

impl IC3 {
    pub fn prep_prop_base(&mut self) -> bool {
        if self.predprop.is_none() {
            return true;
        }
        let mut base;
        let slv = if let Some(slv) = self.solvers.first_mut() {
            slv
        } else {
            base = TransysSolver::new(&self.tsctx);
            for init in &self.tsctx.init {
                base.add_clause(init);
            }
            &mut base
        };
        if slv.solve(&[self.tsctx.bad[self.prop]]) {
            let (input, bad) = slv.trivial_pred();
            self.add_obligation(ProofObligation::new(
                0,
                LitOrdVec::new(bad),
                vec![input],
                0,
                None,
            ));
            info!("counter-example found in base checking");
            return false;
        }
        // Shared frames must learn against the original transition relation.
        // Local BMC also needs the original constraints at the bad endpoint.
        if self.tsctx.bad.len() > 1 || self.cfg.abs_cst || self.cfg.abs_trans {
            return true;
        }
        let ts = &mut *self.ts;
        for &b in ts.bad.iter().chain(&ts.output) {
            self.tsctx.constraint.push(!b);
            ts.constraint.push(!b);
        }
        self.lift = TsLift::new(TransysUnroll::new(&self.ts));
        self.inf_solver = TransysSolver::new(&self.tsctx);
        true
    }

    pub fn pred_prop_get_bad(&mut self) -> Option<(LitVec, Vec<LitVec>)> {
        let start = Instant::now();
        let predprop = self.predprop.as_mut().unwrap();
        let target = [!self.tsctx.bad[self.prop], predprop.bts.bad[self.prop]];
        let res = predprop.slv.solve(&target);
        self.statistic.block.get_bad_time += start.elapsed();
        let order = |i: usize, cube: &mut [Lit]| -> bool {
            match i {
                0 => {
                    self.activity.sort_by_activity(cube, false);
                }
                1 => {
                    cube.reverse();
                }
                _ => {
                    cube.shuffle(&mut self.rng);
                }
            };
            true
        };
        res.then(|| {
            predprop.lift.complex_lift(
                &mut predprop.slv,
                predprop.bts.latch.iter(),
                target.iter().chain(predprop.bts.constraint.iter()),
                order,
            )
        })
    }
}
