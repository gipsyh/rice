use crate::{
    BlCex, BlProof, Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState,
    MpMcResult,
    config::{EngineConfig, EngineConfigBase, PreprocConfig},
    gipsat::{SolverStatistic, TransysSolver},
    ic3::{block::BlockResult, localabs::LocalAbs, predprop::PredProp},
    transys::{
        Transys, TransysCtx, TransysIf, certify::Restore, lift::TsLift, unroll::TransysUnroll,
    },
    ui::UiRenderer,
};
use activity::Activity;
use clap::{ArgAction, Args, Parser};
use derive_more::{Deref, DerefMut};
use frame::Frames;
use giputils::{TerminateCtrl, logger::IntervalLogger, ptr::Grc};
use log::{Level, debug, info, trace};
use logicrs::{Lit, LitOrdVec, LitVec, LitVvec, Var, VarMap, VarSymbols, satif::Satif};
use proofoblig::{ProofObligation, ProofObligationQueue};
use rand::{SeedableRng, rngs::StdRng};
use serde::{Deserialize, Serialize};
use std::{ops::Deref, sync::Arc, time::Instant};
use utils::Statistic;

mod activity;
mod auxv;
mod block;
mod frame;
mod localabs;
mod mab;
mod mic;
mod predprop;
mod proofoblig;
mod propagate;
mod solver;
mod ui;
mod utils;

#[cfg(test)]
mod tests;

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct IC3Config {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,

    /// dynamic generalization
    #[arg(long = "dynamic", default_value_t = false)]
    pub dynamic: bool,

    /// contextual-MAB (LinUCB) adaptive generalization (A-IC3)
    #[arg(long = "mab", default_value_t = false)]
    pub mab: bool,

    /// LinUCB exploration parameter alpha
    #[arg(long = "mab-alpha", default_value_t = 1.0)]
    pub mab_alpha: f64,

    /// LinUCB regularization parameter lambda
    #[arg(long = "mab-lambda", default_value_t = 0.1)]
    pub mab_lambda: f64,

    /// counterexample to generalization
    #[arg(long = "ctg", action = ArgAction::Set, default_value_t = true)]
    pub ctg: bool,

    /// max number of ctg
    #[arg(long = "ctg-max", default_value_t = 3)]
    pub ctg_max: usize,

    /// ctg limit
    #[arg(long = "ctg-limit", default_value_t = 1)]
    pub ctg_limit: usize,

    /// counterexample to propagation
    #[arg(long = "ctp", default_value_t = false)]
    pub ctp: bool,

    /// internal signals (FMCAD'21 https://doi.org/10.34727/2021/isbn.978-3-85448-046-4_14)
    #[arg(long = "inn", default_value_t = false)]
    pub inn: bool,

    /// abstract constrains
    #[arg(long = "abs-cst", default_value_t = false)]
    pub abs_cst: bool,

    /// abstract trans
    #[arg(long = "abs-trans", default_value_t = false)]
    pub abs_trans: bool,

    /// dropping proof-obligation (off by default with dynamic or mab)
    #[arg(
        long = "drop-po", action = ArgAction::Set, default_value_t = true,
        default_value_ifs([("dynamic", "true", "false"), ("mab", "true", "false")]),
    )]
    pub drop_po: bool,

    /// full assignment of last bad (internal parameter)
    #[arg(skip)]
    pub full_bad: bool,

    /// abstract array
    #[arg(long = "abs-array", default_value_t = false)]
    pub abs_array: bool,

    /// finding parent lemma in mic (CAV'23 https://doi.org/10.1007/978-3-031-37703-7_14)
    #[arg(long = "parent-lemma", action = ArgAction::Set, default_value_t = true)]
    pub parent_lemma: bool,

    /// predicate property
    #[arg(long = "pred-prop", default_value_t = false)]
    pub pred_prop: bool,

    /// Local proof (internal parameter)
    #[arg(skip)]
    pub local_proof: bool,
}

impl Default for IC3Config {
    fn default() -> Self {
        let cfg = EngineConfig::parse_from(["", "ic3"]);
        cfg.into_ic3().unwrap()
    }
}

impl IC3Config {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<IC3>(num_prop);
        assert!(
            !(self.dynamic && self.drop_po),
            "cannot enable both dynamic and drop-po"
        );
        assert!(
            !(self.mab && self.drop_po),
            "cannot enable both mab and drop-po"
        );
        if self.inn {
            let pre = "cannot enable both inn and";
            assert!(
                !(self.abs_cst || self.abs_trans),
                "{pre} (abs_cst or abs_trans)"
            );
            assert!(!self.pred_prop, "{pre} pred-prop");
        }
        assert!(!self.full_bad, "full-bad can't be used now");
        if self.local_proof {
            assert!(self.pred_prop, "local-proof should used with pred-prop");
            assert!(
                self.prop.len() == 1,
                "A property ID must be specified for local proof."
            );
        }
    }
}

/// Incremental IC3 over the selected bad literals. Each search starts at
/// frame zero and strengthens the same sequence of reachability bounds.
/// Attach a witness_channel_tracer before check() to collect all certificates.
#[derive(Deref, DerefMut)]
pub struct IC3 {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: IC3Config,
    ts: Grc<Transys>,
    #[allow(unused)]
    symbols: VarSymbols,
    tsctx: Grc<TransysCtx>,
    /// Index in the filtered transition system. Tracers use the original ID.
    prop: usize,
    /// Frontier for this property. Later frames may already exist.
    level: usize,
    solvers: Vec<TransysSolver>,
    inf_solver: TransysSolver,
    ts_top_lv: VarMap<usize>,
    lift: TsLift,
    frame: Frames,
    obligations: ProofObligationQueue,
    activity: Activity,
    statistic: Statistic,
    localabs: LocalAbs,
    ots: Transys,
    rst: Restore,
    auxiliary_var: Vec<Var>,
    predprop: Option<PredProp>,
    mab: mab::CtxMab,

    rng: StdRng,
    filog: IntervalLogger,
    /// Largest depth shown to have no counterexample.
    completed_depth: Option<usize>,
    renderer: Option<UiRenderer>,
}

impl IC3 {
    /// Terminated via `ctrl` or past `cfg.time_limit`.
    fn is_interrupted(&self) -> bool {
        self.ctrl.is_terminated()
            || self
                .cfg
                .time_limit
                .is_some_and(|limit| self.statistic.time.time().as_secs() >= limit)
    }

    /// Records that no counterexample exists up to `depth`. Returns the final
    /// result if `depth` is the bound.
    fn complete_depth(&mut self, depth: usize) -> Option<McResult> {
        self.completed_depth = Some(depth);
        let result = McResult::Unknown(Some(depth));
        let prop = self.rst.bwd_prop(self.prop);
        self.set_result(prop, result);
        if depth < self.cfg.end {
            return None;
        }
        info!("IC3 reached bound {depth}, stopping search");
        Some(result)
    }

    fn finish_property(&mut self, result: McResult) {
        let prop = self.rst.bwd_prop(self.prop);
        self.set_result(prop, result);
        // EngineBase emits only definitive results. Finish bounded searches
        // here as well, before starting the next property.
        if result.is_unknown() {
            self.tracer.trace_state(prop, McState::Finished(result));
        } else if self.tracer.need_cert() {
            let cert = match result {
                McResult::UNSAT => McBlCertificate::UNSAT(self.proof()),
                McResult::SAT(_) => McBlCertificate::SAT(self.cex()),
                McResult::Unknown(_) => unreachable!(),
            };
            self.tracer.trace_cert(&McCertificate::Bl(cert));
        }
    }

    #[inline]
    pub fn level(&self) -> usize {
        self.level
    }

    /// Reuse the solver for F[level] if a previous property reached it.
    /// Returns true if this extends the shared frame sequence.
    fn activate_frame(&mut self, level: usize) -> bool {
        self.level = level;
        if let Some(predprop) = self.predprop.as_mut() {
            predprop.extend(self.frame.lemmas_from(level));
        }
        if level < self.solvers.len() {
            return false;
        }
        debug!("extending IC3 to level {level}");
        let solver = self.inf_solver.clone();
        self.solvers.push(solver);
        self.frame.extend();
        if self.level() == 0 {
            for init in self.tsctx.init.clone() {
                self.add_lemma(0, !init, true, None);
            }
            let init: LitVec = self
                .tsctx
                .latch
                .iter()
                .filter(|l| self.tsctx.init_map[**l].is_none())
                .filter_map(|l| {
                    self.solvers[0]
                        .sat_value(l.lit())
                        .map(|v| l.lit().not_if(!v))
                })
                .collect();
            for i in init {
                self.ts.add_init(i.var(), Lit::constant(i.polarity()));
                self.tsctx.add_init(i.var(), Lit::constant(i.polarity()));
            }
        }
        true
    }
}

impl IC3 {
    pub fn new(cfg: IC3Config, mut ts: Transys, symbols: VarSymbols) -> Self {
        cfg.validate(ts.num_prop());
        let ots = ts.clone();
        let mut rst = Restore::new(&ts);
        ts.filter_props(&cfg.prop, cfg.local_proof, &mut rst);
        let rng = StdRng::seed_from_u64(cfg.rseed);
        let statistic = Statistic::default();
        let (mut ts, mut rst) = ts.preproc(&cfg.preproc, rst);
        ts.remove_gate_init(&mut rst);
        let ts_top_lv = ts.rel.level();
        if cfg.inn {
            let mut u = TransysUnroll::new(&ts);
            u.unroll();
            ts = u.internal_signals();
        }
        let ts = Grc::new(ts);
        let predprop = if cfg.pred_prop {
            let mut uts = TransysUnroll::new(ts.deref());
            uts.unroll();
            Some(PredProp::new(uts))
        } else {
            None
        };
        let tsctx = Grc::new(ts.ctx());
        let activity = Activity::new(&tsctx);
        let frame = Frames::new(&tsctx);
        let inf_solver = TransysSolver::new(&tsctx);
        let lift = TsLift::new(TransysUnroll::new(&ts));
        let localabs = LocalAbs::new(&ts, &cfg);
        let mab = mab::CtxMab::new(cfg.mab_alpha, cfg.mab_lambda);
        let base = EngineBase::new(ots.num_prop(), cfg.base.clone());
        Self {
            base,
            cfg,
            ts,
            symbols,
            tsctx,
            prop: 0,
            level: 0,
            activity,
            solvers: Vec::new(),
            inf_solver,
            lift,
            ts_top_lv,
            statistic,
            obligations: ProofObligationQueue::new(),
            frame,
            localabs,
            auxiliary_var: Vec::new(),
            ots,
            rst,
            predprop,
            mab,
            rng,
            filog: Default::default(),
            completed_depth: None,
            renderer: None,
        }
    }

    pub fn invariant(&mut self) -> Vec<LitVec> {
        self.inner_invariant()
            .iter()
            .map(|l| l.filter_map(|l| self.rst.try_restore(l)))
            .collect()
    }

    /// Replaces the termination control, so that an engine wrapping several IC3
    /// instances can stop any of them through one handle.
    pub fn set_ctrl(&mut self, ctrl: Arc<dyn TerminateCtrl>) {
        self.ctrl = ctrl;
    }
}

impl IC3 {
    fn switch_property(&mut self, prop: usize) {
        // The transition relation, delta frames, SAT clauses and activities
        // survive. Paths to the previous bad do not.
        self.prop = prop;
        self.level = 0;
        self.completed_depth = None;
        self.obligations.clear();
        self.frame.clear_po();
        self.localabs.clear_cex();
    }

    fn check_property(&mut self) -> McResult {
        if self.predprop.is_some() {
            self.trace_depth(0);
            if !self.prep_prop_base() {
                return McResult::SAT(0);
            }
            if let Some(result) = self.complete_depth(0) {
                return result;
            }
        }
        self.activate_frame(0);
        self.render_progress();
        loop {
            let depth = self.level() + usize::from(self.predprop.is_some());
            self.trace_depth(depth);
            let start = Instant::now();
            debug!("blocking phase begin");
            loop {
                let terminal = match self.block(None) {
                    BlockResult::Failure(depth) => Some(McResult::SAT(depth)),
                    BlockResult::Proved => Some(McResult::UNSAT),
                    BlockResult::OverallTimeLimitExceeded => {
                        Some(McResult::Unknown(self.completed_depth))
                    }
                    _ => None,
                };
                if let Some(result) = terminal {
                    self.statistic.block.overall_time += start.elapsed();
                    return result;
                }
                if let Some((bad, inputs)) = self.get_bad() {
                    debug!("bad state found in frame {}", self.level());
                    trace!("bad = {bad}");
                    let bad = LitOrdVec::new(bad);
                    let depth = inputs.len() - 1;
                    self.add_obligation(ProofObligation::new(
                        self.level(),
                        bad,
                        inputs,
                        depth,
                        None,
                    ))
                } else {
                    break;
                }
            }
            debug!("blocking phase end");
            self.statistic.block.overall_time += start.elapsed();
            self.filog.log(Level::Info, self.frame.statistic(true));
            if let Some(result) = self.complete_depth(depth) {
                return result;
            }
            let level = self.level();
            // A fixed point from a previous search is inductive, but may
            // intersect the new bad. Test it before replaying the prefix.
            if level == 0
                && self.frame.len() > 1
                && let Some(i) = self.frame.fixed_point()
                && !self.solvers[i].solve(&[self.tsctx.bad[self.prop]])
            {
                debug!("reused IC3 fixed point at frame {i}");
                return McResult::UNSAT;
            }
            // Blocking has now established safety through this equality.
            if level > 0 && level + 1 < self.frame.len() && self.frame[level].is_empty() {
                return McResult::UNSAT;
            }
            let fresh = self.activate_frame(level + 1);
            self.render_progress();
            // New lemmas can enable pushes even within the cached prefix.
            if self.frame.early <= level {
                let start = Instant::now();
                let propagate = self.propagate(None);
                self.statistic.propagate.overall_time += start.elapsed();
                if propagate {
                    return McResult::UNSAT;
                }
            }
            if !fresh {
                continue;
            }
            self.propagate_to_inf();
            let before = self.frame.inf.len();
            self.propagate_to_inf4();
            info!("inf4 len={}", self.frame.inf.len() - before);
            self.render_progress();
        }
    }
}

impl Engine for IC3 {
    fn support_multi_prop() -> bool {
        true
    }

    fn check(&mut self) -> MpMcResult {
        let mut result = McResult::Unknown(None);
        let count = self.tsctx.num_prop();
        for prop in 0..count {
            if self.is_interrupted() {
                result = McResult::Unknown(None);
                for pending in prop..count {
                    let id = self.rst.bwd_prop(pending);
                    self.tracer.trace_state(id, McState::Finished(result));
                }
                break;
            }
            if prop > 0 {
                self.switch_property(prop);
            }
            result = self.check_property();
            self.finish_property(result);
        }
        self.finish_progress(result);
        self.result.clone()
    }

    fn set_ui(&mut self, renderer: UiRenderer) {
        self.renderer = Some(renderer);
    }

    fn statistic(&mut self) {
        self.statistic.num_auxiliary_var = self.auxiliary_var.len();
        if self.cfg.mab {
            info!("{}", self.mab.statistic());
        }
        info!("obligations: {}", self.obligations.statistic());
        info!("{}", self.frame.statistic(false));
        let statistic = self
            .solvers
            .iter()
            .fold(SolverStatistic::default(), |mut acc, s| {
                acc += *s.statistic();
                acc
            });
        info!("{statistic:#?}");
        info!("{:#?}", self.statistic);
    }
}

impl IC3 {
    /// Proof for the active (or last checked) property, if proved.
    pub fn proof(&mut self) -> BlProof {
        let mut proof = self.ots.clone();
        // Migration adds proof-local variables to the reverse map.
        let mut rst = self.rst.clone();
        if let Some(iv) = rst.init_var() {
            let piv = proof.add_init_var();
            rst.add_restore(iv, piv);
        }
        let mut invariants = self.inner_invariant();
        for c in self.ts.constraint.clone() {
            proof.rel.migrate(&self.ts.rel, c.var(), &mut rst.bvmap);
            invariants.push(LitVec::from(!c));
        }
        let mut invariants: LitVvec = invariants
            .iter()
            .map(|l| LitVec::from_iter(l.iter().map(|l| rst.restore(*l))))
            .collect();
        invariants.extend(rst.eq_invariant());
        let certifaiger_dnf: Vec<_> = invariants
            .into_iter()
            .map(|c| proof.rel.new_and(c))
            .collect();
        let invariants = proof.rel.new_or(certifaiger_dnf);
        let prop = self.rst.bwd_prop(self.prop);
        proof.bad = LitVec::from(proof.rel.new_or([invariants, proof.bad[prop]]));
        BlProof { proof, prop }
    }

    /// Witness for the active (or last checked) property, if violated.
    pub fn cex(&mut self) -> BlCex {
        let mut res = if let Some(res) = self.localabs.cex() {
            res
        } else {
            let mut res = BlCex::default();
            let b = self.obligations.peak().unwrap();
            assert!(b.frame == 0);
            let mut b = Some(b);
            while let Some(bad) = b {
                res.state.push(bad.state.as_litvec().clone());
                res.input.push(bad.input[0].clone());
                for i in &bad.input[1..] {
                    res.input.push(i.clone());
                    res.state.push(LitVec::new());
                }
                b = bad.next.clone();
            }
            res
        };
        let iv = self.rst.init_var();
        res = res.filter_map(|l| {
            (iv != Some(l.var()))
                .then(|| self.rst.try_restore(l))
                .flatten()
        });
        for s in res.state.iter_mut() {
            *s = self.rst.restore_eq_state(s);
        }
        res.prop = self.rst.bwd_prop(self.prop);
        res.exact_state(&self.ots, true);
        res
    }
}
