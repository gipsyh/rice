use super::*;
use crate::{
    McState,
    bmc::{BMC, BMCConfig},
    tracer::{StateTracerIf, TracerIf, state_channel_tracer, witness_channel_tracer},
};

/// Two-bit counter from zero; bad when equal to `bad`.
fn counter(bad: usize) -> Transys {
    let mut ts = Transys::new();
    let lo = ts.new_var();
    let hi = ts.new_var();
    let next_hi = ts.rel.new_xor(lo.lit(), hi.lit());
    ts.add_latch(lo, Some(Lit::FALSE), !lo.lit());
    ts.add_latch(hi, Some(Lit::FALSE), next_hi);
    let is_bad = ts.rel.new_and([
        lo.lit().not_if((bad & 1) == 0),
        hi.lit().not_if((bad & 2) == 0),
    ]);
    ts.bad.push(is_bad);
    ts
}

/// Latch stuck at zero, bad when set; the property is inductive.
fn stuck_latch() -> Transys {
    let mut ts = Transys::new();
    let latch = ts.new_var();
    ts.add_latch(latch, Some(Lit::FALSE), latch.lit());
    ts.bad.push(latch.lit());
    ts
}

fn ic3(end: usize, pred_prop: bool, ts: Transys) -> IC3 {
    let mut cfg = IC3Config::default();
    cfg.end = end;
    cfg.pred_prop = pred_prop;
    IC3::new(cfg, ts, VarSymbols::default())
}

/// Runs the engine and returns its result and the traced state events.
fn run(mut engine: impl Engine) -> (McResult, Vec<McResult>) {
    let (tx, rx) = state_channel_tracer();
    engine.add_tracer(Box::new(tx));
    let result = engine.check()[0];
    let events = rx
        .try_iter()
        .filter_map(|(_, state)| match state {
            McState::Waiting => None,
            McState::Running(d) => Some(McResult::Unknown(d)),
            McState::Finished(res) => Some(res),
        })
        .collect();
    (result, events)
}

#[test]
fn results_and_traces_match_bmc() {
    for (bad, end) in [(0, 0), (3, 0), (3, 2), (3, 3), (3, usize::MAX)] {
        let mut cfg = BMCConfig::default();
        cfg.end = end;
        let expected = run(BMC::new(cfg, counter(bad)));
        for pred_prop in [false, true] {
            assert_eq!(
                run(ic3(end, pred_prop, counter(bad))),
                expected,
                "bad={bad}, end={end}, pred_prop={pred_prop}"
            );
        }
    }
}

struct TerminateAtDepth(Arc<dyn TerminateCtrl>, usize);

impl TracerIf for TerminateAtDepth {}

#[intertrait::cast_to]
impl StateTracerIf for TerminateAtDepth {
    fn trace_state(&mut self, _: usize, state: McState) {
        if state == McState::Running(Some(self.1)) {
            self.0.terminate();
        }
    }
}

#[test]
fn termination_reports_the_last_completed_depth() {
    for pred_prop in [false, true] {
        let mut engine = ic3(usize::MAX, pred_prop, counter(3));
        engine.add_tracer(Box::new(TerminateAtDepth(engine.get_ctrl(), 2)));
        let (result, events) = run(engine);
        assert_eq!(result, McResult::Unknown(Some(1)), "pred_prop={pred_prop}");
        assert_eq!(
            events,
            vec![
                McResult::Unknown(Some(0)),
                McResult::Unknown(Some(1)),
                McResult::Unknown(Some(2)),
                McResult::Unknown(Some(1)),
            ]
        );
    }
}

#[test]
fn bound_does_not_prevent_a_proof() {
    for end in [10, usize::MAX] {
        let (result, events) = run(ic3(end, false, stuck_latch()));
        assert_eq!(result, McResult::UNSAT);
        assert_eq!(events.iter().filter(|&&r| r == McResult::UNSAT).count(), 1);
    }
}

#[test]
fn reuses_a_fixed_point_only_if_it_excludes_the_new_bad() {
    let mut ts = stuck_latch();
    let bad = ts.bad[0];
    ts.bad.extend([bad, !bad]);
    let mut cfg = IC3Config::default();
    cfg.preproc.preproc = false;
    let mut ic3 = IC3::new(cfg, ts, VarSymbols::default());
    let (tx, rx) = state_channel_tracer();
    ic3.add_tracer(Box::new(tx));
    use McResult::*;
    assert_eq!(ic3.check().as_slice(), &[UNSAT, UNSAT, SAT(0)]);
    // All properties queried the same base solver. P1 used the invariant
    // learned for P0, so it needed no further blocking rounds.
    assert!(ic3.solvers[0].statistic().num_solve >= 3);
    assert!(ic3.frame.len() > 1);
    let second: Vec<_> = rx.try_iter().filter(|(p, _)| *p == 1).collect();
    assert_eq!(
        second,
        [
            (1, McState::Running(Some(0))),
            (1, McState::Finished(UNSAT))
        ]
    );
}

#[test]
fn selected_properties_have_independent_bounds_and_witnesses() {
    use McResult::*;
    let mut ts = counter(3);
    let lo = ts.latch[0].lit();
    let hi = ts.latch[1].lit();
    ts.bad.extend([lo, !lo, hi, !hi]);
    for pred_prop in [false, true] {
        let mut cfg = IC3Config {
            pred_prop,
            ..Default::default()
        };
        cfg.prop = vec![1, 0, 3, 2];
        cfg.end = 2;
        let mut ic3 = IC3::new(cfg, ts.clone(), VarSymbols::default());
        let (tx, rx) = state_channel_tracer();
        let (ctx, crx) = witness_channel_tracer();
        ic3.add_tracer(Box::new(tx));
        ic3.add_tracer(Box::new(ctx));
        assert_eq!(
            ic3.check().as_slice(),
            &[Unknown(Some(2)), SAT(1), SAT(0), SAT(2), Unknown(None)]
        );
        let finished: Vec<_> = rx
            .try_iter()
            .filter_map(|(id, state)| state.into_finished().ok().map(|r| (id, r)))
            .collect();
        assert_eq!(
            finished,
            [(1, SAT(1)), (0, Unknown(Some(2))), (3, SAT(2)), (2, SAT(0))]
        );
        let witnesses: Vec<_> = crx
            .try_iter()
            .map(|cert| {
                let cex = cert.into_bl().unwrap().into_sat().unwrap();
                (cex.prop, cex.len() - 1)
            })
            .collect();
        assert_eq!(witnesses, [(1, 1), (3, 2), (2, 0)]);
    }
}

#[test]
fn interruption_stops_the_batch_and_reports_pending_properties_once() {
    use McResult::*;
    let mut ts = counter(3);
    ts.bad.extend([Lit::TRUE, Lit::FALSE]);
    let mut ic3 = ic3(usize::MAX, false, ts);
    ic3.add_tracer(Box::new(TerminateAtDepth(ic3.get_ctrl(), 2)));
    let (tx, rx) = state_channel_tracer();
    ic3.add_tracer(Box::new(tx));
    assert_eq!(
        ic3.check().as_slice(),
        &[Unknown(Some(1)), Unknown(None), Unknown(None)]
    );
    let pending: Vec<_> = rx.try_iter().filter(|(prop, _)| *prop != 0).collect();
    assert_eq!(
        pending,
        [
            (1, McState::Finished(Unknown(None))),
            (2, McState::Finished(Unknown(None)))
        ]
    );
}

#[test]
fn local_bmc_can_check_a_shorter_obligation_after_refinement() {
    let cfg = IC3Config {
        abs_trans: true,
        ..Default::default()
    };
    let mut ic3 = IC3::new(cfg, counter(1), VarSymbols::default());
    assert!(!ic3.check_cex_by_bmc(2));
    assert!(ic3.check_cex_by_bmc(1));
    assert_eq!(ic3.cex().len(), 2);
}

#[test]
fn proofs_do_not_share_temporary_initialization_variables() {
    let mut ts = Transys::new();
    let input = ts.new_var();
    ts.input.push(input);
    let a = ts.new_var();
    let b = ts.new_var();
    ts.add_latch(a, Some(input.lit()), a.lit());
    ts.add_latch(b, Some(input.lit()), b.lit());
    let differs = ts.rel.new_xor(a.lit(), b.lit());
    ts.bad.extend([differs, a.lit(), differs]);
    let mut cfg = IC3Config::default();
    cfg.preproc.preproc = false;
    let mut ic3 = IC3::new(cfg, ts, VarSymbols::default());
    let (tx, rx) = witness_channel_tracer();
    ic3.add_tracer(Box::new(tx));
    use McResult::*;
    assert_eq!(ic3.check().as_slice(), &[UNSAT, SAT(0), UNSAT]);
    let proofs: Vec<_> = rx
        .try_iter()
        .filter_map(|c| c.into_bl().unwrap().into_unsat().ok())
        .map(|p| p.prop)
        .collect();
    assert_eq!(proofs, [0, 2]);
}
