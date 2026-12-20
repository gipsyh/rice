use super::*;
use crate::{
    McState,
    bmc::{BMC, BMCConfig},
    tracer::{StateTracerIf, TracerIf, state_channel_tracer},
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
fn multi_ic3_reuses_one_reachable_model_across_batches() {
    let mut ts = Transys::new();
    let toggle = ts.new_var();
    ts.add_latch(toggle, Some(Lit::FALSE), !toggle.lit());
    for _ in 0..1024 {
        let x = ts.new_var();
        ts.add_latch(x, Some(Lit::FALSE), x.lit());
        ts.bad.push(ts.rel.new_and([toggle.lit(), !x.lit()]));
    }
    let mut cfg = IC3Config::default();
    cfg.preproc.preproc = false;
    let mut ic3 = IC3::new(cfg, ts, VarSymbols::default());
    let results = ic3.check();
    assert_eq!(results.as_slice(), &[McResult::SAT(1); 1024]);
    assert_eq!(ic3.solvers.len(), 2);
    assert_eq!(ic3.solvers[1].statistic().num_solve, 1);
}

#[test]
fn multi_ic3_extracts_proofs_before_the_last_property_finishes() {
    let mut ts = counter(3);
    let stuck = ts.new_var();
    ts.add_latch(stuck, Some(Lit::FALSE), stuck.lit());
    let lo = ts.latch[0].lit();
    ts.bad.extend([stuck.lit(), lo, !lo, stuck.lit()]);
    let mut cfg = IC3Config::default();
    cfg.preproc.preproc = false;
    cfg.prop = vec![4, 0, 2, 1];
    let mut ic3 = IC3::new(cfg, ts, VarSymbols::default());
    ic3.add_tracer(Box::new(TerminateAtDepth(ic3.get_ctrl(), 2)));
    let (tx, rx) = state_channel_tracer();
    ic3.add_tracer(Box::new(tx));
    let res = ic3.check();
    assert_eq!(
        res.as_slice(),
        &[
            McResult::Unknown(Some(1)),
            McResult::UNSAT,
            McResult::SAT(1),
            McResult::Unknown(None),
            McResult::UNSAT,
        ]
    );
    let mut done = [false; 5];
    for (p, state) in rx.try_iter() {
        assert_ne!(p, 3);
        assert!(!done[p], "event after P{p} finished: {state:?}");
        if let McState::Finished(result) = state {
            assert_eq!(result, res[p]);
            done[p] = true;
        }
    }
    assert_eq!(done, [true, true, true, false, true]);
}

#[test]
fn multi_ic3_keeps_spurious_outputs_out_of_witnesses() {
    use crate::tracer::witness_channel_tracer;
    let mut ts = counter(3);
    let x = ts.new_var();
    let y = ts.new_var();
    ts.add_input(x);
    ts.add_input(y);
    ts.constraint.push(!y.lit());
    let lo = ts.latch[0].lit();
    let and = ts.rel.new_and([lo, x.lit()]);
    let other = ts.rel.new_and([lo, !x.lit()]);
    ts.bad.extend([and, other, and, x.lit(), y.lit()]);
    for preproc in [false, true] {
        let mut cfg = IC3Config::default();
        cfg.preproc.preproc = preproc;
        cfg.prop = vec![5, 4, 3, 2, 1, 0];
        let mut engine = IC3::new(cfg, ts.clone(), VarSymbols::default());
        let (tx, rx) = witness_channel_tracer();
        engine.add_tracer(Box::new(tx));
        let res = engine.check();
        assert_eq!(
            res.as_slice(),
            &[
                McResult::SAT(3),
                McResult::SAT(1),
                McResult::SAT(1),
                McResult::SAT(1),
                McResult::SAT(0),
                McResult::UNSAT
            ]
        );
        let mut seen = [false; 6];
        for cert in rx.try_iter() {
            let p = match cert.into_bl().unwrap() {
                McBlCertificate::SAT(mut cex) => {
                    assert_eq!(res[cex.prop], McResult::SAT(cex.len() - 1));
                    cex.exact_state(&ts, true);
                    cex.prop
                }
                McBlCertificate::UNSAT(proof) => {
                    assert_eq!(proof.prop, 5);
                    assert_eq!(run(ic3(10, false, proof.proof)).0, McResult::UNSAT);
                    proof.prop
                }
            };
            assert!(!seen[p]);
            seen[p] = true;
        }
        assert!(seen.into_iter().all(|s| s));
    }
}
