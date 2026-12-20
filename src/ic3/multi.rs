//! All selected outputs share the transition system, frames, and SAT databases.
//! Only the path from a candidate bad state to the initial frame is target-local.
use super::{IC3, block::BlockResult, proofoblig::ProofObligation};
use crate::{
    BlCex, McBlCertificate, McCertificate, McResult, McState, MpMcResult, gipsat::TransysSolver,
};
use log::{Level, info};
use logicrs::{Lit, LitOrdVec, satif::Satif};
use std::time::Instant;

// Bound the union of the cones brought into GIPSAT by one temporary clause.
const BATCH: usize = 64;

struct Target {
    bad: Lit,
    prop: usize,
    // Still eligible for a concrete witness or an explicit invariant check.
    parked: bool,
}

impl Target {
    fn pending(&self, ic3: &IC3) -> bool {
        ic3.result[self.prop].is_unknown()
    }
}

/// A temporary disjunction never constrains another query or a predecessor.
fn query(solver: &mut TransysSolver, batch: &[&Target], budget: usize) -> Option<bool> {
    if let [target] = batch {
        solver
            .dcs
            .solve_with_restart_limit(&[target.bad], vec![], budget)
    } else {
        let clause = batch.iter().map(|t| t.bad).collect();
        solver
            .dcs
            .solve_with_restart_limit(&[], vec![clause], budget)
    }
}

impl IC3 {
    pub(super) fn check_multi(&mut self) -> MpMcResult {
        let mut targets: Vec<_> = self
            .tsctx
            .bad
            .iter()
            .enumerate()
            .map(|(i, &bad)| Target {
                bad,
                prop: self.rst.bwd_prop(i),
                parked: false,
            })
            .collect();
        info!("IC3 checking {} properties", targets.len());
        self.extend();
        while targets.iter().any(|t| !t.parked) {
            let depth = self.level();
            for t in targets.iter().filter(|t| !t.parked) {
                self.tracer
                    .trace_state(t.prop, McState::Running(Some(depth)));
            }
            let start = Instant::now();
            let result = self.block_multi(&targets);
            self.statistic.block.overall_time += start.elapsed();
            targets.retain(|t| t.pending(self));
            match result {
                BlockResult::Proved => {
                    self.prove_remaining(&targets);
                    break;
                }
                BlockResult::OverallTimeLimitExceeded => break,
                BlockResult::BlockLimitExceeded => {
                    // Only targets excluded at *every* completed depth may
                    // use a later fixed point. Park the others at their last
                    // valid bound, leaving finish_checking to report UNKNOWN.
                    for t in &mut targets {
                        t.parked = self.result[t.prop] != McResult::Unknown(Some(depth));
                    }
                    let parked = targets.iter().filter(|t| t.parked).count();
                    info!("IC3 round limit at depth {depth}, {parked} targets parked");
                }
                BlockResult::Success => (),
                BlockResult::Failure(_) => unreachable!(),
            }
            if targets.iter().all(|t| t.parked) || depth >= self.cfg.end || self.is_interrupted() {
                break;
            }
            self.filog.log(Level::Info, self.frame.statistic(true));
            self.extend();
            let start = Instant::now();
            let converged = self.propagate(None);
            self.statistic.propagate.overall_time += start.elapsed();
            if converged {
                self.prove_remaining(&targets);
                break;
            }
            self.extract_proofs(&targets);
            targets.retain(|t| t.pending(self));
            self.render_progress();
        }
        self.finish_checking()
    }

    fn block_multi(&mut self, targets: &[Target]) -> BlockResult {
        let depth = self.level();
        let mut work: Vec<_> = targets.iter().filter(|t| !t.parked).collect();
        let mut round = 0u32;
        while !work.is_empty() {
            if self.cfg.prop_rounds == Some(round) {
                return BlockResult::BlockLimitExceeded;
            }
            // Split difficult disjunctions and increase the restart and
            // blocking budgets on each pass. GIPSAT counts restarts in u32.
            let width = BATCH.checked_shr(round).unwrap_or(0).max(1);
            let budget = 1u32.checked_shl(round).unwrap_or(u32::MAX) as usize;
            round += 1;
            let mut retry = Vec::new();
            for chunk in work.chunks(width) {
                let mut batch: Vec<_> = chunk.iter().copied().filter(|t| t.pending(self)).collect();
                while !batch.is_empty() {
                    if self.is_interrupted() {
                        return BlockResult::OverallTimeLimitExceeded;
                    }
                    let start = Instant::now();
                    let sat = query(&mut self.solvers[depth], &batch, budget);
                    self.statistic.block.get_bad_time += start.elapsed();
                    match sat {
                        None => {
                            retry.extend(batch);
                            break;
                        }
                        Some(false) => {
                            // F_k excludes these outputs. Only an inductive frame
                            // can turn this bounded result into a proof.
                            for t in batch {
                                if depth > 0 && self.frame.last().is_empty() {
                                    self.prove_target(t, false);
                                } else {
                                    self.set_result(t.prop, McResult::Unknown(Some(depth)));
                                }
                            }
                            break;
                        }
                        Some(true) => (),
                    }

                    if depth == 0 {
                        self.report_hits(targets, depth);
                    } else {
                        let pos = batch
                            .iter()
                            .position(|t| self.solvers[depth].sat_value(t.bad) == Some(true))
                            .expect("SAT must select a bad output");
                        let target = batch.swap_remove(pos);
                        match self.visit_target(target, targets, budget) {
                            BlockResult::Failure(_) => (),
                            BlockResult::Success | BlockResult::BlockLimitExceeded => {
                                // A blocked cube does not exclude the entire bad.
                                retry.push(target);
                            }
                            terminal => return terminal,
                        }
                    }
                    batch.retain(|t| t.pending(self));
                }
            }
            // Extract easy inductive properties even if another target has
            // many spurious states and holds up completion of this frame.
            if depth > 0 && (round == 1 || self.cfg.prop_rounds == Some(round)) && !retry.is_empty()
            {
                self.extract_proofs(targets);
            }
            retry.retain(|t| t.pending(self));
            work = retry;
        }
        BlockResult::Success
    }

    fn visit_target(&mut self, target: &Target, targets: &[Target], budget: usize) -> BlockResult {
        // Lift one specific violation. The other outputs in this frontier
        // model may disappear along the real path.
        let depth = self.level();
        let (cube, inputs) = self.get_pred_with_target(depth + 1, true, target.bad.into());
        self.add_obligation(ProofObligation::new(
            depth,
            LitOrdVec::new(cube),
            inputs,
            0,
            None,
        ));
        let result = self.block_target(Some(budget as f64), target.bad);
        if let BlockResult::Failure(k) = result {
            if targets.len() == 1 && !self.tracer.need_cert() {
                // No other bad to evaluate and no witness to materialize.
                self.set_result(target.prop, McResult::SAT(k));
            } else {
                if !self.cfg.abs_cst && !self.cfg.abs_trans {
                    debug_assert_eq!(k, depth);
                    let head = self.obligations.peak().unwrap();
                    self.localabs.replay(&head, target.bad);
                }
                self.report_hits(targets, k);
            }
        }
        self.obligations.clear();
        result
    }

    fn report_hits(&mut self, targets: &[Target], depth: usize) {
        let initial = self.level() == 0;
        let hits: Vec<_> = targets
            .iter()
            .filter(|t| {
                t.pending(self)
                    && if initial {
                        self.solvers[0].sat_value(t.bad) == Some(true)
                    } else {
                        self.localabs.hits(t.bad)
                    }
            })
            .map(|t| t.prop)
            .collect();
        assert!(!hits.is_empty());
        let mut witness = self.tracer.need_cert().then(|| {
            let raw = if initial {
                let (inputs, state) = self.solvers[0].trivial_pred();
                BlCex {
                    state: vec![state],
                    input: vec![inputs],
                    prop: 0,
                }
            } else {
                self.localabs.cex().unwrap()
            };
            self.restore_cex(raw, hits[0])
        });
        for p in hits {
            self.set_result(p, McResult::SAT(depth));
            if let Some(cex) = &mut witness {
                cex.prop = p;
                self.tracer
                    .trace_cert(&McCertificate::Bl(McBlCertificate::SAT(cex.clone())));
            }
        }
    }

    /// Houdini promotes jointly inductive lemmas. A model of F_inf only
    /// rules out a proof from these lemmas, never establishes reachability.
    fn extract_proofs(&mut self, targets: &[Target]) {
        let before = self.frame.inf.len();
        self.propagate_to_inf4();
        if self.frame.inf.len() == before {
            return;
        }
        for chunk in targets.chunks(BATCH) {
            let mut batch: Vec<_> = chunk.iter().filter(|t| t.pending(self)).collect();
            while !batch.is_empty() && !self.is_interrupted() {
                match query(&mut self.inf_solver, &batch, 1) {
                    Some(false) => {
                        for t in batch {
                            self.prove_target(t, false);
                        }
                        break;
                    }
                    Some(true) => batch.retain(|t| self.inf_solver.sat_value(t.bad) != Some(true)),
                    None => break,
                }
            }
        }
    }

    fn prove_remaining(&mut self, targets: &[Target]) {
        for t in targets.iter().filter(|t| !t.parked) {
            self.prove_target(t, true);
        }
        // A parked target missed at least one depth. It needs an explicit
        // implication check against the fixed point before we can prove it.
        let Some(fixed) = (1..self.level()).find(|&i| self.frame[i].is_empty()) else {
            return;
        };
        for t in targets.iter().filter(|t| t.parked) {
            if self.is_interrupted() {
                break;
            }
            if query(&mut self.solvers[fixed], &[t], 1) == Some(false) {
                self.prove_target(t, true);
            }
        }
    }

    fn prove_target(&mut self, target: &Target, converged: bool) {
        self.set_result(target.prop, McResult::UNSAT);
        if self.tracer.need_proof() {
            let invariants = if converged {
                self.inner_invariant()
            } else {
                self.frame
                    .inf
                    .iter()
                    .map(|c| c.as_litvec().clone())
                    .collect()
            };
            let proof = self.proof_for(target.prop, invariants);
            self.tracer
                .trace_cert(&McCertificate::Bl(McBlCertificate::UNSAT(proof)));
        }
    }
}
