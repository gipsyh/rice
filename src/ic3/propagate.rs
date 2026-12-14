use crate::{
    gipsat::{DagCnfSolver, TransysSolver},
    ic3::{IC3, frame::FrameLemma, mic::MicType},
    transys::TransysIf,
};
use logicrs::{LitOrdVec, LitVec, LitVvec, satif::Satif};
use rand::seq::SliceRandom;
use std::time::Instant;

impl IC3 {
    pub fn propagate(&mut self, from: Option<usize>) -> bool {
        let level = self.level();
        let from = from.unwrap_or(self.frame.early).max(1);
        for frame_idx in from..level {
            let mut frame = self.frame[frame_idx].clone();
            frame.sort_by_key(|x| x.len());
            for mut lemma in frame {
                if self.frame[frame_idx].iter().all(|l| l.ne(&lemma)) {
                    continue;
                }
                for ctp in 0..3 {
                    if self
                        .blocked(frame_idx + 1, &lemma)
                        .with_act_order(false)
                        .check()
                    {
                        let core = self.solvers[frame_idx]
                            .inductive_core()
                            .unwrap_or(lemma.as_litvec().clone());
                        if let Some(po) = &mut lemma.po
                            && po.frame < frame_idx + 2
                            && self.obligations.remove(po)
                        {
                            po.push_to(frame_idx + 2);
                            self.obligations.add(po.clone());
                        }
                        self.add_lemma(frame_idx + 1, core, true, lemma.po);
                        self.statistic.ctp.statistic(ctp > 0);
                        break;
                    }
                    if !self.cfg.ctp {
                        break;
                    }
                    let (ctp, _) = self.get_pred(frame_idx + 1, false);
                    if !self.tsctx.cube_subsume_init(&ctp)
                        && self.solvers[frame_idx - 1].inductive(&ctp, true)
                    {
                        let core = self.solvers[frame_idx - 1].inductive_core().unwrap();
                        let mic =
                            self.mic(frame_idx, core, &[], MicType::DropVar(Default::default()));
                        if self.add_lemma(frame_idx, mic, false, None) {
                            return true;
                        }
                    } else {
                        break;
                    }
                }
            }
            if self.frame[frame_idx].is_empty() {
                return true;
            }
        }
        self.frame.early = self.level();
        false
    }

    pub fn propagete_to_inf_rec(
        &mut self,
        lastf: &mut Vec<FrameLemma>,
        ctp: LitVec,
        slv: &mut TransysSolver,
        count: &mut usize,
    ) -> bool {
        let ctp = LitOrdVec::new(ctp);
        let Some(lidx) = lastf.iter().position(|l| l.subsume(&ctp)) else {
            return false;
        };
        let lemma = lastf.swap_remove(lidx);
        loop {
            if slv.inductive(&lemma, true) {
                slv.add_clause(&!lemma.as_litvec());
                *count += 1;
                return true;
            } else {
                let target = self.tsctx.lits_next(lemma.as_litvec());
                let (ctp, _) = self.lift.lift(
                    slv,
                    target.iter().chain(self.tsctx.constraint.iter()),
                    |i, _| i == 0,
                );
                if !self.propagete_to_inf_rec(lastf, ctp, slv, count) {
                    return false;
                }
            }
        }
    }

    pub fn propagate_to_inf(&mut self) {
        // Keep recursive pushes local to this comparison.
        let mut slv = self.inf_solver.clone();
        let mut count = 0;
        let mut lastf = self.frame.last().clone();
        lastf.shuffle(&mut self.rng);
        while let Some(lemma) = lastf.pop() {
            loop {
                if slv.inductive(&lemma, true) {
                    slv.add_clause(&!lemma.as_litvec());
                    count += 1;
                    break;
                } else {
                    let target = self.tsctx.lits_next(lemma.as_litvec());
                    let (ctp, _) = self.lift.lift(
                        &mut slv,
                        target.iter().chain(self.tsctx.constraint.iter()),
                        |i, _| i == 0,
                    );
                    if !self.propagete_to_inf_rec(&mut lastf, ctp, &mut slv, &mut count) {
                        break;
                    }
                }
            }
        }
        log::info!("inf len={count}");
    }

    pub fn propagate_to_inf2(&mut self) {
        let start = Instant::now();
        let iter_max = 7;
        let mut cand: Vec<_> = self
            .frame
            .last()
            .iter()
            .map(|l| l.as_litvec().clone())
            .collect();
        if cand.is_empty() {
            return;
        }
        for k in 0..=iter_max {
            if k == iter_max {
                self.statistic.propagate.push_inf_time += start.elapsed();
                return;
            }
            let mut slv = TransysSolver::new(&self.tsctx);
            for i in self.frame.inf.iter() {
                slv.add_clause(&!i.as_litvec());
            }
            for c in cand.iter() {
                slv.add_clause(&!c);
            }
            let mut new_cand = Vec::new();
            for c in cand.iter() {
                if slv.inductive(c, false) {
                    new_cand.push(c.clone());
                }
            }
            if new_cand.len() == cand.len() {
                break;
            } else {
                cand = new_cand;
            }
        }
        for c in cand {
            self.add_inf_lemma(c);
        }
        self.statistic.propagate.push_inf_time += start.elapsed();
    }

    /// Find the largest jointly inductive subset of the last frame (Houdini).
    pub fn propagate_to_inf3(&mut self) {
        let mut remaining = self.frame.last().len();
        if remaining == 0 {
            return;
        }
        let start = Instant::now();
        let mut slv = cadical::CaDiCaL::new();
        self.tsctx.load_trans(&mut slv, true);
        for lemma in self.frame.inf.iter() {
            slv.add_clause(&!lemma.as_litvec());
        }

        let mut enabled = LitVec::new_with_cap(remaining);
        let mut violations = LitVec::new_with_cap(remaining);
        for lemma in self.frame.last().iter() {
            // A frame lemma stores the excluded cube q. Encode
            // (active -> !q) and (violated <-> active & q').
            let active = slv.new_var().lit();
            let violated = slv.new_var().lit();
            let mut clause = !lemma.as_litvec();
            clause.push(!active);
            slv.add_clause(&clause);
            let mut next = self.tsctx.lits_next(lemma.as_litvec());
            next.push(active);
            for clause in LitVvec::cnf_and(violated, &next) {
                slv.add_clause(&clause);
            }
            enabled.push(active);
            violations.push(violated);
        }
        slv.add_clause(&violations);

        while remaining > 0 && !self.is_interrupted() {
            if !slv.solve(&enabled) {
                // Removing lemmas in reverse keeps the remaining indices valid.
                for (i, active) in enabled.iter().enumerate().rev() {
                    if active.polarity() {
                        let lemma = &self.frame.last()[i];
                        if let Some(po) = &lemma.po {
                            self.obligations.remove(po);
                        }
                        self.add_inf_lemma(lemma.as_litvec().clone());
                    }
                }
                break;
            }

            // The same transition refutes every subset containing a violated lemma.
            let before = remaining;
            for (active, &violated) in enabled.iter_mut().zip(&violations) {
                if active.polarity() && slv.sat_value(violated) == Some(true) {
                    *active = !*active;
                    remaining -= 1;
                }
            }
            assert!(remaining < before);
        }
        self.statistic.propagate.push_inf_time += start.elapsed();
    }

    fn push_inf_candidates(&mut self, indices: Vec<usize>) {
        // Removing lemmas in reverse keeps the remaining indices valid.
        for i in indices.into_iter().rev() {
            let lemma = &self.frame.last()[i];
            if let Some(po) = &lemma.po {
                self.obligations.remove(po);
            }
            self.add_inf_lemma(lemma.as_litvec().clone());
        }
    }

    /// Houdini with GIPSAT. Only the disjunction of next-state violations is temporary.
    pub fn propagate_to_inf4(&mut self) {
        if self.frame.last().is_empty() || self.is_interrupted() {
            return;
        }
        let start = Instant::now();
        let mut rel = self.tsctx.rel.clone();
        let mut candidates = Vec::with_capacity(self.frame.last().len());
        for (i, cube) in self.frame.last().iter().enumerate() {
            // Register both gates in the DAG so GIPSAT can follow their dependencies.
            let holds = !rel.new_and(cube.iter());
            let violated = rel.new_and(cube.iter().map(|&l| self.tsctx.next(l)));
            candidates.push((i, holds, violated));
        }
        let mut slv = DagCnfSolver::new(&rel);
        for &c in &self.tsctx.constraint {
            slv.add_clause(&[c]);
        }
        for lemma in self.frame.inf.iter() {
            slv.add_clause(&!lemma.as_litvec());
        }

        while !candidates.is_empty() && !self.is_interrupted() {
            let current: LitVec = candidates.iter().map(|&(_, holds, _)| holds).collect();
            let violations: LitVec = candidates.iter().map(|&(_, _, v)| v).collect();
            if !slv.solve_with_constraint(&current, vec![violations]) {
                self.push_inf_candidates(candidates.into_iter().map(|(i, _, _)| i).collect());
                break;
            }
            let before = candidates.len();
            candidates.retain(|&(_, _, v)| slv.sat_value(v) != Some(true));
            assert!(candidates.len() < before);
        }
        self.statistic.propagate.push_inf_time += start.elapsed();
    }
}
