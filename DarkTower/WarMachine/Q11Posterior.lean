import DarkTower.WarMachine.Requirements

/-!
# Q11 under the policy posterior: witnesses

R14 (2026-12-10): the task choice takes the action with the largest mass under
pi = sigma(ln E - F - gamma G) (Friston et al. 2017, eqs. 2.7 and 11).  The record
below has the shape of the 2026-12-10 rehearsal's click 2: two policies with the
same G at t (0.9752) and different F (0.167, 0.336), on different tasks.  The
posterior chooses the one with lower F; the argmin-G clause refuses the same
record, because G alone ties at the minimum.

Scores, ln E = 0 for all and gamma = 1: 70000: -1.1422, 70001: -1.3112,
70002: -3.4841, stopping (79999): -4.7875.  Softmax, rounded to four places:
0.5085, 0.4294, 0.0489, 0.0133.
-/

namespace DarkTower.WarMachine.Q11Posterior

open DarkTower.WarMachine.Requirements

def posteriorClickTwo : RunFacts :=
  { selectionGood with
    choiceRule := .policyPosterior
    stoppingId := 79999
    policyG := [(70000, 9752 / 10000), (70001, 9752 / 10000), (70002, 34841 / 10000)]
    abstentionG := 47875 / 10000
    policyF := [(70000, some (167 / 1000)), (70001, some (336 / 1000)), (70002, some 0),
      (79999, some 0)]
    policyLnE := [(70000, 0), (70001, 0), (70002, 0), (79999, 0)]
    gamma := 1
    policyPosterior :=
      [(70000, 5085 / 10000), (70001, 4294 / 10000), (70002, 489 / 10000), (79999, 133 / 10000)]
    policyAction := [(70000, some 1), (70001, some 2), (70002, some 3), (79999, none)]
    currentDecision := .pick 1 70000 }

theorem posterior_click_two_Q11 : Q11 posteriorClickTwo = true := by native_decide

/-- The same record read by argmin G: the minimum is tied, so it is refused. -/
theorem posterior_click_two_not_argminG :
    Q11 { posteriorClickTwo with choiceRule := .argminG } = false := by native_decide

/-- A tie at the top of the action marginal: the posterior did not choose. -/
theorem action_mass_tie_not_Q11 :
    Q11 { posteriorClickTwo with
      policyPosterior :=
        [(70000, 4689 / 10000), (70001, 4689 / 10000), (70002, 489 / 10000),
          (79999, 133 / 10000)] } = false := by native_decide

/-- Masses against the scores: the lower-scored policy carries the larger mass. -/
theorem mass_against_score_not_Q11 :
    Q11 { posteriorClickTwo with
      policyPosterior :=
        [(70000, 4294 / 10000), (70001, 5085 / 10000), (70002, 489 / 10000),
          (79999, 133 / 10000)]
      currentDecision := .pick 2 70001 } = false := by native_decide

/-- The action chosen is not the one with the largest mass. -/
theorem smaller_action_not_Q11 :
    Q11 { posteriorClickTwo with currentDecision := .pick 2 70001 } = false := by
  native_decide

/-- A policy without F: the posterior is not recorded. -/
theorem missing_F_not_Q11 :
    Q11 { posteriorClickTwo with
      policyF := [(70000, some (167 / 1000)), (70002, some 0), (79999, some 0)] } = false := by
  native_decide

/-- Stopping left out of the posterior. -/
theorem stopping_absent_not_Q11 :
    Q11 { posteriorClickTwo with
      policyPosterior := [(70000, 5085 / 10000), (70001, 4294 / 10000), (70002, 489 / 10000)] }
      = false := by native_decide

/-- Two policies on one task: the action marginal sums them.  70001 moves to task 1,
so task 1 carries 0.9379. -/
theorem shared_action_Q11 :
    Q11 { posteriorClickTwo with
      policyAction := [(70000, some 1), (70001, some 1), (70002, some 3), (79999, none)] }
      = true := by native_decide

/-- The stop action chosen mid-trial, when it carries the largest mass. -/
def stopChosen : RunFacts :=
  { posteriorClickTwo with
    abstentionG := 1 / 10
    policyPosterior :=
      [(70000, 2000 / 10000), (70001, 1700 / 10000), (70002, 300 / 10000), (79999, 6000 / 10000)]
    currentDecision := .stopEpoch }

theorem stop_chosen_Q11 : Q11 stopChosen = true := by native_decide

/-- Stop chosen when a task carries more mass. -/
theorem stop_not_largest_not_Q11 :
    Q11 { posteriorClickTwo with currentDecision := .stopEpoch } = false := by native_decide

/-- The stop action has no argmin-G reading. -/
theorem stop_epoch_not_argminG :
    Q11 { stopChosen with choiceRule := .argminG } = false := by native_decide

/-! Ruled-out policies (Joe 2026-12-12).  The rehearsal's click 2 had 15 policies
ruled out by the observed outcome, stopping among them (F = +∞, pi = 0), and 5
finite.  Below: 70002 and stopping ruled out, mass exactly 0; the choice is
unchanged, the finite masses renormalised (0.5420, 0.4580). -/
def ruledOutClickTwo : RunFacts :=
  { posteriorClickTwo with
    policyF := [(70000, some (167 / 1000)), (70001, some (336 / 1000)), (70002, none),
      (79999, none)]
    policyPosterior := [(70000, 5420 / 10000), (70001, 4580 / 10000), (70002, 0), (79999, 0)] }

theorem ruled_out_click_two_Q11 : Q11 ruledOutClickTwo = true := by native_decide

/-- A ruled-out policy with positive mass: refused. -/
theorem ruled_out_with_mass_not_Q11 :
    Q11 { ruledOutClickTwo with
      policyPosterior := [(70000, 5400 / 10000), (70001, 4500 / 10000), (70002, 100 / 10000),
        (79999, 0)] } = false := by native_decide

/-- A finite policy with mass 0: refused (0 is the ruled-out mass only). -/
theorem finite_with_zero_mass_not_Q11 :
    Q11 { ruledOutClickTwo with
      policyPosterior := [(70000, 1), (70001, 0), (70002, 0), (79999, 0)] } = false := by
  native_decide

/-- Every policy ruled out: there is no posterior. -/
theorem all_ruled_out_not_Q11 :
    Q11 { ruledOutClickTwo with
      policyF := [(70000, none), (70001, none), (70002, none), (79999, none)]
      policyPosterior := [(70000, 0), (70001, 0), (70002, 0), (79999, 0)] } = false := by
  native_decide

/-- A ruled-out policy still needs its G: F ruled out does not excuse a missing G. -/
theorem ruled_out_without_G_not_Q11 :
    Q11 { ruledOutClickTwo with
      policyG := [(70000, 9752 / 10000), (70001, 9752 / 10000)] } = false := by native_decide

end DarkTower.WarMachine.Q11Posterior
