import DarkTower.WarMachine.R1Records

/-!
# B17 worked through R1Records

The records of the B17 cookie-jar case (futon3c `holes/missions/M-cascade-live-causal.md`,
read 2026-11-25 from xtdb/xtdb#5637 and GitHub's API):

* o3, 2026-07-16: the design comment on #5637; o4, 2026-07-20: jarohen's reply to it;
* o5, 2026-09-03: the benchmark linked on #5637;
* o6, since then: no trace of use (no reply, 0 stars, 0 forks, no citing code or issue).

Hidden state for B17 is its rung. One record channel is stated here, "a trace of use is
seen", with an illustrative likelihood (`traceProb`; the numbers are placeholders for Joe
to calibrate, not measurements): traces are rare unless the benchmark is used. Prior
counts are one per rung (no view).

* `noTrace_lowers_realised`: o6, read through that channel, lowers R1's mean on
  REALISED from 1/5 to 37/204 — absence is weak evidence, and it moves the belief a
  little, not to zero.
* `design_link_credited`: the link "a design comment on the maintainer's issue brings
  engagement" gets one trial, cause o3 (day 197) before effect o4 (day 201), and θ moves
  from 1/2 to 2/3.
* `reply_before_comment_not_credited`: the control; had the reply been dated before
  the comment, the link would not move.
-/

namespace DarkTower.WarMachine.R1RecordsB17

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.BenefitBelief
open DarkTower.WarMachine.R1Records

noncomputable section

/-- The single benefit of this instance. -/
inductive Benefit | b17
  deriving DecidableEq

/-- Prior: one count per rung. -/
def prior : R1 Benefit where
  counts := fun _ _ => 1
  pos := fun _ _ => one_pos

/-- Illustrative probability of seeing a trace of use, by rung. -/
def traceProb : Rung → ℝ
  | .none => 1 / 10
  | .available => 1 / 10
  | .used => 3 / 10
  | .witnessed => 4 / 10
  | .realised => 7 / 10

/-- The channel: `true` = a trace of use seen, `false` = no trace. -/
def traceChannel : ProbabilityKernel Rung Bool :=
  finiteKernel (fun k seen => if seen then traceProb k else 1 - traceProb k)
    (by intro k seen; cases k <;> cases seen <;> simp [traceProb] <;> norm_num)
    (by intro k; simp)

theorem prior_total : total prior .b17 = 5 := by
  unfold total; rw [sum_rung]; simp [prior]; norm_num

theorem prior_belief (k : Rung) : (belief prior .b17).mass () k = 1 / 5 := by
  show prior.counts .b17 k / total prior .b17 = 1 / 5
  rw [prior_total]; simp [prior]

theorem prior_realised : (belief prior .b17).mass () .realised = 1 / 5 := prior_belief _

theorem channel_false (k : Rung) : traceChannel.mass k false = 1 - traceProb k := by
  simp [traceChannel, finiteKernel]

theorem evidence_noTrace : evidence prior .b17 traceChannel false = 17 / 25 := by
  unfold evidence
  rw [sum_rung]
  simp only [prior_belief, channel_false, traceProb]
  norm_num

/-- **o6 lowers REALISED a little:** from 1/5 to 37/204. -/
theorem noTrace_lowers_realised :
    (belief (observeRecord prior .b17 traceChannel false) .b17).mass () .realised = 37 / 204 := by
  rw [observeRecord_mean prior .b17 traceChannel false (by rw [evidence_noTrace]; norm_num),
    prior_total]
  unfold posterior
  rw [evidence_noTrace, prior_belief, channel_false]
  simp only [prior, traceProb]
  norm_num

theorem noTrace_is_weak :
    (belief prior .b17).mass () .realised >
      (belief (observeRecord prior .b17 traceChannel false) .b17).mass () .realised ∧
    (belief (observeRecord prior .b17 traceChannel false) .b17).mass () .realised > 0 := by
  rw [noTrace_lowers_realised, prior_realised]
  norm_num

/-! ## R1-cause: the design-engagement link -/

/-- The two links the B17 case is about. -/
inductive Link | designEngagement | benchmarkUse
  deriving DecidableEq

def causePrior : CauseBelief Link where
  counts := fun _ => (1, 1)
  pos := fun _ => ⟨one_pos, one_pos⟩

/-- Days of the year: 2026-07-16 is day 197, 2026-07-20 is day 201. -/
def o3Day : ℕ := 197
def o4Day : ℕ := 201

theorem design_link_credited :
    theta (creditOrdered causePrior .designEngagement 1 zero_le_one le_rfl o3Day o4Day)
      .designEngagement = 2 / 3 := by
  simp [creditOrdered, o3Day, o4Day, theta, creditLink, causePrior]
  norm_num

theorem reply_before_comment_not_credited :
    creditOrdered causePrior .designEngagement 1 zero_le_one le_rfl o4Day o3Day = causePrior :=
  effect_before_cause_no_credit _ _ _ _ _ _ _ (by decide)

theorem benchmark_link_untouched :
    theta (creditOrdered causePrior .designEngagement 1 zero_le_one le_rfl o3Day o4Day)
      .benchmarkUse = 1 / 2 := by
  simp [creditOrdered, o3Day, o4Day, theta, creditLink, causePrior]
  norm_num

end
end DarkTower.WarMachine.R1RecordsB17
