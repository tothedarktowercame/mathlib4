import DarkTower.WarMachine.PreferenceSurprise

/-!
# When patterns do not always fire: risk and the surprise of preferences part ways

With θ = 1 the risk of a point prediction and the surprise of preferences coincide
(`PreferenceSurprise.surprise_point`, `SelectionGainModality.riskSum_point`: both `−log C(o)`).
Under uncertainty they rank policies differently.

One want clause, met or not. The preference puts mass `9/10` on "met" (used both as the
distribution `C` for risk and as the effect `c` for the surprise of preferences). Compare a policy
whose pattern always fires (the clause is met for certain) with one whose pattern fires nine times
in ten.

* `risk_prefers_matching`: the KL risk `D_KL[Q(o|π) ‖ C]` is `0` for the nine-in-ten policy and
  positive for the certain one. Risk is minimised by matching the preference *distribution*, so it
  penalises a policy for being more reliable than `C`'s mass on "met".
* `surprise_prefers_reliable`: the surprise of preferences `−log E_{Q(o|π)} c(o)` is lower for the
  certain policy than for the nine-in-ten one. It is minimised by making preferred outcomes as
  likely as possible.

So on this pair the two objectives give opposite rankings. Tull, Kleiner & St Clere Smithe 2023
(Prop. 37) state EFE as bounded above by, and approximately equal to, the surprise of the
preferences; this example shows the approximation is not order-preserving in general. Which
behaviour the War Machine wants is a modelling choice to state, not a detail: a preference of 9/10
on "met" read as a distribution asks for the clause to fail one time in ten.
-/

namespace DarkTower.WarMachine.PreferenceSurpriseUncertain

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.OutcomeModalities
open DarkTower.WarMachine.PreferenceSurprise

noncomputable section

/-- A Boolean outcome, `true` with probability `θ`. -/
def bern (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ProbabilityKernel Unit Bool :=
  finiteKernel (fun _ b => if b then θ else 1 - θ)
    (by intro _ b; cases b <;> simp <;> linarith)
    (by intro _; simp)

/-- The preference: 9/10 on "met". -/
def pref : ProbabilityKernel Unit Bool := bern (9 / 10) (by norm_num) (by norm_num)

/-- The preference as an effect. -/
def prefE : Bool → ℝ := fun b => if b then 9 / 10 else 1 / 10

theorem risk_nine_in_ten : riskSum (bern (9 / 10) (by norm_num) (by norm_num)) pref = 0 := by
  simp [riskSum, bern, pref, finiteKernel, klTerm]

theorem risk_certain : riskSum (point true) pref = Real.log (10 / 9) := by
  simp [riskSum, point, pref, bern, finiteKernel, klTerm]

/-- **Risk prefers matching the preference distribution.** -/
theorem risk_prefers_matching :
    riskSum (bern (9 / 10) (by norm_num) (by norm_num)) pref < riskSum (point true) pref := by
  rw [risk_nine_in_ten, risk_certain]
  exact Real.log_pos (by norm_num)

theorem surprise_certain : prefSurprise (point true) prefE = - Real.log (9 / 10) := by
  rw [surprise_point]; simp [prefE]

theorem surprise_nine_in_ten :
    prefSurprise (bern (9 / 10) (by norm_num) (by norm_num)) prefE = - Real.log (41 / 50) := by
  unfold prefSurprise
  simp [bern, finiteKernel, prefE]
  norm_num

/-- **The surprise of preferences prefers the reliable policy.** -/
theorem surprise_prefers_reliable :
    prefSurprise (point true) prefE <
      prefSurprise (bern (9 / 10) (by norm_num) (by norm_num)) prefE := by
  rw [surprise_certain, surprise_nine_in_ten]
  have := Real.log_lt_log (by norm_num : (0:ℝ) < 41 / 50) (by norm_num : (41:ℝ) / 50 < 9 / 10)
  linarith

/-- **Opposite rankings** on the same pair of policies. -/
theorem rankings_disagree :
    riskSum (bern (9 / 10) (by norm_num) (by norm_num)) pref < riskSum (point true) pref ∧
    prefSurprise (point true) prefE <
      prefSurprise (bern (9 / 10) (by norm_num) (by norm_num)) prefE :=
  ⟨risk_prefers_matching, surprise_prefers_reliable⟩

end
end DarkTower.WarMachine.PreferenceSurpriseUncertain
