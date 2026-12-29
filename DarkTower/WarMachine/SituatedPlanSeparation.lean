import DarkTower.AIF.CascadeBuildGeneratedEndCompare
import DarkTower.AIF.CascadeBuildPlanPreference
import DarkTower.WarMachine.SituatedBuildRunModel
import DarkTower.AIF.LevelRecordOfRun

namespace DarkTower.WarMachine.SituatedPlanSeparation
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.PolicyRollout
open DarkTower.WarMachine.CascadeBuild
open scoped Classical
noncomputable section
abbrev S := SituatedBuildState Unit Unit Empty Unit
abbrev O := SituatedOpenOutcome Unit Unit Empty
abbrev M := Move Unit Empty
abbrev P := Policy M 2
local instance : DecidableEq S := Classical.decEq _
def W : Finset Unit := {()}
def π : P := ![.addSquare (), .handOver]
def ρ : P := ![.handOver, .handOver]
def good (c : Finset Unit) (j : Finset Empty) := IsCascade CertainSquare.sq ∅ c ∧ j = ∅

theorem allowed : Allowable good π ∧ Allowable good ρ := by
  constructor
  · refine ⟨by simp [HandsOver, stateOf, π, run, start, step], ?_, CertainSquare.cascade, rfl⟩
    simp [π, Tidy, Fresh, start]
  · refine ⟨by simp [HandsOver, stateOf, ρ, run, start, step], ?_, isCascade_empty _ _, rfl⟩
    simp [ρ, Tidy, Fresh]

def Q : EndPrediction Unit Unit Empty := habitEnd CertainSquare.sq (by decide : 0 < 1) CertainSquare.model

def readers : Readers Unit Empty Unit Unit where
  reader _ _ v := if v = .fits then 1 else 0
  reader_nonneg _ _ _ := by split_ifs <;> norm_num
  reader_sum _ _ := by simp
  ran _ _ _ _ := 1
  ran_nonneg _ _ _ _ := zero_le_one
  ran_sum _ _ _ := by simp
  review _ _ _ v := if v = .fits then 1 else 0
  review_nonneg _ _ _ _ := by split_ifs <;> norm_num
  review_sum _ _ _ := by simp

def hidden : Hidden Unit Unit := (fun _ => true, ())
def initial : S := (∅, ∅, start, hidden)
def trial : Trial S O M 2 :=
  situatedOpenBuildTrial readers Q ∅ (fun h => if h = hidden then 1 else 0)
    (by intro h; split_ifs <;> norm_num) (by simp) (canonicalPlan W)
    (buildHabit good (Habit.uniform _)) ⟨1, by norm_num⟩ (by decide)

theorem supported : 0 < trial.gen.E.weight π ∧ 0 < trial.gen.E.weight ρ := by
  change 0 < (buildHabit good (Habit.uniform _)).weight π ∧ 0 < (buildHabit good (Habit.uniform _)).weight ρ
  rw [buildHabit_of_allowable _ _ _ allowed.1, buildHabit_of_allowable _ _ _ allowed.2]
  exact ⟨zero_lt_one, zero_lt_one⟩

def evidence (_ : ℕ) (u : Finset Unit) : ℝ := if u = ∅ then 1 else 0
def K : S → Finset Unit → ℝ := softEndKernel (1 / 10)
theorem hK (s : S) (u : Finset Unit) : 0 ≤ K s u :=
  (softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10) s u).le

theorem initial_mass (s : S) : trial.gen.model.q₀ s = if s = initial then 1 else 0 := by
  change (if s.start = ∅ ∧ s.build.1 = start then
    Q.mass start ∅ s.finish * (if s.build.2 = hidden then 1 else 0) else 0) = _
  have h : Q.mass start ∅ s.finish = if s.finish = ∅ then 1 else 0 := (CertainSquare.rows s.finish).1
  rw [h]
  rcases s with ⟨a, f, p, h⟩
  simp [initial, SituatedBuildState.start, SituatedBuildState.finish, SituatedBuildState.build]
  split_ifs <;> simp_all

theorem belief (p : P) : ∃ b, trial.softBeliefUnder K hK evidence p 0 = some b ∧
    ∀ s, b.p s = if s = initial then 1 else 0 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (trial.softBeliefUnder_isSome_of_pos K hK evidence
      (softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10)) p 0)
  refine ⟨b, hb, ?_⟩
  have he := congrArg (Option.map (·.p)) hb
  change (softBayes K hK noTransition noTransition_nonneg (evidence 0)
    (initialBeliefAsBelief trial.gen.model)).map (·.p) = some b.p at he
  rw [softBayes_p, predictedState_noTransition, initialBeliefAsBelief_p] at he
  change softUpdate K (evidence 0) trial.gen.model.q₀ = some b.p at he
  have hl : softLikelihood K (evidence 0) initial = 1 := by
    unfold evidence
    rw [softLikelihood_point]; rfl
  simp [softUpdate, softEvidence, initial_mass, hl] at he
  intro s; rw [← he]
  by_cases hs : s = initial <;> simp [hs, hl]

private theorem push {Y : Type} [Fintype Y] (q : S → ℝ) (k : S → Y → ℝ)
    (read : Y → Prop) (source : S → Prop) [DecidablePred read] [DecidablePred source]
    (hr : ∀ s, ∑ y, k s y = 1) (hs : ∀ s y, k s y ≠ 0 → (read y ↔ source s)) :
    (∑ y, if read y then ∑ s, k s y * q s else 0) = ∑ s, if source s then q s else 0 := by
  have h (y : Y) : (if read y then ∑ s, k s y * q s else 0) =
      ∑ s, if source s then k s y * q s else 0 := by
    rw [show (if read y then ∑ s, k s y * q s else 0) =
        ∑ s, if read y then k s y * q s else 0 by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hz : k s y = 0 <;> simp [hz, hs s y]
  simp_rw [h]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by
    by_cases hsrc : source s <;> simp [hsrc, ← Finset.sum_mul, hr]

def mass (p : P) (b : Belief S) : ℝ :=
  ∑ o, if W ⊆ o.1.1 then predictedOutcome (planningModel trial.gen.model b)
    (policySeq (by decide : 0 < 2) p) 2 o else 0

theorem transfer (p : P) (b : Belief S) :
    mass p b = ∑ s, if W ⊆ s.finish then rolloutState (planningModel trial.gen.model b)
      (policySeq (by decide : 0 < 2) p) 1 s else 0 := by
  unfold mass predictedOutcome
  refine (push (rolloutState (planningModel trial.gen.model b) (policySeq (by decide : 0 < 2) p) 2)
    _ (fun o : O => W ⊆ o.1.1) (fun s => W ⊆ s.start)
    trial.gen.model.A_colsum ?_).trans ?_
  · intro s o ho
    rw [readers.situatedOpenA_snapshot_of_pos
      (lt_of_le_of_ne (trial.gen.model.A_nonneg _ _) ho.symm)]
  · simp only [rolloutState_succ]
    apply push _ _ _ (fun s => W ⊆ s.finish) (trial.gen.model.B_rowsum _)
    intro s y hy
    rw [situatedBuildKernel_start Q _ (s := s) (s' := y)
      (lt_of_le_of_ne (trial.gen.model.B_nonneg _ _ _) hy.symm)]

theorem first (p : P) (b : Belief S) (hb : ∀ s, b.p s = if s = initial then 1 else 0) :
    mass p b = Q.mass (step (p 0) start) ∅ W := by
  rw [transfer]
  have hr (s : S) : rolloutState (planningModel trial.gen.model b)
      (policySeq (by decide : 0 < 2) p) 1 s = situatedBuildKernel Q (p 0) initial s := by
    change (∑ z, trial.gen.model.B (p 0) z s * b.p z) = _
    simp [hb, show trial.gen.model.B = situatedBuildKernel Q from rfl]
  simp_rw [hr]
  have hw (u : Finset Unit) : W ⊆ u ↔ u = W := by
    constructor
    · exact fun h => Finset.Subset.antisymm (by intro x _; cases x; simp [W]) h
    · intro h; rw [h]
  simp_rw [hw]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  simp [situatedBuildKernel, initial, SituatedBuildState.start, SituatedBuildState.finish,
    SituatedBuildState.build, hidden, ite_and]

theorem separation : ∃ b c, trial.softBeliefUnder K hK evidence π 0 = some b ∧
    trial.softBeliefUnder K hK evidence ρ 0 = some c ∧
    mass π b = 1 / 2 ∧ mass ρ c = 0 ∧ mass ρ c < mass π b := by
  obtain ⟨b, hb, h⟩ := belief π
  obtain ⟨c, hc, g⟩ := belief ρ
  refine ⟨b, c, hb, hc, ?_⟩
  rw [first π b h, first ρ c g]
  have hπ : Q.mass (step (π 0) start) ∅ W = 1 / 2 := (CertainSquare.rows W).2
  have hρ : Q.mass (step (ρ 0) start) ∅ W = 0 := by
    change CertainSquare.prediction.mass start ∅ W = 0
    rw [(CertainSquare.rows W).1]; simp [W]
  rw [hπ, hρ]; norm_num

end
end DarkTower.WarMachine.SituatedPlanSeparation
