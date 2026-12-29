import DarkTower.WarMachine.LifecycleHoleProductHand
import DarkTower.WarMachine.LifecycleHoleCellNoveltyAscent
import DarkTower.WarMachine.SituatedStopZero
/-!
With positive counts, an empty first reading preserves the initial belief
for every supported habit. Under the false test a checked cell or an empty
return takes one step. Treating the forced return as a one-step run with
two empty readings is claude-67's reading, not a ruling by Joe. No carry,
plan message or joined run is constructed here.
-/
namespace DarkTower.WarMachine.LifecycleHoleSoftStop
open DarkTower.AIF PolicyPrecision ExactBeliefTrajectory LifecycleHoleCandidates
open LifecycleHoleFamilyRun (SoftLowerRun install)
open LifecycleHoleCellNovelty (learnTrial forecast exactG)
open LifecycleHoleChoice (O U)
open LifecycleHoleAscentNothing (stream)
noncomputable section
variable (a : U → O → ℝ) (ha : ∀ u o, 0 < a u o) (q : Belief O) (E : Handed Examples.Index)
  (β : PolicyTemperature) (ξ : ℕ → O → ℝ)
local notation "T₀" => learnTrial a ha q E β
abbrev model := (T₀).gen.model
local notation "M" => model a ha q E β
theorem first (h : ξ 0 = fun _ => 0) (p : Policy U 1) :
    (T₀).softBeliefUnder (M).A (M).A_nonneg ξ p 0 = LifecycleHoleCellNovelty.bel a ha q E β p 0 ∧
    (T₀).softFreeEnergy (M).A (M).A_nonneg ξ p 0 = 0 := by
  have ev : softEvidence (M).A (ξ 0) (initialBeliefAsBelief (M)).p = 1 := by
    simp [h, softEvidence, softLikelihood, (initialBeliefAsBelief (M)).sum_one]
  have hm : ((T₀).softBeliefUnder (M).A (M).A_nonneg ξ p 0).map (·.p) = some (M).q₀ := by
    rw [Trial.softBeliefUnder, softBayes_p, predictedState_noTransition, softUpdate, ev]
    simp [initialBeliefAsBelief, h, softLikelihood]
  obtain ⟨b, hb, hp⟩ := Option.map_eq_some_iff.mp hm
  refine ⟨hb.trans (congrArg some (by cases b; cases hp; rfl)), ?_⟩
  simp only [Trial.softFreeEnergy, (T₀).softStepFreeEnergy_zero _ _ _ _ hb, predictedState_noTransition, ev, Real.log_one, neg_zero, EReal.coe_zero]
theorem live (h : ξ 0 = fun _ => 0) (p : Policy U 1) :
    (T₀).softFreeEnergy (M).A (M).A_nonneg ξ p 0 ≠ ⊤ ∧ (T₀).gFrom ((T₀).softBeliefUnder (M).A (M).A_nonneg ξ) p 0 ≠ ⊤ := by
  obtain ⟨hb, hf⟩ := first a ha q E β ξ h p
  refine ⟨by rw [hf]; simp, ?_⟩
  have g := exactG a ha q E β p
  unfold Trial.gFrom at g ⊢
  rw [hb, g]; exact EReal.coe_ne_top _
theorem total (t : ℕ) (b : PolicyTemperature) (p : Policy U 1) (hp : 0 < (T₀).gen.E.weight p)
    (hf : (T₀).softFreeEnergy (M).A (M).A_nonneg ξ p t ≠ ⊤) (hg : (T₀).gFrom ((T₀).softBeliefUnder (M).A (M).A_nonneg ξ) p t ≠ ⊤) :
    ∑ i, (T₀).softPosteriorAt (M).A (M).A_nonneg ξ b t i = 1 :=
  PrecisionExists.sum_toReal_posterior _ _ _ _ (fun i => (T₀).softFreeEnergy_ne_bot _ _ _ i t)
    (fun i => (T₀).gFrom_ne_bot _ i t) ⟨p, (PrecisionExists.weightOf_ne_zero_iff _ _ _).mpr ⟨hp.ne', hf, hg⟩⟩
variable (h : ξ 0 = fun _ => 0) (he : ∃ p, 0 < (learnTrial a ha q E β).gen.E.weight p)
include h he
theorem start (b : PolicyTemperature) :
    (T₀).softStateEstimateUpTo (M).A (M).A_nonneg ξ b 0 0 = (M).q₀ := by
  obtain ⟨p, hp⟩ := he
  funext s
  rw [Trial.softStateEstimateUpTo, ← one_mul ((M).q₀ s), ← total a ha q E β ξ 0 b p hp (live a ha q E β ξ h p).1 (live a ha q E β ξ h p).2,
    Finset.sum_mul]
  simp [Trial.softSmoothedMassUpTo, Smoothing.smoothed_zero, Smoothing.evidence, Smoothing.fwd,
    Trial.streamLikelihood, h, softLikelihood, (M).q₀_sum]
theorem sameTest (E' : Handed Examples.Index) (he' : ∃ p, 0 < (learnTrial a ha q E' β).gen.E.weight p)
    (test : (U × O → ℝ) → Prop) (b c : PolicyTemperature) :
    test ((T₀).softStateEstimateUpTo (M).A (M).A_nonneg ξ b 0 0) ↔
    test ((learnTrial a ha q E' β).softStateEstimateUpTo (model a ha q E' β).A (model a ha q E' β).A_nonneg ξ c 0 0) := by
  rw [start a ha q E β ξ h he, start a ha q E' β ξ h he']; rfl
theorem yields : ∃ r, (T₀).SoftYields (M).A (M).A_nonneg ξ 0 Nat.one_pos r := by
  obtain ⟨p, hp⟩ := he
  exact (T₀).exists_softYields _ _ _ _ _ (fun i => (T₀).softFreeEnergy_ne_bot _ _ _ i 0)
    ⟨p, hp, live a ha q E β ξ h p⟩
def one (h : ξ 0 = fun _ => 0) (he : ∃ p, 0 < (learnTrial a ha q E β).gen.E.weight p)
    (hn : ∀ n z, 0 ≤ ξ n z) : SoftLowerRun T₀ (fun _ => False) :=
  ⟨ξ, hn, { stop := 1, stop_le := le_rfl, turn := fun _ _ => Classical.choose (yields a ha q E β ξ h he)
            stopTemperature := β
            yields := by intro n hn; have : n = 0 := by omega
                         subst n; exact Classical.choose_spec (yields a ha q E β ξ h he)
            settled := ((T₀).settledFrom_last_iff _ _ _).mpr rfl
            not_before := by simp, met := by simp }⟩
def zero (h : ξ 0 = fun _ => 0) (he : ∃ p, 0 < (learnTrial a ha q E β).gen.E.weight p)
    (hn : ∀ n z, 0 ≤ ξ n z) (test : (U × O → ℝ) → Prop) (ht : ∀ b, (∀ s, 0 ≤ b s) → test b) :
    SoftLowerRun T₀ test :=
  let r := Classical.choose_spec (yields a ha q E β ξ h he)
  ⟨ξ, hn, (T₀).stoppedReadingZero _ _ _ id test _ r.1
    (ht _ ((T₀).softStateEstimateUpTo_nonneg _ _ _ _ _ _))⟩
omit h he in
theorem sole (t : ℕ) (b : PolicyTemperature) (u : U) (hu : ∀ p, 0 < (T₀).gen.E.weight p → p 0 = u)
    (s : ∑ p, (T₀).softPosteriorAt (M).A (M).A_nonneg ξ b t p = 1) (g : Policy U 1 → ℝ) :
    ∑ p, (T₀).softPosteriorAt (M).A (M).A_nonneg ξ b t p * g p = g (fun _ => u) := by
  have off (i) (_ : i ∈ Finset.univ) (ne : i ≠ fun _ => u) : (T₀).softPosteriorAt (M).A (M).A_nonneg ξ b t i = 0 := by
    have hz : (T₀).gen.E.weight i = 0 := le_antisymm (le_of_not_gt fun hi =>
      ne (funext fun j => by fin_cases j; exact hu i hi)) ((T₀).gen.E.nonneg i)
    unfold Trial.softPosteriorAt
    rw [Trial.posteriorFrom_eq_zero_of_habit_zero _ _ _ _ _ _ hz, ENNReal.toReal_zero]
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) off] at s
  rw [Finset.sum_eq_single_of_mem (fun _ => u) (Finset.mem_univ _)
    (fun i hi ne => by rw [off i hi ne, zero_mul]), s, one_mul]
theorem action (hn : ∀ n z, 0 ≤ ξ n z) (u : U) (hu : ∀ p, 0 < (T₀).gen.E.weight p → p 0 = u) :
    ((one a ha q E β ξ h he hn).halt.turn 0 Nat.one_pos).action = u := by
  let r := Classical.choose (yields a ha q E β ξ h he)
  obtain ⟨p, hp⟩ := id he
  apply (T₀).selectsFrom_eq_of_unique_support _ _ r.temperature 0 Nat.one_pos u _ hu
    _ (Classical.choose_spec (yields a ha q E β ξ h he)).2
  rw [SituatedReturnDominance.actionMassFrom_zero_eq_posterior]
  refine (ENNReal.toReal_pos_iff.mp ?_).1
  have s := sole a ha q E β ξ 0 r.temperature u hu (total a ha q E β ξ 0 r.temperature p hp (live a ha q E β ξ h p).1 (live a ha q E β ξ h p).2)
    (fun i => if i = (fun _ => u) then 1 else 0)
  simp at s; exact lt_of_lt_of_eq zero_lt_one s.symm
theorem returned (h1 : ξ 1 = fun _ => 0) (hn : ∀ n z, 0 ≤ ξ n z)
    (hu : ∀ p, 0 < (T₀).gen.E.weight p → p 0 = none) (s : U × O) :
    (one a ha q E β ξ h he hn).halt.lastEstimate s = if s.1 = none then (forecast a ha none).p s.2 else 0 := by
  let p : Policy U 1 := fun _ => none
  have live : (T₀).softBeliefUnder (M).A (M).A_nonneg ξ p 1 ≠ none := by
    rw [Ne, ← Option.map_eq_none_iff (f := fun b : Belief (U × O) => b.p),
      (T₀).softBeliefUnder_succ _ _ _ _ _ (first a ha q E β ξ h p).1, softBayes_p, softUpdate]
    simp [softEvidence, h1, softLikelihood, predictedState_sum _ _ ((T₀).gen.model.B_rowsum _) (initialBeliefAsBelief (M)).sum_one]
  obtain ⟨b, hb'⟩ := Option.ne_none_iff_exists'.mp live
  obtain ⟨i, hi⟩ := he
  have hi : 0 < (T₀).gen.E.weight p := (show i = p from funext fun j => by fin_cases j; exact hu i hi) ▸ hi
  have sum := total a ha q E β ξ 1 β p hi ((T₀).softFreeEnergy_ne_top_of_some _ _ _ _ _ hb')
    (by simp [Trial.gFrom, hb'])
  change (T₀).softStateEstimateUpTo (M).A (M).A_nonneg ξ β 1 1 s = _
  rw [Trial.softStateEstimateUpTo, sole a ha q E β ξ 1 β none hu sum]
  have fw (z) : Smoothing.fwd (Trial.streamLikelihood (M).A ξ) (fun n => (T₀).gen.model.B ((T₀).actionAt (fun _ => none) n))
        (T₀).gen.model.q₀ id 1 z = (T₀).gen.model.B none s z := by
      simp [Smoothing.fwd, Trial.streamLikelihood, h, h1, softLikelihood, Trial.actionAt, PolicyRollout.policySeq]
      change (∑ i, (T₀).gen.model.B none s z * (M).q₀ i) = _
      rw [← Finset.mul_sum, (M).q₀_sum, mul_one]
  simp [Trial.softSmoothedMassUpTo, Smoothing.smoothed_zero, Smoothing.evidence, fw, (T₀).gen.model.B_rowsum]
  rfl
omit h in
theorem attempt (o : O) (hn : ∀ n z, 0 ≤ stream o n z) (v : U) (z : O) :
    let r := one a ha q E β (stream o) rfl he hn
    r.halt.stop = 1 ∧ r.halt.lastEstimate (v, z) =
      LifecycleHoleCellNoveltyAscent.post a ha q E β o (fun _ => v) * LifecycleHoleAscent.point o z :=
  ⟨rfl, LifecycleHoleCellNoveltyAscent.joint a ha q E β o v z⟩
open LifecycleHoleProductHand.Fixture
omit h he in
theorem fixture (u : U) :
    let input : ℕ → O → ℝ := if u = none then fun _ _ => 0 else stream LifecycleHoleAscentSupport.pass
    let t := install join (single u) (base β) prediction nonneg sum
    ∃ r : SoftLowerRun t (fun _ => False), r.ξ = input ∧ r.halt.stop = 1 ∧
      ∃ ht : 0 < r.halt.stop, (r.halt.turn 0 ht).action = u := by
  let input : ℕ → O → ℝ := if u = none then fun _ _ => 0 else stream LifecycleHoleAscentSupport.pass
  have hn (n z) : 0 ≤ input n z := by
    by_cases h : u = none <;> by_cases k : n = 0 <;> simp [input, h, k, stream]
    exact ite_nonneg zero_le_one le_rfl
  let H := (single u).descend prediction nonneg
  dsimp only [base]
  rw [LifecycleHoleProductHand.trialEquality]
  have support (p) : (learnTrial (fun i z => seed.a.conc z i) (fun i z => seed.a.pos z i)
      (LifecycleHoleStartRisk.forecast none).predicted (LifecycleHoleStartHand.asHanded H) β).gen.E.weight p =
      if p 0 = u then 1 else 0 := by rw [LifecycleHoleProductHand.reindexed]; exact weight β u prediction nonneg sum p
  have h0 : input 0 = fun _ => 0 := by unfold input stream; split_ifs <;> rfl
  refine ⟨one _ _ _ _ _ input h0 ⟨fun _ => u, by rw [support]; simp⟩ hn, rfl, rfl, Nat.one_pos, ?_⟩
  apply action
  intro p hp; rw [support] at hp; by_contra ne; simp [ne] at hp
