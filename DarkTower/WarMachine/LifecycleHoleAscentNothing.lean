import DarkTower.WarMachine.LifecycleHoleAscentSupport

/-!
A zero message at turn zero gives unit likelihood and preserves the initial
belief. A point reading at turn one gives the observed cell under every
positive forecast. With a supported policy the posterior normalizes habit
times forecast. This concerns soft trial readouts, without a stopped run,
lower carry or a comparison to the unit-state model.
-/
namespace DarkTower.WarMachine.LifecycleHoleAscentNothing
open DarkTower.AIF PolicyPrecision ExactBeliefTrajectory PolicyRollout
open LifecycleHoleAscent (point holeUp pointUp)
open LifecycleHoleAscentSupport (cellTrial fullSupport pass)
open LifecycleHoleChoice (O U unit high low equal)
open LifecycleHoleCandidates (Handed)
open LifecycleHoleCandidates.Examples (Index)
noncomputable section

def stream (o : O) (n : ℕ) : O → ℝ := if n = 0 then fun _ => 0 else fun z => if z = o then 1 else 0
variable {f : U → Belief O} {q : Belief O} {E : Handed Index} {β : PolicyTemperature}
  (t : Trial O O U 1) (o : O) (π : Policy U 1)
def bel := t.softBeliefUnder t.gen.model.A t.gen.model.A_nonneg (stream o)
def free := t.softFreeEnergy t.gen.model.A t.gen.model.A_nonneg (stream o)
def post := (t.posteriorFrom (bel t o) (free t o) t.betaPrior 1 π).toReal
theorem nothing (s : O) : softLikelihood t.gen.model.A (stream o 0) s = 1 := by
  simp [stream, softLikelihood]

theorem first : ∃ b, bel t o π 0 = some b ∧ b.p = t.gen.model.q₀ ∧ free t o π 0 = 0 := by
  have ev : softEvidence t.gen.model.A (stream o 0) t.gen.model.q₀ = 1 := by
    simp [softEvidence, nothing, t.gen.model.q₀_sum]
  have h : (bel t o π 0).map (·.p) = some t.gen.model.q₀ := by
    rw [bel, Trial.softBeliefUnder, softBayes_p, predictedState_noTransition]
    simp [initialBeliefAsBelief, softUpdate, ev, nothing]
  obtain ⟨b, hb, hp⟩ := Option.map_eq_some_iff.mp h
  refine ⟨b, hb, hp, ?_⟩
  rw [free, Trial.softFreeEnergy, t.softStepFreeEnergy_zero _ _ _ _ hb, predictedState_noTransition]
  simp [initialBeliefAsBelief, ev]

variable (f q E β)
local notation "T₀" => cellTrial f q E β

theorem evidence (b : Belief O) :
    let prior := predictedState ((T₀).gen.model.B ((T₀).actionAt π 0)) b.p
    prior = (f (π 0)).p ∧ softEvidence (T₀).gen.model.A (stream o 1) prior = (f (π 0)).p o := by
  have h : predictedState ((T₀).gen.model.B ((T₀).actionAt π 0)) b.p = (f (π 0)).p := by
    funext s
    simp [predictedState, cellTrial, Trial.actionAt, policySeq, ← Finset.mul_sum, b.sum_one]
  refine ⟨h, ?_⟩
  rw [h]
  simp [softEvidence, stream, softLikelihood_point, cellTrial]

theorem read (h : 0 < (f (π 0)).p o) :
    (∃ b, bel T₀ o π 1 = some b ∧ b.p = point o) ∧
    free T₀ o π 1 = ↑(-Real.log ((f (π 0)).p o)) := by
  obtain ⟨b, hb, _, hF⟩ := first T₀ o π
  have ev := evidence f q E β o π b
  have hp : (bel T₀ o π 1).map (·.p) = some (point o) := by
    rw [bel, (T₀).softBeliefUnder_succ _ _ _ _ _ hb, softBayes_p, softUpdate, ev.2, ev.1, if_neg h.ne']
    congr 1
    funext z
    by_cases hz : z = o
    · subst z; simp [stream, point, softLikelihood_point, cellTrial, h.ne']
    · simp [stream, point, softLikelihood_point, cellTrial, hz, Ne.symm hz]
  obtain ⟨a, ha, hp⟩ := Option.map_eq_some_iff.mp hp
  refine ⟨⟨a, ha, hp⟩, ?_⟩
  rw [free, Trial.softFreeEnergy, show (T₀).softFreeEnergy (T₀).gen.model.A (T₀).gen.model.A_nonneg (stream o) π 0 = 0 from hF,
    (T₀).softStepFreeEnergy_succ _ _ _ _ _ hb ha, ev.2, zero_add]

def weight (p : Policy U 1) := (T₀).gen.E.weight p * (f (p 0)).p o

theorem posterior (hf : ∀ u z, 0 < (f u).p z) :
    post T₀ o π = weight f q E β o π / ∑ p, weight f q E β o p := by
  have F (p) := (read f q E β o p (hf _ _)).2
  have G (p) : (T₀).gFrom (bel T₀ o) p 1 = 0 := by
    obtain ⟨b, hb, _⟩ := (read f q E β o p (hf _ _)).1
    simp [Trial.gFrom, hb]
  unfold post Trial.posteriorFrom
  rw [PrecisionExists.toReal_posterior _ _ _ _ (fun p => by rw [F]; exact EReal.coe_ne_bot _)
    (fun p => by rw [G]; exact EReal.zero_ne_bot)]
  simp [F, G, PrecisionExists.weightOf, PrecisionExists.Z, Real.exp_log (hf _ _), weight]
theorem total (hf : ∀ u z, 0 < (f u).p z) (he : ∃ p, 0 < (T₀).gen.E.weight p) :
    ∑ p, post T₀ o p = 1 := by
  obtain ⟨p, hp⟩ := he
  rw [Finset.sum_congr rfl (fun u _ => posterior f q E β o u hf), ← Finset.sum_div]
  exact div_self (Finset.sum_pos' (fun u _ => mul_nonneg ((T₀).gen.E.nonneg u) (hf _ _).le)
    ⟨p, Finset.mem_univ _, mul_pos hp (hf _ _)⟩).ne'

theorem estimate (hf : ∀ u z, 0 < (f u).p z) (he : ∃ p, 0 < (T₀).gen.E.weight p) :
    (T₀).softStateEstimate (T₀).gen.model.A (T₀).gen.model.A_nonneg (stream o) 1 = point o := by
  funext z
  change (∑ p, post T₀ o p * (T₀).softSmoothedMass (T₀).gen.model.A (stream o) p 1 z) = _
  rw [← one_mul (point _ _), ← total f q E β o hf he, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  let A := Trial.streamLikelihood (T₀).gen.model.A (stream o)
  let B := fun n => (T₀).gen.model.B ((T₀).actionAt p n)
  have fw (s) : Smoothing.fwd A B q.p id 1 s = if s = o then (f (p 0)).p o else 0 := by
    by_cases hs : s = o <;> simp [Smoothing.fwd, A, B, Trial.streamLikelihood, stream,
      cellTrial, Trial.actionAt, policySeq, ← Finset.mul_sum, q.sum_one, hs, Ne.symm, softLikelihood]
  have ev : Smoothing.evidence A B q.p id 1 = (f (p 0)).p o := by simp [Smoothing.evidence, fw]
  change _ * (if Smoothing.evidence A B q.p id 1 = 0 then 0 else Smoothing.smoothed A B q.p id 1 0 z) = _
  by_cases hz : z = o <;> simp [Smoothing.smoothed_zero, ev, fw, point, (hf _ _).ne', hz]

theorem ruledOut (h : (f (π 0)).p o = 0) : bel T₀ o π 1 = none ∧ post T₀ o π = 0 := by
  obtain ⟨b, hb, _, _⟩ := first T₀ o π
  have lost : bel T₀ o π 1 = none := by
    rw [← Option.map_eq_none_iff (f := fun b : Belief O => b.p), bel, (T₀).softBeliefUnder_succ _ _ _ _ _ hb,
      softBayes_p, softUpdate, (evidence f q E β o π b).2, if_pos h]
  refine ⟨lost, ?_⟩
  unfold post Trial.posteriorFrom
  rw [extendedPolicyPosterior_top _ _ (fun p => free T₀ o p 1) _ π
    ((T₀).softFreeEnergy_of_none _ _ _ _ _ lost)]
  simp

def columns (u : U) := (LifecycleHoleStartRisk.forecast u).predicted
abbrev runtime (β : PolicyTemperature) := cellTrial columns (columns none) equal β

theorem exampleUp {V : Type} [DecidableEq V] (s w : Finset V) :
    let t := runtime β
    let e := t.softStateEstimate t.gen.model.A t.gen.model.A_nonneg (stream pass) 1
    e = point pass ∧ holeUp s w e = point (s ∪ w) := by
  have h := estimate columns (columns none) equal β pass fullSupport
    ⟨fun _ => none, by norm_num [cellTrial, equal, LifecycleHoleChoice.handed, unit]⟩
  exact ⟨h, by dsimp only [runtime]; rw [h, pointUp]; rfl⟩

theorem control : bel (LifecycleHoleChoice.trial high low equal β) pass π 1 = none ∧
    post (LifecycleHoleChoice.trial high low equal β) pass π = 0 := by
  apply ruledOut (fun u => (LifecycleHoleChoice.forecast high low u).predicted)
    LifecycleHoleAttemptModel.returning.predicted equal β pass π
  rcases π 0 with _|(_|_) <;> simp [LifecycleHoleChoice.forecast, LifecycleHoleAttemptModel.attempt,
    LifecycleHoleAttemptModel.returning, LifecycleHoleAscentSupport.pass]

theorem numbers :
    post (runtime β) pass (fun _ => some true) = 16/23 ∧
    post (runtime β) pass (fun _ => some false) = 6/23 ∧
    post (runtime β) pass (fun _ => none) = 1/23 := by
  let g (u : U) := (columns u).p pass
  have h (p : Policy U 1) : weight columns (columns none) equal β pass p = g (p 0) := by
    rcases hp : p 0 with _|(_|_) <;> simp [hp, weight, cellTrial, equal, LifecycleHoleChoice.handed, unit, g]
  have sum : ∑ p, weight columns (columns none) equal β pass p = ∑ u, g u := by
    rw [Finset.sum_congr rfl (fun p _ => h p)]
    exact (Equiv.funUnique (Fin 1) U).sum_comp g
  have v := LifecycleHoleStartRisk.cells .medium
  have a : g (some true) = 4/23 := v.1.1
  have b : g (some false) = 3/46 := v.2.1.1
  have c : g none = 1/92 := v.2.2.1
  rw [Fintype.sum_option, Fintype.sum_bool, a, b, c] at sum
  simp only [runtime, posterior columns (columns none) equal β pass _ fullSupport, sum]
  simp only [h, a, b, c]
  norm_num
