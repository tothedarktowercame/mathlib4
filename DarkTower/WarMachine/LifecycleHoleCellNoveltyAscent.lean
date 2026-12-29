import DarkTower.WarMachine.LifecycleHoleCellNovelty
import DarkTower.WarMachine.LifecycleHoleAscentNothing

/-!
Equal forecasts and totals tie at turn zero. With positive counts and a
supported policy, the empty initial message and the checked cell give the
cell trial's final posterior. The last estimate keeps the policy weight on
its unit and concentrates the cell marginal on the reading. No stopped
joined run or lower carry is constructed.
-/
namespace DarkTower.WarMachine.LifecycleHoleCellNoveltyAscent
open DarkTower.AIF PolicyPrecision PolicyRollout ExactBeliefTrajectory
open LifecycleHoleCellNovelty
open LifecycleHoleChoice (O U high low equal)
open LifecycleHoleCandidates (Handed)
open LifecycleHoleCandidates.Examples (Index)
open LifecycleHoleAscent (point holeUp pointUp)
open LifecycleHoleAscentSupport (cellTrial pass)
open LifecycleHoleAscentNothing (stream)
noncomputable section
local instance : Nonempty O := ⟨pass⟩

variable (a : U → O → ℝ) (ha : ∀ u o, 0 < a u o) (q : Belief O) (E : Handed Index) (β : PolicyTemperature)
local notation "T₀" => learnTrial a ha q E β
local notation "C₀" => cellTrial (forecast a ha) q E β
local notation "b₀" => bel a ha q E β

theorem tie (u v : U) (same : (forecast a ha u).p = (forecast a ha v).p)
    (h : ∑ z, a u z = ∑ z, a v z) :
    (T₀).gFrom b₀ (fun _ => u) 0 = (T₀).gFrom b₀ (fun _ => v) 0 := by
  rw [exactG, exactG]
  simp only [score, LifecycleHoleCellNovelty.risk, same, h]

theorem selected (u v : U) (same : (forecast a ha u).p = (forecast a ha v).p)
    (h : ∑ z, a u z = ∑ z, a v z) (best : ∀ i, score a ha u ≤ score a ha i) :
    let t := learnTrial a ha q equal β
    let pick := t.SelectsFrom (bel a ha q equal β) (fun _ _ => 0) β 0 Nat.one_pos
    pick u ∧ pick v := by
  have eq : score a ha u = score a ha v := by simp only [score, LifecycleHoleCellNovelty.risk, same, h]
  exact ⟨choose a ha q β u best, choose a ha q β v (eq ▸ best)⟩
theorem control (u v : U) (same : (forecast a ha u).p = (forecast a ha v).p)
    (h : ∑ z, a u z ≠ ∑ z, a v z) :
    (T₀).gFrom b₀ (fun _ => u) 0 ≠ (T₀).gFrom b₀ (fun _ => v) 0 :=
  h.lt_or_gt.elim (fun lt => (countLaw a ha q E β u v same lt).ne)
    (fun lt => (countLaw a ha q E β v u same.symm lt).ne')

variable (o : O) (π : Policy U 1)
def belief := (T₀).softBeliefUnder (T₀).gen.model.A (T₀).gen.model.A_nonneg (stream o)
def free := (T₀).softFreeEnergy (T₀).gen.model.A (T₀).gen.model.A_nonneg (stream o)
def post := ((T₀).posteriorFrom (belief a ha q E β o) (free a ha q E β o) β 1 π).toReal

theorem positive (u : U) (z : O) : 0 < (forecast a ha u).p z :=
  div_pos (ha u z) (Finset.sum_pos (fun i _ => ha u i) Finset.univ_nonempty)

theorem read : (∃ b, belief a ha q E β o π 1 = some b) ∧
    free a ha q E β o π 1 = ↑(-Real.log ((forecast a ha (π 0)).p o)) := by
  let t := T₀
  have ev : softEvidence t.gen.model.A (stream o 0) t.gen.model.q₀ = 1 := by
    simp [softEvidence, stream, softLikelihood, t.gen.model.q₀_sum]
  have h : (belief a ha q E β o π 0).map (·.p) = some t.gen.model.q₀ := by
    rw [belief, Trial.softBeliefUnder, softBayes_p, predictedState_noTransition]
    rw [softUpdate, show softEvidence (T₀).gen.model.A (stream o 0) (initialBeliefAsBelief (T₀).gen.model).p = 1 from ev]
    simp [initialBeliefAsBelief, stream, softLikelihood, t]
  obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp h
  have h1 : softEvidence t.gen.model.A (stream o 1)
      (predictedState (t.gen.model.B (t.actionAt π 0)) b.p) = (forecast a ha (π 0)).p o := by
    rw [softEvidence, Fintype.sum_prod_type]
    simp [t, learnTrial, cellTrial, stream, softLikelihood_point, predictedState, Trial.actionAt,
      policySeq, ← Finset.mul_sum, b.sum_one]
  have live : belief a ha q E β o π 1 ≠ none := by
    rw [Ne, ← Option.map_eq_none_iff (f := fun b : Belief (U × O) => b.p), belief,
      t.softBeliefUnder_succ _ _ _ _ _ hb, softBayes_p, softUpdate, h1, if_neg (positive a ha _ _).ne']
    simp
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp live
  refine ⟨⟨d, hd⟩, ?_⟩
  rw [free, Trial.softFreeEnergy, t.softStepFreeEnergy_succ _ _ _ _ _ hb hd,
    Trial.softFreeEnergy, t.softStepFreeEnergy_zero _ _ _ _ hb, predictedState_noTransition, h1]
  rw [show softEvidence t.gen.model.A (stream o 0) (initialBeliefAsBelief t.gen.model).p = 1 from ev]
  simp

theorem posterior : post a ha q E β o π = LifecycleHoleAscentNothing.post C₀ o π := by
  have F : (fun p => free a ha q E β o p 1) = fun p => LifecycleHoleAscentNothing.free C₀ o p 1 :=
    funext fun p => (read a ha q E β o p).2.trans
      (LifecycleHoleAscentNothing.read _ q E β o p (positive a ha _ _)).2.symm
  have G : (fun p => (T₀).gFrom (belief a ha q E β o) p 1) =
      fun p => (C₀).gFrom (LifecycleHoleAscentNothing.bel C₀ o) p 1 := by
    funext p
    obtain ⟨_, h⟩ := (read a ha q E β o p).1
    obtain ⟨_, k, _⟩ := (LifecycleHoleAscentNothing.read _ q E β o p (positive a ha _ _)).1
    simp [Trial.gFrom, h, k]
  unfold post LifecycleHoleAscentNothing.post Trial.posteriorFrom
  rw [F, G]
  rfl
theorem total (he : ∃ p, 0 < (T₀).gen.E.weight p) : ∑ p, post a ha q E β o p = 1 := by
  simp only [posterior]
  exact LifecycleHoleAscentNothing.total _ _ _ _ _ (positive a ha) he

def estimate := (T₀).softStateEstimate (T₀).gen.model.A (T₀).gen.model.A_nonneg (stream o) 1

theorem mass (s : U × O) : (T₀).softSmoothedMass (T₀).gen.model.A (stream o) π 1 s =
    point (π 0, o) s := by
  let A := Trial.streamLikelihood (T₀).gen.model.A (stream o)
  let B := fun n => (T₀).gen.model.B ((T₀).actionAt π n)
  let d := (T₀).gen.model.q₀
  have fw (z) : Smoothing.fwd A B d id 1 z =
      if z = (π 0, o) then (forecast a ha (π 0)).p o else 0 := by
    have h : ∑ i, d i = 1 := (T₀).gen.model.q₀_sum
    have hz (i) : A i 0 = 1 := by simp [A, Trial.streamLikelihood, stream, softLikelihood]
    have ho : A z 1 = if o = z.2 then 1 else 0 := by
      simp [A, Trial.streamLikelihood, stream, softLikelihood_point, learnTrial, cellTrial]
    by_cases h' : z.2 = o <;> simp [Smoothing.fwd, hz, ho, B, learnTrial, Trial.actionAt,
      policySeq, ← Finset.mul_sum, h, Prod.ext_iff, h', Ne.symm]
  have ev : Smoothing.evidence A B d id 1 = (forecast a ha (π 0)).p o := by
    simp [Smoothing.evidence, fw]
  change (if Smoothing.evidence A B d id 1 = 0 then 0 else Smoothing.smoothed A B d id 1 0 s) = _
  by_cases hs : s = (π 0, o) <;> simp [Smoothing.smoothed_zero, ev, fw, point, (positive a ha _ _).ne', hs]

theorem joint (v : U) (z : O) :
    estimate a ha q E β o (v, z) = post a ha q E β o (fun _ => v) * point o z := by
  change (∑ p, post a ha q E β o p * (T₀).softSmoothedMass (T₀).gen.model.A (stream o) p 1 (v, z)) = _
  simp only [mass]
  rw [Finset.sum_eq_single_of_mem (fun _ => v) (Finset.mem_univ _)]
  · simp [point]
  · intro p _ hp
    have ne : v ≠ p 0 := fun h => hp (funext fun i => by fin_cases i; exact h.symm)
    simp [point, ne]

theorem unitMarginal (v : U) : ∑ z, estimate a ha q E β o (v, z) = post a ha q E β o (fun _ => v) := by
  simp [joint, point]

theorem cellMarginal (he : ∃ p, 0 < (T₀).gen.E.weight p) :
    (fun z => ∑ v, estimate a ha q E β o (v, z)) = point o := by
  funext z
  simp only [joint, ← Finset.sum_mul]
  have h := total a ha q E β o he
  rw [← (Equiv.funUnique (Fin 1) U).symm.sum_comp] at h
  change (∑ i, post a ha q E β o (fun _ => i)) = 1 at h
  rw [h, one_mul]

theorem up {V : Type} [DecidableEq V] (s w : Finset V) (he : ∃ p, 0 < (T₀).gen.E.weight p) :
    holeUp s w (fun z => ∑ v, estimate a ha q E β o (v, z)) = point (LifecycleHoleAscent.dest s w o) := by
  rw [cellMarginal a ha q E β o he, pointUp]

theorem numbers :
    let c := LifecycleHoleStartRisk.counts high low
    let p := post (fun u z => c.a.conc z u) (fun u z => c.a.pos z u) (LifecycleHoleAscentNothing.columns none) equal β pass
    p (fun _ => some true) = 16/23 ∧ p (fun _ => some false) = 6/23 ∧ p (fun _ => none) = 1/23 := by
  dsimp only
  simp only [posterior]
  exact LifecycleHoleAscentNothing.numbers β
