import DarkTower.WarMachine.LifecycleHoleStartHand
import DarkTower.WarMachine.LifecycleHoleNoVerdict
import DarkTower.AIF.SituatedBuildJoin
import DarkTower.AIF.TrialRecordOfRun
/-!
A passing witness adds the dispatched want to the start in the message up.
Every other cell and a return report the start. This is claude-67's reading,
not a ruling by Joe. We check the row effects and the final hard estimate
when the posterior has unit mass. No StoppedReadingDeepRunWithHabit witness
for the hole trial or lower carry is constructed here.
-/
namespace DarkTower.WarMachine.LifecycleHoleAscent
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyPrecision
open LifecycleHoleEnaction
open LifecycleHoleChoice (O trial forecast)
open LifecycleHoleCandidates (Handed Pinned)
open LifecycleHoleCandidates.Examples (Index post)
open LifecycleHoleAttemptModel (Claim attempt returning)
open LifecycleTurn (CostBucket HoleObservation)
open LifecyclePlanBoundary (Mission startOf credited creditedRows supports creditRule)
open ExactBeliefTrajectory (observationProbability predictedState)
noncomputable section
variable {V B : Type} [Fintype V] [DecidableEq V]
def point {S : Type} [DecidableEq S] (s x : S) : ℝ := if x = s then 1 else 0
def dest (s w : Finset V) (o : O) := if o.1 = some .passingWitness then s ∪ w else s
def holeUp (s w : Finset V) (q : O → ℝ) (v : Finset V) := ∑ o, q o * point (dest s w o) v
def returnUp (s : Finset V) := holeUp s ∅
theorem laws (s w : Finset V) {q : O → ℝ} (h : ∀ o, 0 ≤ q o) (hs : ∑ o, q o = 1) :
    (∀ v, 0 ≤ holeUp s w q v) ∧ ∑ v, holeUp s w q v = 1 := by
  refine ⟨fun v => Finset.sum_nonneg fun o _ => mul_nonneg (h o) (ite_nonneg zero_le_one le_rfl), ?_⟩
  unfold holeUp
  rw [Finset.sum_comm]
  simp [point, hs]
omit [Fintype V] in
theorem already (s w : Finset V) (hw : w ⊆ s) {q : O → ℝ} (hs : ∑ o, q o = 1) :
    holeUp s w q = point s := by
  funext v
  simp [holeUp, dest, Finset.union_eq_left.mpr hw, ← Finset.sum_mul, hs]
omit [Fintype V] in theorem returnPoint (s : Finset V) {q : O → ℝ} (hs : ∑ o, q o = 1) : returnUp s q = point s :=
  already _ _ (Finset.empty_subset _) hs
omit [Fintype V] in
theorem pointUp (s w : Finset V) (o : O) : holeUp s w (point o) = point (dest s w o) := by
  funext v
  simp only [holeUp, point, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]
def holeJoin (s w : Finset V) (leak : ℝ) (h : 0 < leak) :
    Join (SituatedOpenOutcome V I J) O (SituatedBuildState V I J X) (Finset V) :=
  let own := LifecycleHoleStartHand.ownStart (X := SituatedOpenOutcome V I J) (S := SituatedBuildState V I J X)
  let plan := situatedJoin (V := V) (I := I) (J := J) (X := X) leak h
  ⟨own.descend, own.descend_nonneg, own.descend_sum, holeUp s w, plan.kernel, plan.kernel_nonneg⟩
theorem joinLaws (s w : Finset V) (leak : ℝ) (h : 0 < leak) :
    let j := holeJoin (I := I) (J := J) (X := X) s w leak h
    j.descend = (LifecycleHoleStartHand.ownStart (S := SituatedBuildState V I J X)).descend ∧
    j.kernel = (situatedJoin leak h).kernel := ⟨rfl, rfl⟩
variable {p : Pinned Index} {a b : Claim} {E : Handed Index} {β : PolicyTemperature}
  {e : Enaction} {o : HoleObservation}
theorem seenUp (m : Mission V B) (ok : EnactionOK p a b E β e) (seen : e.seen = some o)
    (ready : ∀ r, LifecycleWriteBack.FillWrite e.before r e.after → r.hole.id = o.holeId → credited {m with rows := e.after.1} (LifecycleHoleContext.fill r))
    (old : ∀ u ∈ e.before.1, LifecycleHoleContext.Filled u →
      credited {m with rows := e.before.1} u ∧ credited {m with rows := e.after.1} u) :
    holeUp (start m e.before) (m.wantOf o.holeId) (point (some o.value, o.cost)) =
      point (start m e.after) := by
  rw [pointUp]
  by_cases h : o.value = .passingWitness
  · obtain ⟨_, r, _, _, _, _, id, _, write⟩ := identity ok seen
    rw [(moves m (write h) r (ready r (write h) id.symm) old).1, id]
    simp [dest, h]
  · rw [no_start m ok (by intro x hx; rw [seen] at hx; cases hx; exact h)]
    simp [dest, h]
theorem returnedUp (m : Mission V B) (ok : EnactionOK p a b E β e) (seen : e.seen = none)
    {q : O → ℝ} (hs : ∑ o, q o = 1) : returnUp (start m e.before) q = point (start m e.after) := by
  rw [no_start m ok (by simp [seen])]
  exact returnPoint _ hs
theorem noVerdictUp (m : Mission V B) {d : LifecycleHoleNoVerdict.Record} {k : CostBucket}
    (ok : LifecycleHoleNoVerdict.NoVerdictOK p a b E β d k) {id : String} (_up : d.up = .noVerdict id k) :
    holeUp (start m d.before) (m.wantOf id) (point (none, k)) = point (start m d.after) := by
  rw [(LifecycleHoleNoVerdict.unchanged m ok).2.1, pointUp]
  simp [dest]
/-- With all policies ruled out the posterior sums to zero, not one. -/
theorem last (r : TrialRun (trial a b E β)) :
    r.stateEstimate 1 = point (r.obs 1) ↔ ∑ π, r.finalPosterior π = 1 := by
  let t := trial a b E β
  have eq : r.stateEstimate 1 = fun x => (∑ π, r.finalPosterior π) * point (r.obs 1) x := by
    funext x
    change (∑ π, r.finalPosterior π * t.softSmoothedMass t.gen.model.A (pointStream r.obs) π 1 x) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π _
    cases h : t.beliefUnder r.obs π 1 with
    | none =>
      rw [r.finalPosterior_eq, Trial.policyPosterior, extendedPolicyPosterior_top t.betaPrior t.gen.E (fun u => t.freeEnergy r.obs u 1) _ π
        (t.freeEnergy_of_beliefUnder_none r.obs π 1 h)]
      simp
    | some b =>
      rw [← t.softSmoothedMassUpTo_last, t.softSmoothedMassUpTo_self r.obs π 1 x h]
      have off (y : O) (hy : y ≠ r.obs 1) : b.p y = 0 := by
        rw [(t.beliefUnder_eq_fwd r.obs π 1 b h).2]
        simp [Trial.fwd, Smoothing.fwd, t, trial, Ne.symm hy]
      by_cases hx : x = r.obs 1
      · subst x
        have hsum := b.sum_one
        rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (fun y _ => off y)] at hsum
        simp [point, hsum]
      · simp [point, hx, off x hx]
  rw [eq]
  exact ⟨fun h => by simpa [point] using congrFun h (r.obs 1), fun h => by simp [h]⟩
theorem impossible (r : TrialRun (trial a b E β)) (h : r.obs 1 = (some .passingWitness, .medium)) :
    r.stateEstimate 1 ≠ point (r.obs 1) := by
  rw [ne_eq, last]
  have zero (π) : r.finalPosterior π = 0 := by
    let t := trial a b E β
    have lost : t.beliefUnder r.obs π 1 = none := by
      cases hb : t.beliefUnder r.obs π 0 with
      | none => exact t.beliefUnder_none_succ r.obs π 0 hb
      | some q =>
        rw [t.beliefUnder_succ r.obs π 0 hb, bayesUpdate_eq_none_iff, h]
        cases t.actionAt π 0 with
        | none => simp [observationProbability, predictedState, t, trial, forecast, returning]
        | some u => cases u <;> simp [observationProbability, predictedState, t, trial, forecast, attempt]
    rw [r.finalPosterior_eq, Trial.policyPosterior, extendedPolicyPosterior_top t.betaPrior t.gen.E
      (fun u => t.freeEnergy r.obs u 1) _ π (t.freeEnergy_of_beliefUnder_none r.obs π 1 lost)]
    simp
  simp [zero]
open LifecycleHoleEnaction.Examples (nineStep obs filled accepted)
open LifecycleHoleContext.Example (statedFacts wants)
def apparatus (k : String) : Mission (Fin 3) Bool :=
  ⟨⟨"apparatus", none, [], false, true⟩, post k, statedFacts, wants⟩
open LifecycleHoleContext LifecycleHoleContextTable LifecycleHoleRows.Apparatus in
theorem nineStart (k : String) : start (apparatus k) (nineStep k obs (filled k)).before = {0} := by
  ext v
  simp [LifecycleHoleEnaction.start, startOf, held, creditedRows, apparatus, nineStep, post, table, statedFacts,
    Filled, fill, wants, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]
open LifecycleHoleContext LifecycleHoleContextTable LifecycleHoleRows.Apparatus in
theorem nine (k : String) (cost : CostBucket) :
    holeUp {0} ({1} : Finset (Fin 3)) (point (some .passingWitness, cost)) = point {0, 1} ∧
    holeUp {0} ({1} : Finset (Fin 3)) (point (some .recordedMismatch, cost)) = point {0} ∧
    start (apparatus k) (nineStep k obs (filled k)).after = {0, 1} ∧
    start (apparatus k) (nineStep k {obs with value := .recordedMismatch} (post k)).after = {0} := by
  have pass := seenUp (apparatus k) (accepted k) (o := obs) rfl
    (by
      intro r w id
      have mem : r ∈ (post k) := by obtain ⟨_,_,_,pre,tail,eq,_,_⟩ := w.1; change post k = _ at eq; rw [eq]; simp
      have eq : r = a9 k := by
        simp [post,table,a1,a2,a3,a4,a5,a6,a7,a8,a9,raw,fill] at mem
        rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [obs,LifecycleTurn.Examples.obs] at id
        simp [a9]
      rw [eq]
      apply creditRule
      · simp [Filled,fill,a9]
      · simp [supports,apparatus,nineStep,filled,post,table,a1,a2,a3,a4,a5,a6,a7,a8,a9,raw,fill,Filled])
    (by
      intro u hu h
      simp [nineStep,post,table,a1,a2,a3,a4,a5,a6,a7,a8,a9,raw,fill] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Filled] at h
      simp [Filled])
  rw [nineStart, pointUp] at pass
  have eq := congrFun pass (start (apparatus k) (nineStep k obs (filled k)).after)
  refine ⟨by rw [pointUp]; rfl, by rw [pointUp]; rfl, ?_, nineStart k⟩
  simpa [point, dest, obs, LifecycleTurn.Examples.obs, apparatus, wants] using eq
def mixed (k : CostBucket) (o : O) :=
  (point (some .passingWitness, k) o + point (some .recordedMismatch, k) o) / 2
omit [Fintype V] in
theorem splitMessage (s w : Finset V) (hw : ¬ w ⊆ s) (k : CostBucket) :
    holeUp s w (mixed k) (s ∪ w) = 1/2 ∧ holeUp s w (mixed k) s = 1/2 := by
  have ne : s ∪ w ≠ s := fun h => hw (Finset.union_eq_left.mp h)
  have eq (v : Finset V) : holeUp s w (mixed k) v = (point (s ∪ w) v + point s v) / 2 := by
    simp only [holeUp, mixed, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [← holeUp, ← holeUp, pointUp, pointUp]
    simp [dest]
  simp [eq, point, ne, Ne.symm ne]
