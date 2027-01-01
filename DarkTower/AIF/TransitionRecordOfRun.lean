import DarkTower.AIF.RationalCheckTransitions
import DarkTower.AIF.TrialRecordOfRun

/-!
# The transition table of an exact stopped run

The exact run producer supplies the real table beside its ordinary record.
The proof uses the same hypotheses as runRecord_valid. It identifies the
record's backward calculation with the trial's smoothed marginals and its
count with softTransitionCountUpTo. No rational representation of an
arbitrary real run is required.
-/

namespace DarkTower.AIF

open PolicyPrecision ExactBeliefTrajectory
open PolicyRollout

variable {nP nS nO nU H : ℕ}

namespace Smoothing

variable (A : Fin nS → Fin nO → ℝ) (B : ℕ → Fin nS → Fin nS → ℝ)
  (d : Fin nS → ℝ) (o : ℕ → Fin nO)

/-- The backward step cancels the predicted prior. The normalizer is
one by the forward-backward identity. -/
theorem backOne_smoothed (t k : ℕ) (f pr : Fin nS → ℝ)
    (hf : ∀ s, f s = fwd A B d o t s / evidence A B d o t)
    (he : evidence A B d o t ≠ 0)
    (hpr : ∀ z, pr z = ∑ s, f s * B t s z) (hp : ∀ z, pr z ≠ 0)
    (hn : evidence A B d o (t + (k+1)) ≠ 0) :
    backOne (B t) f pr (smoothed A B d o (t+1) k) =
      some (smoothed A B d o t (k+1)) := by
  let e := evidence A B d o t
  let last := evidence A B d o (t + (k+1))
  have hnext (z : Fin nS) :
      smoothed A B d o (t+1) k z / pr z =
        e * (A z (o (t+1)) * bwd A B o k (t+1) z) / last := by
    have push : ∑ s, B t s z * fwd A B d o t s = pr z * e := by
      rw [hpr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hf]
      dsimp only [e]
      field_simp
    rw [smoothed, fwd]
    dsimp only
    rw [push, show t+1+k = t+(k+1) by omega]
    dsimp only [last]
    field_simp [hp z]
  let raw := fun s => f s * ∑ z, if pr z = 0 then 0 else
    B t s z * (smoothed A B d o (t+1) k z / pr z)
  have eq : raw = smoothed A B d o t (k+1) := by
    funext s
    dsimp only [raw]
    simp_rw [if_neg (hp _), hnext]
    rw [hf, smoothed, bwd]
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [e, last]
    field_simp
  have total : ∑ s, raw s = 1 := eq ▸ smoothed_sum A B d o t (k+1) hn
  change (if ∑ s, raw s = 0 then none else some fun s => raw s / ∑ j, raw j) = _
  rw [total, if_neg one_ne_zero, eq]
  simp

end Smoothing

namespace Trial

variable (x : Trial (Fin nS) (Fin nO) (Fin nU) H) (o : ℕ → Fin nO)
  (π : Policy (Fin nU) H)

/-- Point observations give the same forward and backward quantities
as the original observation stream. -/
theorem pointSmooth (n t : ℕ) (he : x.evidence o π (t + (n-t)) ≠ 0) :
    x.softSmoothedMassUpTo x.gen.model.A (pointStream o) n π t =
      Smoothing.smoothed x.gen.model.A (fun j => x.gen.model.B (x.actionAt π j))
        x.gen.model.q₀ o t (n-t) := by
  have hb (k j : ℕ) (s : Fin nS) :
      Smoothing.bwd (streamLikelihood x.gen.model.A (pointStream o))
        (fun i => x.gen.model.B (x.actionAt π i)) id k j s =
      Smoothing.bwd x.gen.model.A (fun i => x.gen.model.B (x.actionAt π i)) o k j s := by
    induction k generalizing j s with
    | zero => rfl
    | succ k ih =>
      rw [Smoothing.bwd, Smoothing.bwd]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ih]
      change _ * (softLikelihood x.gen.model.A (pointStream o (j+1)) z * _) = _
      unfold pointStream
      rw [softLikelihood_point]
  have hev :
      Smoothing.evidence (streamLikelihood x.gen.model.A (pointStream o))
        (fun j => x.gen.model.B (x.actionAt π j)) x.gen.model.q₀ id (t+(n-t)) =
      x.evidence o π (t+(n-t)) :=
    Finset.sum_congr rfl fun s _ => x.fwd_pointStream o π _ s
  funext s
  unfold softSmoothedMassUpTo
  rw [if_neg (by rw [hev]; exact he), Smoothing.smoothed, Smoothing.smoothed,
    hev, x.fwd_pointStream, hb]
  rfl

theorem pointBack (hA : ∀ s z, 0 < x.gen.model.A s z)
    (hB : ∀ u s z, 0 < x.gen.model.B u s z) (n t : ℕ) (ht : t < n) :
    let f := (x.beliefUnder o π t).map (·.p)
    let pr := (x.beliefUnder o π t).map fun b =>
      predictedState (x.gen.model.B (x.actionAt π t)) b.p
    (do
      let b ← f
      let d ← pr
      backOne (x.gen.model.B (x.actionAt π t)) b d
        (x.softSmoothedMassUpTo x.gen.model.A (pointStream o) n π (t+1))) =
      some (x.softSmoothedMassUpTo x.gen.model.A (pointStream o) n π t) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (x.beliefUnder_isSome_of_pos o hA π t)
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (x.beliefUnder_isSome_of_pos o hA π n)
  obtain ⟨he, hf⟩ := x.beliefUnder_eq_fwd o π t b hb
  have hn := (x.beliefUnder_eq_fwd o π n b' hb').1.ne'
  dsimp only
  rw [hb, pointSmooth _ _ _ n t (by rwa [show t+(n-t) = n by omega]),
    pointSmooth _ _ _ n (t+1) (by rwa [show t+1+(n-(t+1)) = n by omega])]
  dsimp only [Option.map, Option.bind]
  let k := n-(t+1)
  have hk : n-t = k+1 := by unfold k; omega
  rw [hk]
  apply Smoothing.backOne_smoothed _ _ _ _ t k b.p _ (congrFun hf) he.ne'
  · intro z
    unfold predictedState
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  · intro z
    obtain ⟨s, hs⟩ := exists_pos_of_sum_one b.nonneg b.sum_one
    exact (Finset.sum_pos' (fun s _ => mul_nonneg (hB _ _ _).le (b.nonneg s))
      ⟨s, Finset.mem_univ _, mul_pos (hB _ _ _) hs⟩).ne'
  · rw [show t+(k+1) = n by unfold k; omega]
    exact hn

end Trial

-- Local names for the private walk and its step in the imported prefix reader.
-- These name the existing declarations, without a second recursion.
open Lean in
local macro "prefixWalk" : term =>
  pure (mkIdent (mkPrivateNameCore `DarkTower.AIF.RationalPrefixSmoothing `DarkTower.AIF.walk))

open Lean in
local macro "prefixRewind" : term =>
  pure (mkIdent (mkPrivateNameCore `DarkTower.AIF.RationalPrefixSmoothing `DarkTower.AIF.rewindR))

namespace Concentrations

variable [NeZero nS] [NeZero nO]
  (c : Concentrations (Fin nS) (Fin nO) (Fin nU) H) (β : PolicyTemperature) (hT : 0 < H)
  {hd : Option (HandedDown (Fin nS))}
  (pol : Fin nP ≃ Policy (Fin nU) H) {f : (Fin nS → ℝ) → ℝ} {χ : ℝ}
  (r : StoppedRun (c.trialOf β hT hd) fun p => f p ≤ χ) (out : Fin H → TurnOutput (Fin nU))
  (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)

noncomputable def runTransitions : Transitions nU nS :=
  ⟨c.b, (c.runAfter β hT r ρ η hη).b, η, ρ.b.val⟩

theorem trial_B_pos (u : Fin nU) (s z : Fin nS) :
    0 < (c.trialOf β hT hd).gen.model.B u s z := by
  cases hd <;> exact div_pos (c.b_pos u s z)
    (Finset.sum_pos (fun j _ => c.b_pos u s j) Finset.univ_nonempty)

theorem runRecord_step_at (t : Fin (H+1)) (ht : t.val ≤ r.halt.stop) :
    (c.runRecord β hT pol r out ρ η hη).step t = some (c.runStep β hT pol r out t) :=
  if_pos ht

theorem runRecord_rewind (p : Fin nP) (t : Fin (H+1)) (k : ℕ)
    (ht : t.val + k < r.halt.stop) :
    let x := c.trialOf β hT hd
    let X := c.runRecord β hT pol r out ρ η hη
    prefixRewind (X.suffix t).step p k
      (x.softSmoothedMassUpTo x.gen.model.A (pointStream r.obs) r.halt.stop (pol p) (t.val+k+1)) =
    some (x.softSmoothedMassUpTo x.gen.model.A (pointStream r.obs) r.halt.stop (pol p) (t.val+k)) := by
  have h := r.halt.stop_le
  have hlt : t.val+k < H := by omega
  have hk : k < H := by omega
  dsimp only
  let X := c.runRecord β hT pol r out ρ η hη
  let x := c.trialOf β hT hd
  let y := x.softSmoothedMassUpTo x.gen.model.A (pointStream r.obs) r.halt.stop (pol p)
  change (if h : k < H then (do
    let a ← (X.suffix t).step ⟨k, by omega⟩
    let b ← (X.suffix t).step ⟨k+1, by omega⟩
    backOne (a.B (a.policy p ⟨k,h⟩)) (← a.belief p) (← b.priorUnder p) (y (t.val+k+1)))
    else none) = some (y (t.val+k))
  rw [dif_pos hk]
  simp only [TrialRecord.suffix]
  rw [dif_pos (show t.val+k ≤ H by omega), dif_pos (show t.val+(k+1) ≤ H by omega)]
  rw [c.runRecord_step_at β hT pol r out ρ η hη ⟨t.val+k, by omega⟩ (le_of_lt ht),
    c.runRecord_step_at β hT pol r out ρ η hη ⟨t.val+(k+1), by omega⟩ (by dsimp; omega)]
  obtain ⟨v, act, handed, e⟩ := c.runStep_eq β hT pol r out ⟨t.val+k, by omega⟩
  obtain ⟨v', act', handed', e'⟩ := c.runStep_eq β hT pol r out ⟨t.val+(k+1), by omega⟩
  rw [e, e']
  have hop : x.actionAt (pol p) (t.val+k) = pol p ⟨t.val+k, hlt⟩ :=
    policySeq_lt x.horizon_pos _ _ hlt
  have next := x.pointBack r.obs (pol p) (c.trial_A_pos β hT)
    (c.trial_B_pos β hT) r.halt.stop (t.val+k) ht
  dsimp only at next
  have off : offset t ⟨k,hk⟩ = ⟨t.val+k,hlt⟩ := dif_pos hlt
  change (do
    let b ← (x.beliefUnder r.obs (pol p) (t.val+k)).map (·.p)
    let d ← (x.beliefUnder r.obs (pol p) (t.val+k)).map fun b =>
      predictedState (x.gen.model.B (x.actionAt (pol p) (t.val+k))) b.p
    backOne (x.gen.model.B (pol p (offset t ⟨k,hk⟩))) b d (y (t.val+k+1))) = some (y (t.val+k))
  rw [off, ← hop]
  exact next

theorem runRecord_smoothAt (p : Fin nP) (t : Fin (H+1)) (ht : t.val ≤ r.halt.stop) :
    let x := c.trialOf β hT hd
    (c.runRecord β hT pol r out ρ η hη).smoothAt p t =
      some (x.softSmoothedMassUpTo x.gen.model.A (pointStream r.obs) r.halt.stop (pol p) t.val) := by
  let x := c.trialOf β hT hd
  let X := c.runRecord β hT pol r out ρ η hη
  let y := x.softSmoothedMassUpTo x.gen.model.A (pointStream r.obs) r.halt.stop (pol p)
  let a := c.runStep β hT pol r out X.stop
  have path (k : ℕ) (hk : t.val+k ≤ r.halt.stop) :
      prefixWalk (prefixRewind (X.suffix t).step p) k (y (t.val+k)) = some (y t.val) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (prefixRewind (X.suffix t).step p k (y (t.val+k+1))).bind
        (prefixWalk (prefixRewind (X.suffix t).step p) k) = _
      rw [c.runRecord_rewind β hT pol r out ρ η hη p t k (by omega)]
      exact ih (by omega)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (x.beliefUnder_isSome_of_pos r.obs (c.trial_A_pos β hT) (pol p) r.halt.stop)
  have endBelief : y r.halt.stop = b.p :=
    funext fun s => x.softSmoothedMassUpTo_self r.obs (pol p) _ s hb
  have stop : X.step X.stop = some a :=
    c.runRecord_step_at β hT pol r out ρ η hη _ le_rfl
  have endStep : a.belief p = some b.p := by
    obtain ⟨v, act, handed, e⟩ := c.runStep_eq β hT pol r out X.stop
    unfold a
    rw [e]
    change (x.beliefUnder r.obs (pol p) r.halt.stop).map (·.p) = _
    rw [hb]
    rfl
  have last : (X.suffix t).step ⟨X.stop.val-t.val, by omega⟩ =
      some { a with policy := fun q i => a.policy q (offset t i) } := by
    have hs : t.val+(X.stop.val-t.val) = X.stop.val := Nat.add_sub_of_le ht
    simp only [TrialRecord.suffix, hs, dif_pos (Nat.le_of_lt_succ X.stop.isLt)]
    rw [show (⟨X.stop.val, by omega⟩ : Fin (H+1)) = X.stop from rfl, stop]
    rfl
  change X.smoothAt p t = some (y t.val)
  unfold TrialRecord.smoothAt TrialRecord.prefixPolicy
  rw [if_neg (show ¬ t > X.stop from not_lt.mpr ht), stop, last]
  change (a.belief p).bind (fun (_ : Fin nS → ℝ) =>
    (match a.belief p with
    | none => some (fun _ => 0)
    | some b' => prefixWalk (prefixRewind (X.suffix t).step p) (X.stop.val-t.val) b'
      : Option (Fin nS → ℝ))) = some (y t.val)
  rw [endStep]
  change prefixWalk (prefixRewind (X.suffix t).step p) (X.stop.val-t.val) b.p = _
  rw [← endBelief]
  have equal : t.val+(r.halt.stop-t.val) = r.halt.stop := Nat.add_sub_of_le ht
  have h := path (r.halt.stop-t.val) (by omega)
  rw [equal] at h
  exact h

theorem runRecord_transitionCount (u : Fin nU) (s z : Fin nS) :
    let x := c.trialOf β hT hd
    let X := c.runRecord β hT pol r out ρ η hη
    X.transitionCount (c.runStep β hT pol r out X.stop) u s z =
      x.softTransitionCountUpTo x.gen.model.A x.gen.model.A_nonneg (pointStream r.obs)
        r.halt.stopTemperature r.halt.stop u s z := by
  let x := c.trialOf β hT hd
  let X := c.runRecord β hT pol r out ρ η hη
  let y := fun π => x.softSmoothedMassUpTo x.gen.model.A (pointStream r.obs) r.halt.stop π
  let a := c.runStep β hT pol r out X.stop
  let g := fun t => ∑ π : Policy (Fin nU) H,
    if x.actionAt π t = u then
      x.softPosteriorAt x.gen.model.A x.gen.model.A_nonneg (pointStream r.obs)
        r.halt.stopTemperature r.halt.stop π * (y π (t+1) z * y π t s)
    else 0
  change X.transitionCount a u s z = ∑ t ∈ Finset.range r.halt.stop, g t
  rw [← Fin.sum_univ_eq_sum_range g r.halt.stop]
  unfold TrialRecord.transitionCount
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [g]
  rw [← pol.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : t.val < H := lt_of_lt_of_le t.isLt r.halt.stop_le
  have stopStep : a = x.toStepRecord pol r.obs X.stop r.halt.stopTemperature none none := by
    unfold a
    rw [runStep, dif_neg (show ¬ X.stop.val < r.halt.stop from lt_irrefl _)]
  have act : a.policy p (Fin.castLE (Nat.le_of_lt_succ X.stop.isLt) t) = x.actionAt (pol p) t.val :=
    by
      rw [stopStep]
      change pol p ⟨t.val,h⟩ = _
      exact (policySeq_lt x.horizon_pos (pol p) t.val h).symm
  have post : a.posterior p = x.softPosteriorAt x.gen.model.A x.gen.model.A_nonneg
      (pointStream r.obs) r.halt.stopTemperature r.halt.stop (pol p) := by
    rw [stopStep]
    exact (x.softPosteriorAt_point r.obs _ _ _).symm
  rw [act, post, c.runRecord_smoothAt β hT pol r out ρ η hη p _ (by exact t.isLt),
    c.runRecord_smoothAt β hT pol r out ρ η hη p _ (by exact t.isLt.le)]
  rfl

/-- An exact stopped run passes the real transition check at zero,
with the same assumptions as the ordinary record validity theorem. -/
theorem runRecord_transitionsValid (hout : r.halt.Agrees out) (hE : ∃ π, 0 < c.e.weight π) :
    (c.runRecord β hT pol r out ρ η hη).TransitionsValid (c.runTransitions β hT r ρ η hη) 0 := by
  let X := c.runRecord β hT pol r out ρ η hη
  refine ⟨le_rfl, ?_, ?_, ?_, hη, ρ.b.pos, ρ.b.le_one, c.runStep β hT pol r out X.stop,
    c.runRecord_step_at β hT pol r out ρ η hη _ le_rfl, ?_, ?_⟩
  · intro t
    exact (c.runRecord_runValid β hT pol r out ρ η hη hout hE).step_iff t
  · exact fun u s z => ⟨c.b_pos u s z, (c.runAfter β hT r ρ η hη).b_pos u s z⟩
  · intro t a ha u s z
    obtain ⟨_, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη ha
    obtain ⟨v, act, handed, e⟩ := c.runStep_eq β hT pol r out t
    rw [e]
    cases hd <;> exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  · intro p
    refine ⟨?_, fun _ t ht => ?_⟩
    · rw [runStep, dif_neg (show ¬ X.stop.val < r.halt.stop from lt_irrefl _)]
      change 0 ≤ ((c.trialOf β hT hd).policyPosterior r.obs r.halt.stopTemperature r.halt.stop (pol p)).toReal
      exact ENNReal.toReal_nonneg
    rw [c.runRecord_smoothAt β hT pol r out ρ η hη p t ht]
    rfl
  · intro u s z
    rw [c.runRecord_transitionCount β hT pol r out ρ η hη u s z]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))

theorem runRecord_withTransitions (hout : r.halt.Agrees out) (hE : ∃ π, 0 < c.e.weight π) :
    let X := c.runRecord β hT pol r out ρ η hη
    X.Valid 0 ∧ X.TransitionsValid (c.runTransitions β hT r ρ η hη) 0 :=
  ⟨c.runRecord_valid β hT pol r out ρ η hη hout hE,
   c.runRecord_transitionsValid β hT pol r out ρ η hη hout hE⟩

end Concentrations
end DarkTower.AIF
