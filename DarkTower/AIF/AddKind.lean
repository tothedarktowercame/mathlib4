import DarkTower.AIF.ModalLearning
import DarkTower.AIF.ScaledLikelihood

/-!
# One more kind of outcome that says nothing about the state

Diagram queue DQ1 (`futon2 wm-defproject.clj`), conservativity for kinds.
Joe, 2026-12-13: "kinds themselves could be extensible later too".

`AddKind O On` is the family of outcome types with one more kind, of type
`On`, beside the kinds `O m`. `KindCounts.addFlat` gives that kind counts
`an` for its likelihood, **the same in every state**, and `cn` for its
preference. `restrict` forgets the new kind's outcome.

The trial read from the larger counts reads through the trial read from the
smaller (`ScaledLikelihood.ReadsThrough`). So, against the smaller trial
observing the restricted outcomes:

1. `beliefUnder_addFlat`: the beliefs are the same.
2. `freeEnergy_addFlat`: `F` differs by a constant not mentioning the policy.
3. `expectedFreeEnergy_addFlat`: `G` differs by (steps left) × `flatStep`,
   which mentions neither policy nor belief. `addFlat_totalCorrelation`: the
   correlation between kinds does not grow, because the new kind is
   independent of the state and so of the other kinds.
4. `policyPosterior_addFlat`, `policyPrior_addFlat`: the same.
5. `yields_addFlat`: a turn yields the same temperature and action.

6. `restrictFlat`, `stateEstimate_restrictFlat`: a run with the new kind
   restricts to a run without it, with the same state estimate.
7. `learnTrial_addFlat_a`, `learnTrial_addFlat_c`: the other kinds learn the
   same counts.

This is for `G` on the whole observation. Under the average over kinds
(`Modal.kindAverageG`, the paper's eq. A.3) it fails:
`kindAverageG_addFlat` shows the old average scaled by `M/(M+1)`, so a kind
that says nothing about the state makes the choice less decisive. This bears
on DQ2.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.AIF

open scoped BigOperators
open Modalities
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection

universe u

variable {M : Type*} {O : M → Type u} {On : Type u}

/-- The outcome types with one more kind: `On` at `none`, `O m` at `some m`. -/
def AddKind (O : M → Type u) (On : Type u) : Option M → Type u
  | none => On
  | some m => O m

instance AddKind.instFintype [∀ m, Fintype (O m)] [Fintype On] :
    ∀ m', Fintype (AddKind O On m')
  | none => inferInstanceAs (Fintype On)
  | some m => inferInstanceAs (Fintype (O m))

instance AddKind.instDecidableEq [∀ m, DecidableEq (O m)] [DecidableEq On] :
    ∀ m', DecidableEq (AddKind O On m')
  | none => inferInstanceAs (DecidableEq On)
  | some m => inferInstanceAs (DecidableEq (O m))

instance AddKind.instNonempty [∀ m, Nonempty (O m)] [Nonempty On] :
    ∀ m', Nonempty (AddKind O On m')
  | none => inferInstanceAs (Nonempty On)
  | some m => inferInstanceAs (Nonempty (O m))

/-- Forget the new kind's outcome. -/
def restrict (o' : ∀ m', AddKind O On m') : ∀ m, O m := fun m => o' (some m)

variable {S : Type*} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  [∀ m, Fintype (O m)] [Fintype On]

namespace KindCounts

variable (k : KindCounts S O) (an cn : On → ℝ) (han : ∀ o, 0 < an o) (hcn : ∀ o, 0 < cn o)

/-- **Counts with one more kind whose likelihood counts do not depend on the
state.** -/
def addFlat : KindCounts S (AddKind O On) where
  a := fun m' => match m' with
    | none => fun _ (o : On) => an o
    | some m => k.a m
  a_pos := fun m' => match m' with
    | none => fun _ (o : On) => han o
    | some m => k.a_pos m
  c := fun m' => match m' with
    | none => fun (o : On) => cn o
    | some m => k.c m
  c_pos := fun m' => match m' with
    | none => fun (o : On) => hcn o
    | some m => k.c_pos m

/-- The new kind's likelihood: its counts over their total, in every state. -/
noncomputable def flatMass (o : On) : ℝ := an o / ∑ a, an a

include han in
omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, Fintype (O m)] in
theorem flatMass_pos [Nonempty On] (o : On) : 0 < flatMass an o :=
  div_pos (han o) (Finset.sum_pos (fun a _ => han a) Finset.univ_nonempty)

include han in
omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, Fintype (O m)] in
theorem flatMass_sum [Nonempty On] : ∑ o, flatMass an o = 1 := by
  unfold flatMass
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun a _ => han a) Finset.univ_nonempty).ne'

variable [∀ m, Nonempty (O m)] [Nonempty On]

omit [Fintype S] [DecidableEq S] [DecidableEq M] in
/-- The likelihood of a whole observation with the new kind is the new
kind's mass times the likelihood of the rest. The factor does not depend on
the state. -/
theorem addFlat_joint (s : S) (o' : ∀ m', AddKind O On m') :
    (k.addFlat an cn han hcn).likelihood.joint s o' =
      flatMass an (o' none) * k.likelihood.joint s (restrict o') := by
  unfold Modal.joint prodMass
  rw [Fintype.prod_option]
  rfl

/-! ### One step of `G` with the new kind -/

section Step

variable [∀ m, DecidableEq (O m)] [DecidableEq On]

/-- A sum over observations with the new kind, of a product of a function of
the new kind's outcome and a function of the rest. -/
theorem sum_addKind_mul (f : On → ℝ) (g : (∀ m, O m) → ℝ) :
    ∑ o' : ∀ m', AddKind O On m', f (o' none) * g (restrict o') =
      (∑ a, f a) * ∑ o, g o := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Fintype.sum_equiv (Equiv.piOptionEquivProd (β := AddKind O On)) _
    (fun p : On × (∀ m, O m) => f p.1 * g p.2) (fun _ => rfl)

/-- The new kind's risk at any step: the divergence of its mass from its
preference. -/
noncomputable def flatRisk : ℝ :=
  ∑ a, flatMass an a * Real.log (flatMass an a / flatMass cn a)

/-- The new kind's ambiguity at any step: the entropy of its mass. -/
noncomputable def flatAmbiguity : ℝ := -∑ a, flatMass an a * Real.log (flatMass an a)

/-- The new kind's novelty at any step. -/
noncomputable def flatNovelty : ℝ :=
  ∑ a, flatMass an a * ((1 / an a - 1 / ∑ b, an b) / 2)

variable {q : S → ℝ}

/-- Under any belief, the new kind's predicted outcome is its mass. -/
theorem addFlat_predKind_none (hq1 : ∑ s, q s = 1) (a : On) :
    (k.addFlat an cn han hcn).likelihood.predKind q none a = flatMass an a := by
  show ∑ s, q s * flatMass an a = flatMass an a
  rw [← Finset.sum_mul, hq1, one_mul]

/-- The predicted whole observation with the new kind is the new kind's mass
times the predicted rest. -/
theorem addFlat_predJoint (o' : ∀ m', AddKind O On m') :
    (k.addFlat an cn han hcn).likelihood.predJoint q o' =
      flatMass an (o' none) * k.likelihood.predJoint q (restrict o') := by
  unfold Modal.predJoint
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [k.addFlat_joint an cn han hcn s o']
  ring

/-- **The total correlation does not grow**: the new kind is independent of
the state, so of the other kinds. -/
theorem addFlat_totalCorrelation (hq1 : ∑ s, q s = 1) :
    (k.addFlat an cn han hcn).likelihood.totalCorrelation q =
      k.likelihood.totalCorrelation q := by
  unfold Modal.totalCorrelation
  have hterm : ∀ o' : ∀ m', AddKind O On m',
      (k.addFlat an cn han hcn).likelihood.predJoint q o' *
        Real.log ((k.addFlat an cn han hcn).likelihood.predJoint q o' /
          prodMass (fun m' => (k.addFlat an cn han hcn).likelihood.predKind q m') o') =
      flatMass an (o' none) *
        (k.likelihood.predJoint q (restrict o') *
          Real.log (k.likelihood.predJoint q (restrict o') /
            prodMass (fun m => k.likelihood.predKind q m) (restrict o'))) := by
    intro o'
    have hprod : prodMass (fun m' => (k.addFlat an cn han hcn).likelihood.predKind q m') o' =
        flatMass an (o' none) * prodMass (fun m => k.likelihood.predKind q m) (restrict o') := by
      unfold prodMass
      rw [Fintype.prod_option]
      dsimp only
      rw [k.addFlat_predKind_none an cn han hcn hq1]
      rfl
    rw [k.addFlat_predJoint an cn han hcn o', hprod,
      mul_div_mul_left _ _ (flatMass_pos an han (o' none)).ne']
    ring
  rw [Finset.sum_congr rfl fun o' _ => hterm o']
  exact (sum_addKind_mul (fun a => flatMass an a)
    (fun o => k.likelihood.predJoint q o *
      Real.log (k.likelihood.predJoint q o /
        prodMass (fun m => k.likelihood.predKind q m) o))).trans
    (by rw [flatMass_sum an han, one_mul])

/-- **One step of `G` with the new kind**: the step without it, plus the new
kind's risk and ambiguity, which do not depend on the belief. -/
theorem addFlat_step (hq1 : ∑ s, q s = 1) :
    ∑ m', ((k.addFlat an cn han hcn).likelihood.kindRisk q
          (k.addFlat an cn han hcn).preference m' +
        (k.addFlat an cn han hcn).likelihood.kindAmbiguity q m') +
      (k.addFlat an cn han hcn).likelihood.totalCorrelation q =
    (∑ m, (k.likelihood.kindRisk q k.preference m + k.likelihood.kindAmbiguity q m) +
      k.likelihood.totalCorrelation q) + (flatRisk an cn + flatAmbiguity an) := by
  rw [Fintype.sum_option, k.addFlat_totalCorrelation an cn han hcn hq1]
  have hr : (k.addFlat an cn han hcn).likelihood.kindRisk q
      (k.addFlat an cn han hcn).preference none = flatRisk an cn := by
    unfold Modal.kindRisk flatRisk
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [k.addFlat_predKind_none an cn han hcn hq1]
    rfl
  have ha : (k.addFlat an cn han hcn).likelihood.kindAmbiguity q none = flatAmbiguity an := by
    show ∑ s, q s * -(∑ a, flatMass an a * Real.log (flatMass an a)) = _
    rw [← Finset.sum_mul, hq1, one_mul]
    rfl
  rw [hr, ha]
  have hrest : ∑ m, ((k.addFlat an cn han hcn).likelihood.kindRisk q
          (k.addFlat an cn han hcn).preference (some m) +
        (k.addFlat an cn han hcn).likelihood.kindAmbiguity q (some m)) =
      ∑ m, (k.likelihood.kindRisk q k.preference m + k.likelihood.kindAmbiguity q m) := rfl
  rw [hrest]
  ring

/-- One step of novelty with the new kind: the step without it, plus the new
kind's novelty. -/
theorem addFlat_novelty_step (hq1 : ∑ s, q s = 1) :
    ∑ m', ∑ s, q s * ∑ a, (k.addFlat an cn han hcn).likelihood.A m' s a *
        (k.addFlat an cn han hcn).novelty m' a s =
      ∑ m, ∑ s, q s * ∑ a, k.likelihood.A m s a * k.novelty m a s + flatNovelty an := by
  rw [Fintype.sum_option]
  have hn : ∑ s, q s * ∑ a, (k.addFlat an cn han hcn).likelihood.A none s a *
      (k.addFlat an cn han hcn).novelty none a s = flatNovelty an := by
    show ∑ s, q s * ∑ a, flatMass an a * ((1 / an a - 1 / ∑ b, an b) / 2) = _
    rw [← Finset.sum_mul, hq1, one_mul]
    rfl
  rw [hn]
  have hrest : ∑ m, ∑ s, q s * ∑ a, (k.addFlat an cn han hcn).likelihood.A (some m) s a *
      (k.addFlat an cn han hcn).novelty (some m) a s =
      ∑ m, ∑ s, q s * ∑ a, k.likelihood.A m s a * k.novelty m a s := rfl
  rw [hrest]
  ring

/-- **The contrast under the average over kinds** (`Modal.kindAverageG`,
the paper's eq. A.3). With the new kind, the average is the old average
scaled by `M/(M+1)`, plus a constant. So a kind that says nothing about the
state makes every difference between policies smaller by that factor: the
choice becomes less decisive, as if the temperature had been multiplied by
`(M+1)/M`. Conservativity holds for `G` on the whole observation
(`addFlat_step`) and fails for the average. -/
theorem kindAverageG_addFlat [Nonempty M] (hq1 : ∑ s, q s = 1) :
    (k.addFlat an cn han hcn).likelihood.kindAverageG q (k.addFlat an cn han hcn).preference =
      (Fintype.card M : ℝ) / (Fintype.card M + 1) * k.likelihood.kindAverageG q k.preference +
        (flatRisk an cn + flatAmbiguity an) / (Fintype.card M + 1) := by
  have h := k.addFlat_step an cn han hcn hq1
  rw [k.addFlat_totalCorrelation an cn han hcn hq1] at h
  have hs : ∑ m', ((k.addFlat an cn han hcn).likelihood.kindRisk q
          (k.addFlat an cn han hcn).preference m' +
        (k.addFlat an cn han hcn).likelihood.kindAmbiguity q m') =
      ∑ m, (k.likelihood.kindRisk q k.preference m + k.likelihood.kindAmbiguity q m) +
        (flatRisk an cn + flatAmbiguity an) := by linarith
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hM1 : (Fintype.card M : ℝ) + 1 ≠ 0 := by positivity
  unfold Modal.kindAverageG
  rw [hs, Fintype.card_option]
  push_cast
  field_simp

end Step

section Trial

variable [∀ m, DecidableEq (O m)] [DecidableEq On]
  {U : Type*} {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] {T : ℕ}
  (F : ForwardModel S O₀ U) (E : Habit (Policy U T)) (β : PolicyTemperature) (hT : 0 < T)

/-- **The larger trial reads through the smaller.** -/
theorem readsThrough_addFlat :
    ReadsThrough (k.trial F E β hT) ((k.addFlat an cn han hcn).trial F E β hT)
      restrict (fun o' => flatMass an (o' none)) where
  A := fun s o' => k.addFlat_joint an cn han hcn s o'
  κ_pos := fun o' => flatMass_pos an han (o' none)
  B := rfl
  q₀ := rfl
  E := rfl
  beta := rfl

/-- **(1) The beliefs are the same** with the new kind as without it. -/
theorem beliefUnder_addFlat (o' : ℕ → ∀ m', AddKind O On m') (π : Policy U T) (t : ℕ) :
    ((k.addFlat an cn han hcn).trial F E β hT).beliefUnder o' π t =
      (k.trial F E β hT).beliefUnder (fun τ => restrict (o' τ)) π t :=
  (k.readsThrough_addFlat an cn han hcn F E β hT).beliefUnder_eq o' π t

/-- **(2) `F` differs by a constant that does not mention the policy.** -/
theorem freeEnergy_addFlat (o' : ℕ → ∀ m', AddKind O On m') (π : Policy U T) (t : ℕ) :
    ((k.addFlat an cn han hcn).trial F E β hT).freeEnergy o' π t =
      (k.trial F E β hT).freeEnergy (fun τ => restrict (o' τ)) π t +
        ↑(∑ τ ∈ Finset.range (t + 1), -Real.log (flatMass an (o' τ none))) :=
  (k.readsThrough_addFlat an cn han hcn F E β hT).freeEnergy_eq o' π t

/-- What the new kind adds to `G` at each step left: its risk and ambiguity
less its novelty. It mentions neither the policy nor the belief. -/
noncomputable def flatStep : ℝ := flatRisk an cn + flatAmbiguity an - flatNovelty an

/-- **(3) `G` differs by a constant** that mentions neither the policy nor
the belief: the number of steps left times what the new kind adds at each.
The correlation between kinds does not grow. -/
theorem expectedFreeEnergy_addFlat (o' : ℕ → ∀ m', AddKind O On m') (π : Policy U T) (t : ℕ) :
    ((k.addFlat an cn han hcn).trial F E β hT).expectedFreeEnergy o' π t =
      (k.trial F E β hT).expectedFreeEnergy (fun τ => restrict (o' τ)) π t +
        ↑(((T - t : ℕ) : ℝ) * flatStep an cn) := by
  have hbel := k.beliefUnder_addFlat an cn han hcn F E β hT o' π t
  cases hb : (k.trial F E β hT).beliefUnder (fun τ => restrict (o' τ)) π t with
  | none =>
    rw [hb] at hbel
    simp only [Trial.expectedFreeEnergy, hb, hbel]
    exact (EReal.top_add_coe _).symm
  | some b =>
    rw [hb] at hbel
    by_cases ht : t < T
    · rw [(k.addFlat an cn han hcn).trial_expectedFreeEnergy F E β hT o' π t ht b hbel,
        k.trial_expectedFreeEnergy F E β hT _ π t ht b hb]
      have hq1 : ∀ τ : Fin (T - t), ∑ s, rolloutState (planningModel F b)
          (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy π t)) (τ.val + 1) s = 1 :=
        fun τ => rolloutState_sum _ _ _
      rw [Finset.sum_congr rfl fun τ _ => k.addFlat_step an cn han hcn (hq1 τ),
        Finset.sum_congr rfl fun τ _ => k.addFlat_novelty_step an cn han hcn (hq1 τ),
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, flatStep]
      ring
    · simp only [Trial.expectedFreeEnergy, hb, hbel, dif_neg ht]
      have : T - t = 0 := Nat.sub_eq_zero_of_le (not_lt.mp ht)
      simp [this]

variable [Fintype U]

/-- **(4) The posterior over policies is the same** with the new kind as
without it, at every temperature. -/
theorem policyPosterior_addFlat (o' : ℕ → ∀ m', AddKind O On m') (β' : PolicyTemperature)
    (t : ℕ) (π : Policy U T) :
    ((k.addFlat an cn han hcn).trial F E β hT).policyPosterior o' β' t π =
      (k.trial F E β hT).policyPosterior (fun τ => restrict (o' τ)) β' t π :=
  (k.readsThrough_addFlat an cn han hcn F E β hT).policyPosterior_eq o' β' t _
    (fun π => k.expectedFreeEnergy_addFlat an cn han hcn F E β hT o' π t) π

/-- The prior over policies is the same. -/
theorem policyPrior_addFlat (o' : ℕ → ∀ m', AddKind O On m') (β' : PolicyTemperature)
    (t : ℕ) (π : Policy U T) :
    ((k.addFlat an cn han hcn).trial F E β hT).policyPrior o' β' t π =
      (k.trial F E β hT).policyPrior (fun τ => restrict (o' τ)) β' t π :=
  (k.readsThrough_addFlat an cn han hcn F E β hT).policyPrior_eq o' β' t _
    (fun π => k.expectedFreeEnergy_addFlat an cn han hcn F E β hT o' π t) π

variable [DecidableEq U]

/-- **(5) A turn yields the same temperature and action** with the new kind
as without it. -/
theorem yields_addFlat (o' : ℕ → ∀ m', AddKind O On m') (t : ℕ) (ht : t < T)
    (r : TurnOutput U) :
    ((k.addFlat an cn han hcn).trial F E β hT).Yields o' t ht r ↔
      (k.trial F E β hT).Yields (fun τ => restrict (o' τ)) t ht r :=
  (k.readsThrough_addFlat an cn han hcn F E β hT).yields_iff o' t ht _
    (fun π => k.expectedFreeEnergy_addFlat an cn han hcn F E β hT o' π t) r

/-- **(6) A run with the new kind restricts to a run without it**, with the
same result at every turn. -/
noncomputable def restrictFlat (r' : TrialRun ((k.addFlat an cn han hcn).trial F E β hT)) :
    TrialRun (k.trial F E β hT) :=
  (k.readsThrough_addFlat an cn han hcn F E β hT).restrictRun r'
    (fun t => ((T - t : ℕ) : ℝ) * flatStep an cn)
    (fun t π => k.expectedFreeEnergy_addFlat an cn han hcn F E β hT r'.obs π t)

/-- The restricted run has the same state estimate. -/
theorem stateEstimate_restrictFlat (r' : TrialRun ((k.addFlat an cn han hcn).trial F E β hT))
    (τ : ℕ) (s : S) :
    r'.stateEstimate τ s = (k.restrictFlat an cn han hcn F E β hT r').stateEstimate τ s :=
  (k.readsThrough_addFlat an cn han hcn F E β hT).stateEstimate_restrictRun r' _ _ τ s

/-- **(7) The other kinds learn the same likelihood counts** with the new
kind as without it. -/
theorem learnTrial_addFlat_a (η : ℝ) (hη : 0 ≤ η)
    (r' : TrialRun ((k.addFlat an cn han hcn).trial F E β hT)) (m : M) :
    ((k.addFlat an cn han hcn).learnTrial F E β hT η hη r').a (some m) =
      (k.learnTrial F E β hT η hη (k.restrictFlat an cn han hcn F E β hT r')).a m := by
  funext s o
  show k.a m s o + η * ∑ τ ∈ Finset.range (T + 1),
      (if r'.obs τ (some m) = o then (1 : ℝ) else 0) * r'.stateEstimate τ s =
    k.a m s o + η * ∑ τ ∈ Finset.range (T + 1),
      (if restrict (r'.obs τ) m = o then (1 : ℝ) else 0) *
        (k.restrictFlat an cn han hcn F E β hT r').stateEstimate τ s
  congr 2
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [k.stateEstimate_restrictFlat an cn han hcn F E β hT r' τ s]
  rfl

/-- **(7) The other kinds learn the same preference counts.** -/
theorem learnTrial_addFlat_c (η : ℝ) (hη : 0 ≤ η)
    (r' : TrialRun ((k.addFlat an cn han hcn).trial F E β hT)) (m : M) :
    ((k.addFlat an cn han hcn).learnTrial F E β hT η hη r').c (some m) =
      (k.learnTrial F E β hT η hη (k.restrictFlat an cn han hcn F E β hT r')).c m := rfl

end Trial

end KindCounts

end DarkTower.AIF
