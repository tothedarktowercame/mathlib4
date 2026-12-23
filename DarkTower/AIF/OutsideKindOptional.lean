import DarkTower.AIF.OutsideKind

/-!
# A lower run with an optional outside receipt

The lower carrier has an internal `Option Oe` coordinate. A missing receipt
puts unit mass on `none`; the linked projection sums that mass, but the outside
projection does not read it. Neither `Two` nor the outside likelihood or
preference table gains an outcome. The upper trial and its count learner are
unchanged apart from how the observations are projected from the lower run.
-/

namespace DarkTower.AIF

open scoped BigOperators
open Modalities
open DarkTower.AIF.PolicyRollout DarkTower.AIF.PolicyPrecision DarkTower.AIF.PolicySelection

section Carrier

variable {Oe : Type} [Fintype Oe]

/-- The vector received by the outside kind. No receipt supplies no weight. -/
def optionalOutsideVector : Option (Supplied Oe) → Oe → ℝ
  | none => fun _ => 0
  | some z => z.vec

private def tagged : Option (Supplied Oe) → Option Oe → ℝ
  | none, none => 1
  | some _, none => 0
  | r, some o => optionalOutsideVector r o

private theorem tagged_nonneg (r : Option (Supplied Oe)) (x : Option Oe) : 0 ≤ tagged r x := by
  cases r <;> cases x <;> simp [tagged, optionalOutsideVector, Supplied.nonneg]

private theorem tagged_sum (r : Option (Supplied Oe)) : ∑ x, tagged r x = 1 := by
  rw [Fintype.sum_option]
  cases r with
  | none => simp [tagged, optionalOutsideVector]
  | some z => simp [tagged, optionalOutsideVector, z.sum_one]

private def priorVector (b : Belief Oe) : Supplied Oe := ⟨b.p, b.nonneg, b.sum_one⟩

end Carrier

section Wrapper

variable {S₁ Oe : Type} [Fintype S₁] [Fintype Oe]

/-- A lower run with at most one outside receipt, on an internal tagged carrier. -/
noncomputable def Level.withOutsideOptional (lower : Level S₁) (e₀ : Belief Oe) : Level (S₁ × Option Oe) where
  State := lower.State
  prior := fun c =>
    ⟨fun sx => (lower.prior c).p sx.1 * tagged (some (priorVector e₀)) sx.2,
      fun sx => mul_nonneg ((lower.prior c).nonneg _) (tagged_nonneg _ _),
      by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, (lower.prior c).sum_one, tagged_sum,
        one_mul]⟩
  Run := fun c h => lower.Run c h.dropOutside × Option (Supplied Oe)
  estimate := fun r sx => lower.estimate r.1 sx.1 * tagged r.2 sx.2
  estimate_nonneg := fun r sx => mul_nonneg (lower.estimate_nonneg r.1 _) (tagged_nonneg _ _)
  steps := fun r => lower.steps r.1
  totalSteps := fun r => lower.totalSteps r.1
  next := fun r => lower.next r.1

theorem Level.withOutsideOptional_totalSteps (lower : Level S₁) (e₀ : Belief Oe)
    {c : (lower.withOutsideOptional e₀).State} {h : HandedDown (S₁ × Option Oe)}
    (r : (lower.withOutsideOptional e₀).Run c h) :
    (lower.withOutsideOptional e₀).totalSteps r = lower.totalSteps r.1 := rfl

end Wrapper

section Join

variable {S₁ O₂ Oe S₂ : Type} [Fintype S₁] [Fintype O₂] [Fintype Oe] [DecidableEq O₂]
  [DecidableEq Oe]

/-- What each of the two kinds receives from an estimate over the lower state
and the outside part. -/
def outsideUpOptional (L : Link O₂ S₁) (X : S₁ × Option Oe → ℝ) : (m : Bool) → Two O₂ Oe m → ℝ
  | true => fun (o : O₂) => L.ascend (fun s => ∑ x, X (s, x)) o
  | false => fun (o : Oe) => ∑ s, X (s, some o)

omit [DecidableEq O₂] [DecidableEq Oe] in
theorem outsideUpOptional_nonneg (L : Link O₂ S₁) {X : S₁ × Option Oe → ℝ} (hX : ∀ sx, 0 ≤ X sx) :
    ∀ (m : Bool) (o : Two O₂ Oe m), 0 ≤ outsideUpOptional L X m o
  | true, o => L.ascend_nonneg _ (fun s => Finset.sum_nonneg fun x _ => hX (s, x)) o
  | false, o => Finset.sum_nonneg fun s _ => hX (s, some o)

/-- **The join for a linked kind and an outside kind.** -/
noncomputable def outsideJoinOptional (L : Link O₂ S₁) :
    Join (∀ m, Two O₂ Oe m) (S₁ × Option Oe) S₂ (Σ m, Two O₂ Oe m) where
  descend := fun P q sx =>
    L.descend (fun o : O₂ => marginal (Sf := Two O₂ Oe) P true o) sx.1 * ∑ s, q (s, sx.2)
  descend_nonneg := fun P q hP hq sx =>
    mul_nonneg (L.descend_nonneg _ (fun o => marginal_nonneg hP true o) _)
      (Finset.sum_nonneg fun s _ => hq (s, sx.2))
  descend_sum := fun P q hP hq => by
    have h0 : ∑ o : O₂, marginal (Sf := Two O₂ Oe) P true o = 1 :=
      (marginal_sum (Sf := Two O₂ Oe) P true).trans hP
    have h1 : ∑ s, L.descend (fun o : O₂ => marginal (Sf := Two O₂ Oe) P true o) s = 1 := by
      rw [L.descend_sum]; exact h0
    have h2 : ∑ x : Option Oe, ∑ s, q (s, x) = 1 := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hq
    rw [Fintype.sum_prod_type]
    show ∑ x, ∑ y, L.descend (fun o : O₂ => marginal (Sf := Two O₂ Oe) P true o) x *
      ∑ s, q (s, y) = 1
    rw [← Finset.sum_mul_sum, h1, h2, one_mul]
  up := fun X ω => outsideUpOptional L X ω.1 ω.2
  kernel := fun A s ω => marginal (A s) ω.1 ω.2
  kernel_nonneg := fun _ hA s ω => marginal_nonneg (hA s) ω.1 ω.2

omit [Fintype O₂] [DecidableEq O₂] [DecidableEq Oe] in
/-- The linked arm is unchanged for both receipt cases. It needs no
normalization of the lower estimate. -/
theorem up_linked_optional (L : Link O₂ S₁) (lower : Level S₁) (e₀ : Belief Oe)
    {c : (lower.withOutsideOptional e₀).State} {h : HandedDown (S₁ × Option Oe)}
    (r : (lower.withOutsideOptional e₀).Run c h) (o : O₂) :
    outsideUpOptional L ((lower.withOutsideOptional e₀).estimate r) true o =
      L.ascend (lower.estimate r.1) o := by
  change L.ascend (fun s => ∑ x, lower.estimate r.1 s * tagged r.2 x) o = _
  congr 1
  funext s
  rw [← Finset.mul_sum, tagged_sum, mul_one]

omit [Fintype O₂] [DecidableEq O₂] [DecidableEq Oe] in
/-- The outside arm is multiplied by the total lower mass; only the supplied
case needs normalization to identify it with the supplied vector. -/
theorem up_outside_optional (L : Link O₂ S₁) (lower : Level S₁) (e₀ : Belief Oe)
    {c : (lower.withOutsideOptional e₀).State} {h : HandedDown (S₁ × Option Oe)}
    (r : (lower.withOutsideOptional e₀).Run c h) (o : Oe) :
    outsideUpOptional L ((lower.withOutsideOptional e₀).estimate r) false o =
      (∑ s, lower.estimate r.1 s) * optionalOutsideVector r.2 o := by
  change ∑ s, lower.estimate r.1 s * tagged r.2 (some o) = _
  rw [Finset.sum_mul]
  cases r.2 <;> rfl

omit [Fintype O₂] [DecidableEq O₂] [DecidableEq Oe] in
theorem up_outside_optional_none (L : Link O₂ S₁) (lower : Level S₁) (e₀ : Belief Oe)
    {c : (lower.withOutsideOptional e₀).State} {h : HandedDown (S₁ × Option Oe)}
    (r : (lower.withOutsideOptional e₀).Run c h) (hr : r.2 = none) (o : Oe) :
    outsideUpOptional L ((lower.withOutsideOptional e₀).estimate r) false o = 0 := by
  rw [up_outside_optional, hr]
  exact mul_zero _

omit [Fintype O₂] [DecidableEq O₂] [DecidableEq Oe] in
theorem up_outside_optional_some (L : Link O₂ S₁) (lower : Level S₁) (e₀ : Belief Oe)
    {c : (lower.withOutsideOptional e₀).State} {h : HandedDown (S₁ × Option Oe)}
    (r : (lower.withOutsideOptional e₀).Run c h) {z : Supplied Oe} (hr : r.2 = some z)
    (h1 : ∑ s, lower.estimate r.1 s = 1) (o : Oe) :
    outsideUpOptional L ((lower.withOutsideOptional e₀).estimate r) false o = z.vec o := by
  rw [up_outside_optional, hr, h1, one_mul]
  rfl

/-- Direct observation input from an unwrapped lower estimate and a separate
receipt. This does not construct or read an internal tagged estimate. -/
def directOutsideUp (L : Link O₂ S₁) (x : S₁ → ℝ) (r : Option (Supplied Oe)) :
    (m : Bool) → Two O₂ Oe m → ℝ
  | true => L.ascend x
  | false => fun o => (∑ s, x s) * optionalOutsideVector r o

/-- On an absent receipt the upper likelihood reads only the linked factor. -/
theorem softLikelihood_outsideOptional_none (L : Link O₂ S₁) (A : S₂ → (∀ m, Two O₂ Oe m) → ℝ)
    (X : S₁ × Option Oe → ℝ) (h : ∀ o : Oe, outsideUpOptional L X false o = 0) (s : S₂) :
    softLikelihood ((outsideJoinOptional L).kernel A) ((outsideJoinOptional (S₂ := S₂) L).up X) s =
      softLikelihood (fun z (o : O₂) => marginal (Sf := Two O₂ Oe) (A z) true o)
        (outsideUpOptional L X true) s := by
  unfold softLikelihood
  rw [Fintype.prod_sigma, Fintype.prod_bool]
  change (∏ o : Two O₂ Oe true, marginal (A s) true o ^ outsideUpOptional L X true o) *
    (∏ o : Two O₂ Oe false, marginal (A s) false o ^ outsideUpOptional L X false o) = _
  have hz (o : Two O₂ Oe false) : outsideUpOptional L X false o = 0 := h o
  simp only [hz, Real.rpow_zero, Finset.prod_const_one, mul_one]
  rfl

omit [Fintype O₂] [DecidableEq O₂] [DecidableEq Oe] in
/-- Plant: inserting the missing receipt's zero vector in the *old* joint
carrier erases the linked input as well. -/
theorem naive_linked_zero (L : Link O₂ S₁) (x : S₁ → ℝ) (o : O₂) :
    outsideUp (Oe := Oe) L (fun se => x se.1 * optionalOutsideVector none se.2) true o = 0 := by
  change L.ascend (fun s => ∑ e : Oe, x s * optionalOutsideVector none e) o = 0
  simp [Link.ascend, optionalOutsideVector]

end Join

section Upper

variable {S₁ O₂ Oe S₂ U₂ : Type} [Fintype S₁] [Fintype O₂] [Fintype Oe] [DecidableEq O₂]
  [DecidableEq Oe] [Nonempty O₂] [Nonempty Oe] [Fintype S₂] [DecidableEq S₂] [Fintype U₂]
  [DecidableEq U₂] {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] {T₂ : ℕ}
  (L : Link O₂ S₁) (F : ForwardModel S₂ O₀ U₂) (E : Habit (Policy U₂ T₂))
  (β : PolicyTemperature) (hT : 0 < T₂) (η : ℝ) (hη : 0 ≤ η) (ρ : KindForgetRates Bool)

/-- Upper smoothing with the input projected from the optional carrier. -/
noncomputable def outsideOptionalEstimate (x : Trial S₂ (∀ m, Two O₂ Oe m) U₂ T₂)
    (βn : PolicyTemperature) (n : ℕ) (X : ℕ → S₁ × Option Oe → ℝ) : ℕ → S₂ → ℝ :=
  x.softStateEstimateUpTo ((outsideJoinOptional L).kernel x.gen.model.A)
    ((outsideJoinOptional L).kernel_nonneg _ x.gen.model.A_nonneg)
    (fun t => (outsideJoinOptional (S₂ := S₂) L).up (X t)) βn n

/-- Per-kind counts over a linked kind and an optional outside receipt. -/
noncomputable def StoppingUpper.ofKindCountsOutsideOptional :
    StoppingUpper S₂ (∀ m, Two O₂ Oe m) U₂ (S₁ × Option Oe) (Σ m, Two O₂ Oe m) T₂ where
  State := KindCounts S₂ (Two O₂ Oe)
  trial := fun k => k.trial F E β hT
  join := outsideJoinOptional L
  learn := fun k h βn n X hX =>
    (k.forget ρ).learn n η hη (fun τ m o => outsideUpOptional L (X τ) m o)
      (fun τ m o => outsideUpOptional_nonneg L (hX τ) m o)
      (outsideOptionalEstimate L ((k.trial F E β hT).withInitial h.first.p h.first.nonneg
        h.first.sum_one) βn n X)
      (fun _ _ => Trial.softStateEstimateUpTo_nonneg _ _ _ _ _ _ _ _)

omit [DecidableEq U₂] in
/-- The upper likelihood count update in terms of receipt vectors and the
upper smoothing that the same learner uses. -/
theorem StoppingUpper.ofKindCountsOutsideOptional_learn_a (k : KindCounts S₂ (Two O₂ Oe))
    (h : HandedDown S₂) (βn : PolicyTemperature) (n : ℕ) (X : ℕ → S₁ × Option Oe → ℝ)
    (hX : ∀ t sx, 0 ≤ X t sx) (m : Bool) (s : S₂) (o : Two O₂ Oe m) :
    ((StoppingUpper.ofKindCountsOutsideOptional L F E β hT η hη ρ).learn k h βn n X hX).a m s o =
      (ρ.a m).val * k.a m s o + η * ∑ τ ∈ Finset.range (n + 1), outsideUpOptional L (X τ) m o *
        outsideOptionalEstimate L ((k.trial F E β hT).withInitial h.first.p h.first.nonneg
          h.first.sum_one) βn n X τ s := rfl

omit [DecidableEq U₂] in
/-- The upper preference count update reads the same receipt vectors. -/
theorem StoppingUpper.ofKindCountsOutsideOptional_learn_c (k : KindCounts S₂ (Two O₂ Oe))
    (h : HandedDown S₂) (βn : PolicyTemperature) (n : ℕ) (X : ℕ → S₁ × Option Oe → ℝ)
    (hX : ∀ t sx, 0 ≤ X t sx) (m : Bool) (o : Two O₂ Oe m) :
    ((StoppingUpper.ofKindCountsOutsideOptional L F E β hT η hη ρ).learn k h βn n X hX).c m o =
      (ρ.c m).val * k.c m o + η * ∑ τ ∈ Finset.range (n + 1), outsideUpOptional L (X τ) m o := rfl

/-- **The pair as a level**: a lower level with an outside source, under
per-kind counts over the linked kind and the outside kind, with a stopping
test on the upper trial. -/
noncomputable def Level.stackOutsideOptional (lower : Level S₁) (e₀ : Belief Oe)
    (test : (S₂ → ℝ) → Prop) : Level S₂ :=
  (lower.withOutsideOptional e₀).stackStopping (StoppingUpper.ofKindCountsOutsideOptional L F E β hT η hη ρ) test

theorem Level.stackOutsideOptional_totalSteps_le (lower : Level S₁) (e₀ : Belief Oe)
    (test : (S₂ → ℝ) → Prop) (B : ℕ)
    (hB : ∀ {c h} (r : lower.Run c h), lower.totalSteps r ≤ B)
    {c : (Level.stackOutsideOptional L F E β hT η hη ρ lower e₀ test).State} {h : HandedDown S₂}
    (r : (Level.stackOutsideOptional L F E β hT η hη ρ lower e₀ test).Run c h) :
    (Level.stackOutsideOptional L F E β hT η hη ρ lower e₀ test).totalSteps r ≤ (T₂ + 1) * B :=
  Level.stackStopping_totalSteps_le (lower := lower.withOutsideOptional e₀)
    (StoppingUpper.ofKindCountsOutsideOptional L F E β hT η hη ρ) test B (fun r' => hB r'.1) r

end Upper

section Run

variable {S₁ O₂ Oe S₂ U₂ : Type} [Fintype S₁] [Fintype O₂] [Fintype Oe] [DecidableEq O₂]
  [DecidableEq Oe] [Fintype S₂] [DecidableEq S₂] [Fintype U₂] [DecidableEq U₂] {T₂ : ℕ}
  (L : Link O₂ S₁) (lower : Level S₁) (e₀ : Belief Oe) {test : (S₂ → ℝ) → Prop}
  {c : lower.State} {x : Trial S₂ (∀ m, Two O₂ Oe m) U₂ T₂}
  (R : StoppedDeepRunOver (lower.withOutsideOptional e₀) (outsideJoinOptional L) x c test)

/-- What the actual stopped run reads, computed directly from the original
lower run and the separate receipt at each step. There is no tagged carrier
in this computation. Past the stop the input is zero, as for `passedTo`. -/
noncomputable def directOutsideRunInput (t : ℕ) (w : Σ m, Two O₂ Oe m) : ℝ :=
  if ht : t ≤ R.halt.stop then
    directOutsideUp L (lower.estimate (R.run t ht).1) (R.run t ht).2 w.1 w.2
  else 0

/-- The learning stream of the stock stopped stack equals the direct input
stream, including at every lower run with no outside receipt. -/
theorem outsideOptional_passedTo_eq_direct :
    (fun t => (outsideJoinOptional (S₂ := S₂) L).up (R.passedTo t)) =
      directOutsideRunInput L lower e₀ R := by
  funext t w
  rcases w with ⟨m, o⟩
  change outsideUpOptional L (R.passedTo t) m o = _
  by_cases ht : t ≤ R.halt.stop
  · unfold StoppedDeepRunOver.passedTo directOutsideRunInput
    simp only [Nat.lt_succ_of_le ht, if_true, dif_pos ht, R.ascended t ht]
    cases m
    · exact up_outside_optional L lower e₀ (R.run t ht) o
    · exact up_linked_optional L lower e₀ (R.run t ht) o
  · unfold StoppedDeepRunOver.passedTo directOutsideRunInput
    simp only [dif_neg ht, if_neg (fun hp => ht (Nat.le_of_lt_succ hp))]
    cases m <;> simp [outsideUpOptional, Link.ascend]

/-- (c) The two outside terms in the learner's update sums at an unreceived
step. Forgetting is separate and there is no lower normalization premise. -/
theorem outsideOptional_summands_none (t : ℕ) (ht : t ≤ R.halt.stop)
    (hnone : (R.run t ht).2 = (none : Option (Supplied Oe))) (s : S₂) (o : Oe) :
    (outsideUpOptional L (R.passedTo t) false o *
      outsideOptionalEstimate L x R.halt.stopTemperature R.halt.stop R.passedTo t s = 0) ∧
    outsideUpOptional L (R.passedTo t) false o = 0 := by
  have hz : outsideUpOptional L (R.passedTo t) false o = 0 := by
    unfold StoppedDeepRunOver.passedTo
    simp only [Nat.lt_succ_of_le ht, if_true, R.ascended t ht]
    exact up_outside_optional_none L lower e₀ (R.run t ht) hnone o
  exact ⟨by rw [hz, zero_mul], hz⟩

/-- (e) The linked A/C increments are exactly those obtained by applying the
link directly to the same original lower run. The upper trial and its
stop/temperature are held fixed, and its smoothing is recomputed from the
direct stream (with other receipts unchanged). This applies in particular at
a `none` step, without any assumption about the receipt at that step. -/
theorem outsideOptional_linked_summands_eq_direct (η : ℝ) (t : ℕ) (ht : t ≤ R.halt.stop)
    (s : S₂) (o : O₂) :
    let q := x.softStateEstimateUpTo ((outsideJoinOptional L).kernel x.gen.model.A)
      ((outsideJoinOptional L).kernel_nonneg _ x.gen.model.A_nonneg)
      (directOutsideRunInput L lower e₀ R)
      R.halt.stopTemperature R.halt.stop t s
    (η * (outsideUpOptional L (R.passedTo t) true o *
        outsideOptionalEstimate L x R.halt.stopTemperature R.halt.stop R.passedTo t s) =
      η * (L.ascend (lower.estimate (R.run t ht).1) o * q)) ∧
    η * outsideUpOptional L (R.passedTo t) true o = η * L.ascend (lower.estimate (R.run t ht).1) o := by
  have hu := outsideOptional_passedTo_eq_direct L lower e₀ R
  have hl : outsideUpOptional L (R.passedTo t) true o = L.ascend (lower.estimate (R.run t ht).1) o := by
    unfold StoppedDeepRunOver.passedTo
    simp only [Nat.lt_succ_of_le ht, if_true, R.ascended t ht]
    exact up_linked_optional L lower e₀ (R.run t ht) o
  dsimp only
  rw [outsideOptionalEstimate, hu, hl]
  exact ⟨rfl, rfl⟩

end Run

section Continue

variable {S₁ O₂ Oe S₂ U₂ : Type} [Fintype S₁] [Fintype O₂] [Fintype Oe] [DecidableEq O₂]
  [DecidableEq Oe] [Nonempty O₂] [Nonempty Oe] [Fintype S₂] [DecidableEq S₂] [Fintype U₂]
  [DecidableEq U₂] {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] {T₂ : ℕ}
  (L : Link O₂ S₁) (F : ForwardModel S₂ O₀ U₂) (E : Habit (Policy U₂ T₂))
  (β : PolicyTemperature) (hT : 0 < T₂) (η : ℝ) (hη : 0 ≤ η) (ρ : KindForgetRates Bool)
  (lower : Level S₁) (e₀ : Belief Oe) (test : (S₂ → ℝ) → Prop)
  {k : KindCounts S₂ (Two O₂ Oe)} {c : lower.State} {h : HandedDown S₂}

local notation "V" => StoppingUpper.ofKindCountsOutsideOptional L F E β hT η hη ρ
local notation "LV" => Level.stackOutsideOptional L F E β hT η hη ρ lower e₀ test

/-- (d) The real continuation preserves outside A/C when every lower run
through the stop supplied nothing and those two forgetting rates equal 1. -/
theorem outsideOptional_unchanged_all_none (R : (LV).Run (k, c) h)
    (hnone : ∀ t (ht : t ≤ R.halt.stop), (R.run t ht).2 = (none : Option (Supplied Oe)))
    (ha : (ρ.a false).val = 1) (hc : (ρ.c false).val = 1) (s : S₂) (o : Oe) :
    ((LV).next R).1.a false s o = k.a false s o ∧ ((LV).next R).1.c false o = k.c false o := by
  have hterm (t : ℕ) (ht : t ∈ Finset.range (R.halt.stop + 1)) :=
    outsideOptional_summands_none L lower e₀ R t
      (Nat.le_of_lt_succ (Finset.mem_range.mp ht)) (hnone t _) s o
  constructor
  · change ((V).learn k h R.halt.stopTemperature R.halt.stop R.passedTo R.passedTo_nonneg).a _ _ _ = _
    rw [StoppingUpper.ofKindCountsOutsideOptional_learn_a, ha, one_mul]
    calc
      _ = k.a false s o + η * 0 := congrArg (fun z => k.a false s o + η * z)
        (Finset.sum_eq_zero (fun t ht => (hterm t ht).1))
      _ = _ := by rw [mul_zero, add_zero]
  · change ((V).learn k h R.halt.stopTemperature R.halt.stop R.passedTo R.passedTo_nonneg).c _ _ = _
    rw [StoppingUpper.ofKindCountsOutsideOptional_learn_c, hc, one_mul]
    calc
      _ = k.c false o + η * 0 := congrArg (fun z => k.c false o + η * z)
        (Finset.sum_eq_zero (fun t ht => (hterm t ht).2))
      _ = _ := by rw [mul_zero, add_zero]

end Continue

section Plant

private def unitLink : Link PUnit PUnit := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩

private def unitBelief : Belief PUnit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private def unitLower : Level PUnit where
  State := PUnit
  prior := fun _ => unitBelief
  Run := fun _ _ => PUnit
  estimate := fun _ _ => 1
  estimate_nonneg := fun _ _ => zero_le_one
  steps := fun _ => 1
  totalSteps := fun _ => 1
  next := fun _ => PUnit.unit

private noncomputable def unitNoOutside :
    (unitLower.withOutsideOptional unitBelief).Run PUnit.unit
      ⟨(unitLower.withOutsideOptional unitBelief).prior PUnit.unit⟩ := (PUnit.unit, none)

/-- With the same unit lower estimate, the old zero-factor plant gives linked
0, while the optional wrapper gives linked 1 and outside 0. -/
theorem outsideOptional_plant :
    outsideUp (Oe := PUnit) unitLink (fun se => 1 * optionalOutsideVector none se.2) true PUnit.unit = 0 ∧
    outsideUpOptional unitLink ((unitLower.withOutsideOptional unitBelief).estimate unitNoOutside)
      true PUnit.unit = 1 ∧
    outsideUpOptional unitLink ((unitLower.withOutsideOptional unitBelief).estimate unitNoOutside)
      false PUnit.unit = 0 := by
  refine ⟨naive_linked_zero unitLink (fun _ => 1) _, ?_, ?_⟩
  · rw [up_linked_optional]
    simp [Link.ascend, unitLink, unitLower]
  · exact up_outside_optional_none unitLink unitLower unitBelief unitNoOutside rfl _

end Plant

#print axioms up_linked_optional
#print axioms up_outside_optional_none
#print axioms up_outside_optional_some
#print axioms outsideOptional_summands_none
#print axioms outsideOptional_unchanged_all_none
#print axioms outsideOptional_linked_summands_eq_direct
#print axioms outsideOptional_plant

end DarkTower.AIF
