import DarkTower.AIF.Turn

/-!
# Comparing whole policies within a caller's fuel

The recursion spends one unit per policy, in the supplied order. Its sums
use Turn's extendedPolicyWeight. Only a complete comparison on the positive
habit support is identified with Trial.Selects, under the stated conditions
on the total. The partial comparison names all leaders seen so far, without
breaking ties. The bound takes the hole trial's verdict as input.

A zero total can make every move tie under Selects, even one absent from
the list. The scan only names moves actually seen.

The split bound is conditional on SmallestRise and KeepsGain. The War
Machine supplies neither today. Fuel is independent of that bound.
-/

namespace DarkTower.WarMachine.PlanSearch

open DarkTower.AIF PolicyPrecision
open scoped ENNReal Classical
noncomputable section

variable {P U : Type*} [DecidableEq U]

structure Scan (P U : Type*) where
  looked : List P
  left : List P
  sums : U → ENNReal

/-- Each recursive call accounts for a single whole policy. -/
def run (first : P → U) (w : P → ENNReal) : ℕ → List P → Scan P U
  | 0, xs => ⟨[], xs, fun _ => 0⟩
  | _ + 1, [] => ⟨[], [], fun _ => 0⟩
  | n + 1, p :: ps =>
    let r := run first w n ps
    ⟨p :: r.looked, r.left, fun u => (if first p = u then w p else 0) + r.sums u⟩

theorem partition (first : P → U) (w : P → ENNReal) (n : ℕ) (xs : List P) :
    (run first w n xs).looked = xs.take n ∧ (run first w n xs).left = xs.drop n := by
  induction n generalizing xs with
  | zero => simp [run]
  | succ n ih => cases xs <;> simp [run, ih]

theorem sums (first : P → U) (w : P → ENNReal) (n : ℕ) (xs : List P) (u : U) :
    (run first w n xs).sums u =
      ((run first w n xs).looked.map fun p => if first p = u then w p else 0).sum := by
  induction n generalizing xs with
  | zero => simp [run]
  | succ n ih => cases xs <;> simp [run, ih]

theorem bookkeeping (first : P → U) (w : P → ENNReal) (n : ℕ) (xs : List P)
    (hx : xs.Nodup) :
    let r := run first w n xs
    r.looked ++ r.left = xs ∧ r.looked.Nodup ∧ r.left.Nodup ∧
      (∀ a ∈ r.looked, ∀ b ∈ r.left, a ≠ b) ∧
      r.looked.length = min n xs.length ∧ r.left.length = xs.length - n := by
  let r := run first w n xs
  obtain ⟨hl, hr⟩ := partition first w n xs
  have h : r.looked ++ r.left = xs := by rw [hl, hr, List.take_append_drop]
  have hd := List.nodup_append.mp (h.symm ▸ hx : (r.looked ++ r.left).Nodup)
  exact ⟨h, hd.1, hd.2.1, hd.2.2, by rw [hl, List.length_take], by rw [hr, List.length_drop]⟩

theorem complete (first : P → U) (w : P → ENNReal) (n : ℕ) (xs : List P) :
    (run first w n xs).left = [] ↔ xs.length ≤ n := by
  rw [(partition first w n xs).2]
  refine ⟨fun h => ?_, List.drop_eq_nil_of_le⟩
  have := congrArg List.length h
  rw [List.length_drop] at this
  simp at this
  omega

inductive Label
  | complete (fuel looked : ℕ)
  | nothingLookedAt (fuel left : ℕ)
  | bestFoundWithin (fuel looked left : ℕ)
  deriving Repr, DecidableEq

def label (n : ℕ) (r : Scan P U) : Label :=
  if r.left.isEmpty then .complete n r.looked.length
  else if r.looked.isEmpty then .nothingLookedAt n r.left.length
  else .bestFoundWithin n r.looked.length r.left.length

/-- Retain the first occurrence of each leading move. No tie is resolved here. -/
def leaders (first : P → U) (r : Scan P U) : List U :=
  (r.looked.map first).reverse.dedup.reverse.filter fun u => decide (∀ v, r.sums v ≤ r.sums u)

theorem mem_leaders (first : P → U) (r : Scan P U) (u : U) :
    u ∈ leaders first r ↔ u ∈ r.looked.map first ∧ ∀ v, r.sums v ≤ r.sums u := by
  simp [leaders]

theorem ordered (first : P → U) (r : Scan P U) :
    (leaders first r).Sublist (r.looked.map first) ∧ (leaders first r).Nodup := by
  refine ⟨List.filter_sublist.trans ?_, List.filter_sublist.nodup ?_⟩
  · simpa using (List.dedup_sublist (r.looked.map first).reverse).reverse
  · exact List.nodup_reverse.mpr (List.nodup_dedup _)

structure Result (P U : Type*) where
  scan : Scan P U
  label : Label
  ties : List U

variable {T : ℕ}

def search (β : PolicyTemperature) (e : Habit (Policy U T)) (F G : Policy U T → EReal)
    (ht : 0 < T) (n : ℕ) (xs : List (Policy U T)) : Result (Policy U T) U :=
  let first := fun p : Policy U T => p ⟨0, ht⟩
  let r := run first (extendedPolicyWeight β e F G) n xs
  ⟨r, label n r, leaders first r⟩

theorem comparison (β : PolicyTemperature) (e : Habit (Policy U T))
    (F G : Policy U T → EReal) (ht : 0 < T) (n : ℕ) (xs : List (Policy U T)) :
    let r := search β e F G ht n xs
    r.scan.looked = xs.take n ∧ r.scan.left = xs.drop n ∧
    (∀ u, r.scan.sums u =
      (r.scan.looked.map fun p => if p ⟨0, ht⟩ = u then extendedPolicyWeight β e F G p else 0).sum) ∧
    (∀ u, u ∈ r.ties ↔ u ∈ r.scan.looked.map (fun p => p ⟨0, ht⟩) ∧
      ∀ v, r.scan.sums v ≤ r.scan.sums u) ∧
    r.ties.Sublist (r.scan.looked.map fun p => p ⟨0, ht⟩) ∧ r.ties.Nodup := by
  let first := fun p : Policy U T => p ⟨0, ht⟩
  let w := extendedPolicyWeight β e F G
  have h := partition first w n xs
  exact ⟨h.1, h.2, sums first w n xs, mem_leaders first _, ordered first _⟩

theorem labels (β : PolicyTemperature) (e : Habit (Policy U T))
    (F G : Policy U T → EReal) (ht : 0 < T) (n : ℕ) (xs : List (Policy U T)) :
    let r := search β e F G ht n xs
    r.label = if xs.length ≤ n then .complete n xs.length
      else if n = 0 then .nothingLookedAt n xs.length
      else .bestFoundWithin n n (xs.length - n) := by
  simp only [search, label, (partition _ _ n xs).1, (partition _ _ n xs).2,
    List.isEmpty_iff, ← List.length_eq_zero_iff, List.length_take, List.length_drop]
  split_ifs <;> congr <;> omega

theorem noMoves (β : PolicyTemperature) (e : Habit (Policy U T))
    (F G : Policy U T → EReal) (ht : 0 < T) (n : ℕ) (xs : List (Policy U T)) :
    let r := search β e F G ht n xs
    r.scan.looked = [] → r.ties = [] := by
  intro r empty
  change leaders _ r.scan = []
  simp [leaders, empty]

theorem nothingLookedAt (β : PolicyTemperature) (e : Habit (Policy U T))
    (F G : Policy U T → EReal) (ht : 0 < T) (p : Policy U T) (ps : List (Policy U T)) :
    let r := search β e F G ht 0 (p :: ps)
    r.label = .nothingLookedAt 0 (p :: ps).length ∧ r.ties = [] := by
  simp [search, run, label, leaders]

section Agreement

variable [Fintype P] (β : PolicyTemperature) (e : Habit P) (F G : P → EReal)

local notation "w" => extendedPolicyWeight β e F G

/-- Turn's exponent is finite above if neither energy is bottom.
One positive habit with both energies finite suffices for a positive total. -/
theorem total (hf : ∀ p, F p ≠ ⊥) (hg : ∀ p, G p ≠ ⊥)
    (live : ∃ p, 0 < e.weight p ∧ F p ≠ ⊤ ∧ G p ≠ ⊤) :
    (∑ p, w p) ≠ 0 ∧ (∑ p, w p) ≠ ⊤ := by
  have pos := EReal.coe_nonneg.mpr (policyPrecision_pos β).le
  constructor
  · obtain ⟨p, hp, fp, gp⟩ := live
    have mul : (policyPrecision β : EReal) * G p ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨.inl (EReal.coe_ne_bot _), .inl pos,
        .inl (EReal.coe_ne_top _), .inr gp⟩
    have nz : w p ≠ 0 := by
      rw [extendedPolicyWeight, mul_ne_zero_iff]
      exact ⟨(ENNReal.ofReal_pos.mpr hp).ne', mt EReal.exp_eq_zero_iff.mp (by
        rw [sub_eq_add_neg, EReal.add_eq_bot_iff, EReal.neg_eq_bot_iff, EReal.neg_eq_bot_iff]
        exact not_or.mpr ⟨mul, fp⟩)⟩
    exact (lt_of_lt_of_le (pos_of_ne_zero nz)
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p))).ne'
  · apply ENNReal.sum_ne_top.mpr
    intro p _
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply mt EReal.exp_eq_top_iff.mp
    rw [sub_eq_add_neg]
    apply EReal.add_ne_top
    · apply mt EReal.neg_eq_top_iff.mp
      exact (EReal.mul_ne_bot _ _).mpr ⟨.inl (EReal.coe_ne_bot _), .inr (hg p),
        .inl (EReal.coe_ne_top _), .inl pos⟩
    · exact mt EReal.neg_eq_top_iff.mp (hf p)

/-- The list version of sumOnly and indexed, before division. -/
theorem fullSums (first : P → U) (xs : List P) (n : ℕ) (hx : xs.Nodup)
    (support : ∀ p, p ∈ xs ↔ 0 < e.weight p) (done : xs.length ≤ n) (u : U) :
    (run first w n xs).sums u = ∑ p, if first p = u then w p else 0 := by
  rw [sums, (partition first w n xs).1, List.take_of_length_le done, ← List.sum_toFinset _ hx]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  have zero : e.weight p = 0 :=
    le_antisymm (not_lt.mp (mt (support p).mpr (by simpa using hp))) (e.nonneg p)
  simp [extendedPolicyWeight, zero]

/-- With positive total, a maximum cannot be a move unseen in a complete scan. -/
theorem seen (first : P → U) (r : Scan P U)
    (all : ∀ u, r.sums u = ∑ p, if first p = u then w p else 0)
    (nz : (∑ p, w p) ≠ 0) (u : U) (best : ∀ v, r.sums v ≤ r.sums u)
    (exactSum : ∀ v, r.sums v = (r.looked.map fun p => if first p = v then w p else 0).sum) :
    u ∈ r.looked.map first := by
  by_contra absent
  have zero : r.sums u = 0 := by
    rw [exactSum]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact if_neg fun h => absent (List.mem_map.mpr ⟨p, hp, h⟩)
  apply nz
  apply Finset.sum_eq_zero
  intro p _
  have bound := best (first p)
  rw [zero, all] at bound
  have le := Finset.single_le_sum
    (f := fun q => if first q = first p then w q else 0)
    (fun _ _ => zero_le) (Finset.mem_univ p)
  simpa using le_antisymm (le.trans bound) (zero_le)

end Agreement

section Trial

variable {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype U]
  (x : Trial S O U T) (o : ℕ → O) (β : PolicyTemperature) (ht : 0 < T)

local notation "F₀" => fun p => x.freeEnergy o p 0
local notation "G₀" => fun p => x.expectedFreeEnergy o p 0
local notation "weight" => extendedPolicyWeight β x.gen.E F₀ G₀
local notation "first" => fun p : Policy U T => p (Fin.mk 0 ht)

/-- The common denominator is the full total, as in massEq. -/
theorem mass (u : U) :
    x.actionMass o β 0 ht u =
      (∑ p, if p ⟨0, ht⟩ = u then weight p else 0) / ∑ p, weight p := by
  simp only [Trial.actionMass, Trial.policyPosterior, extendedPolicyPosterior,
    div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp

/-- Selects includes all ties. Division preserves and reflects order here
because the total is neither zero nor infinite. -/
theorem agreement (n : ℕ) (xs : List (Policy U T)) (hx : xs.Nodup)
    (support : ∀ p, p ∈ xs ↔ 0 < x.gen.E.weight p)
    (done : (search β x.gen.E F₀ G₀ ht n xs).scan.left = [])
    (nz : (∑ p, weight p) ≠ 0) (finite : (∑ p, weight p) ≠ ⊤) (u : U) :
    u ∈ (search β x.gen.E F₀ G₀ ht n xs).ties ↔ x.Selects o β 0 ht u := by
  have length := (complete first weight n xs).mp done
  have all := fullSums β x.gen.E F₀ G₀ first xs n hx support length
  change u ∈ leaders first (run first weight n xs) ↔ _
  rw [mem_leaders]
  constructor
  · intro h v
    rw [mass, mass, ← all, ← all]
    exact ENNReal.div_le_div_right (h.2 v) _
  · intro h
    have best : ∀ v, (run first weight n xs).sums v ≤ (run first weight n xs).sums u := by
      intro v
      have hv := h v
      rw [mass, mass, ← all, ← all] at hv
      exact le_of_not_gt fun lt => hv.not_gt (ENNReal.div_lt_div_right nz finite lt)
    exact ⟨seen β x.gen.E F₀ G₀ first _ all nz u best (sums first weight n xs), best⟩

end Trial

inductive Bound (P : Type*) where
  | attempt
  | returned (looked left : List P)

/-- Called on exhaustion with plans left. The hole trial supplies the
strict comparison, including false when there is no attempt to offer. -/
def atBound (beatsStop : Bool) (r : Scan P U) : Bound P :=
  if beatsStop then .attempt else .returned r.looked r.left

omit [DecidableEq U] in
theorem boundCases (beatsStop : Bool) (r : Scan P U) :
    atBound beatsStop r = .attempt ∨ atBound beatsStop r = .returned r.looked r.left := by
  cases beatsStop <;> simp [atBound]

omit [DecidableEq U] in
theorem attemptIff (beatsStop : Bool) (r : Scan P U) :
    atBound beatsStop r = .attempt ↔ beatsStop = true := by
  cases beatsStop <;> simp [atBound]

section Splits

variable (before after : ℕ → ℝ) (n : ℕ)

/-- One lower bound on the rise of the carried belief at every accepted split. -/
def SmallestRise (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ i < n, before i + δ ≤ after i

/-- On this branch, without a passing fill, no intervening change loses the gain. -/
def KeepsGain : Prop :=
  ∀ i, i + 1 < n → after i ≤ before (i + 1)

theorem splitBound {δ : ℝ} (start : before 0 ≤ 1) (cap : ∀ i < n, after i ≤ 1)
    (rise : SmallestRise before after n δ) (keep : KeepsGain before after n) :
    n ≤ ⌊(1 - before 0) / δ⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ rise.1]
  have progress (i : ℕ) (hi : i < n) : before 0 + (i + 1 : ℝ) * δ ≤ after i := by
    induction i with
    | zero => simpa using rise.2 0 hi
    | succ i ih =>
      have old := (ih (by omega)).trans (keep i hi)
      push_cast
      linarith [rise.2 (i + 1) hi]
  cases n with
  | zero => simpa using sub_nonneg.mpr start
  | succ i =>
    have h := (progress i (by omega)).trans (cap i (by omega))
    push_cast
    linarith

/-- The arithmetic bound is sharp: equal gains with no intervening change. -/
theorem sharp (b δ : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < δ) :
    let m := ⌊(1 - b) / δ⌋₊
    let a := fun i : ℕ => b + i * δ
    SmallestRise a (fun i => a (i + 1)) m δ ∧ KeepsGain a (fun i => a (i + 1)) m ∧
      ∀ i < m, 0 ≤ a i ∧ a (i + 1) ≤ 1 := by
  intro m a
  refine ⟨⟨hd, fun i _ => by dsimp [a]; push_cast; linarith⟩, fun _ _ => le_rfl, ?_⟩
  intro i hi
  have hm : (m : ℝ) * δ ≤ 1 - b :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hb.2) hd.le))
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hd.le
  dsimp [a]
  exact ⟨add_nonneg hb.1 (by positivity), by linarith⟩

/-- The two equal shares 1/k give this local product gain. -/
def gain (k : ℝ) := 81 / (k + 8)^2 - 1 / k^2

theorem shrinking (k : ℝ) (hk : 1 < k) : 0 < gain k ∧ gain k < 81 / k^2 := by
  have pos : 0 < k := by linarith
  unfold gain
  constructor
  · rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have h : 81 / (k + 8)^2 < 81 / k^2 :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    exact (sub_lt_self _ (by positivity)).trans h

/-- A numerical branch, not a claim of reachability. Space the values of k
so that the intervening changes preserve the gain and the belief stays bounded. -/
theorem noMinimum :
    let a := fun i : ℕ => 1 - 1 / (i + 1 : ℝ)
    let b := fun i : ℕ => a i + gain (9 * (i + 2 : ℝ))
    (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) ∧ (∀ m, KeepsGain a b m) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m, ¬ SmallestRise a b m δ := by
  intro a b
  have upper (i : ℕ) : gain (9 * (i + 2 : ℝ)) < 1 / (i + 2 : ℝ)^2 := by
    calc
      _ < 81 / (9 * (i + 2 : ℝ))^2 := (shrinking _ (by linarith [Nat.cast_nonneg (α := ℝ) i])).2
      _ = _ := by field_simp; ring
  have link (i : ℕ) : b i ≤ a (i + 1) := by
    have h : 1 / (i + 2 : ℝ)^2 ≤ 1 / (i + 1 : ℝ) - 1 / (i + 2 : ℝ) := by
      field_simp
      linarith
    dsimp [a, b]
    push_cast
    rw [show (i : ℝ) + 1 + 1 = i + 2 by ring]
    linarith [upper i]
  refine ⟨fun i => ⟨?_, ?_, (link i).trans ?_⟩, fun _ i _ => link i, ?_⟩
  · exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity))
  · exact lt_add_of_pos_right _ (shrinking _ (by linarith [Nat.cast_nonneg (α := ℝ) i])).1
  · exact sub_le_self _ (by positivity)
  · intro δ hd
    obtain ⟨i, hi⟩ := exists_nat_gt (1 / δ)
    refine ⟨i + 1, fun h => ?_⟩
    have small : 1 / (i + 2 : ℝ)^2 < δ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ hd).mp hi, Nat.cast_nonneg (α := ℝ) i]
    have step := h.2 i (by omega)
    dsimp [b] at step
    linarith [upper i]

/-- Every step rises by a quarter, but every intervening change loses it. -/
theorem lostGain (m : ℕ) (hm : 2 ≤ m) :
    SmallestRise (fun _ => 1/2) (fun _ => 3/4) m (1/4) ∧
      ¬ KeepsGain (fun _ => 1/2) (fun _ => 3/4) m := by
  refine ⟨⟨by norm_num, fun _ _ => by norm_num⟩, fun h => ?_⟩
  have := h 0 (by omega)
  norm_num at this

end Splits

namespace Example

def plan (a b : Bool) : Policy Bool 2 := fun i => if i.val = 0 then a else b

def plans := [plan true true, plan false false, plan false true, plan true false]

def habit : Habit (Policy Bool 2) :=
  ⟨fun p => if p 0 then (if p 1 then 2 else 1) else (if p 1 then 3 else 1),
    by intro p; split_ifs <;> norm_num⟩

def sample (n : ℕ) := search ⟨1, by norm_num⟩ habit (fun _ => 0) (fun _ => 0)
  (by decide) n plans

theorem distinct : plans.Nodup := by decide

theorem samples :
    let showRun := fun n =>
      let r := sample n
      (r.scan.looked, r.scan.left, r.ties, r.label)
    showRun 0 = ([], plans, [], .nothingLookedAt 0 4) ∧
    showRun 2 = (plans.take 2, plans.drop 2, [true], .bestFoundWithin 2 2 2) ∧
    showRun 4 = (plans, [], [false], .complete 4 4) ∧
    showRun 5 = (plans, [], [false], .complete 5 4) := by
  simp [sample, search, run, label, leaders, plans, plan, habit, extendedPolicyWeight,
    Bool.forall_bool]
  norm_num

theorem tie :
    let r := search ⟨1, by norm_num⟩ ⟨fun _ => 1, fun _ => zero_le_one⟩
      (fun _ => 0) (fun _ => 0) (by decide) 4 plans
    r.ties = [true, false] ∧ r.label = .complete 4 4 := by
  simp [search, run, label, leaders, plans, plan, extendedPolicyWeight, Bool.forall_bool]

end Example
end
end DarkTower.WarMachine.PlanSearch
