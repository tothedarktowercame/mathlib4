import DarkTower.AIF.CascadeOfSquares
import DarkTower.AIF.LikelihoodPrecision

/-!
# Two joinings into one corner: how the feeders are related, and how what they say is counted

Diagram queue DQ8 (`futon2 wm-defproject.clj`); design agreed with claude-11
(whistle r31, 2026-12-13). `CascadeOfSquares` has the two degenerate cases of
two joinings into one corner, `Juxtaposed` and `Identified`, and the count
between them. This module names how the two feeders are related, sets a
multiset beside the set as the corner's container, and states what counting
twice means for evidence.

## The relation between two feeders

For joinings `j`, `k` among the joinings `js`:

* **In sequence** (`InSequence`): a chain of arrows leads from the source of
  one to the source of the other. One feeder is upstream of the other.
* **Parallel** (`Parallel`): neither source reaches the other, and no corner
  element is supplied by both.
* **A choice** (`Choice`): some corner element is supplied by both; for that
  element either suffices.

`inSequence_or_parallel_or_choice`: the three cover every pair.
`Parallel.not_inSequence`, `Parallel.not_choice`: parallel excludes the other
two. Nothing here excludes a pair that is both in sequence and a choice, so
this is not a division into three exclusive cases.

* `covered_erase`: **a joining whose supply another covers can be removed**:
  if every element `k` supplies is also supplied by `j` at the same corner,
  the cascade without `k` still has every corner element supplied.
  `acyclic_erase`: it still has no chain of arrows leading back. Whether it
  is still in one piece is not claimed; it can fail.
* `not_choice_of_disjoint_yields`: under the hypotheses of
  `juxtaposed_of_disjoint_yields` (the three squares fitted, both joinings
  well formed and agreeing with the fit by equality, and the two sources
  yielding disjoint sets of particulars), the pair is not a choice.

## Set or multiset

`suppliedMulti` keeps what two joinings supply as a multiset. Its size is
always the sum of the two (`card_suppliedMulti`), its underlying set is
`supplied` (`toFinset_suppliedMulti`), and an element counts twice exactly on
the overlap (`count_suppliedMulti_eq_two_iff`). The set counts each element
once.

## What counting twice means for evidence

Take two sources that report on the same state through the same likelihood
`A`, as two kinds of outcome (`twoSources`), and suppose both report the same
outcome `o`.

* `twoSources_joint_same`: the likelihood of the two reports is `A(o|s)²`:
  the likelihood is multiplied in twice.
* `temper_two`, `twoSources_eq_partition_mul_temper`: that is the likelihood
  of one source at precision 2 (`Modal.temper`) times its normaliser
  `Z(s) = Σ_o A(o|s)²`.
* `twoSources_proportional_iff`: the two are proportional for every outcome,
  with one constant for every state, **exactly when `Z` is the same in every
  state**. Then two agreeing sources give the same belief as one source at
  precision 2 (a factor that is the same in every state does not change the
  update, `exactBeliefUpdate_scaled`). Otherwise the beliefs can differ. For
  one observed outcome a weaker condition is enough (`Z` the same on the
  states that give that outcome positive probability); that is not stated.

## Declared

* **Counting twice is right only if the two sources are independent given
  the state.** `twoSources` is a `Modal`, whose kinds are independent given
  the state by definition. Two feeders that copy one upstream source are not
  independent, and counting them twice counts one report twice. The Lean
  does not decide which holds for a given pair of feeders; that is a
  judgement about the sources. `InSequence` is a sign that it may not hold.
* No source in the literature is claimed for reading agreeing sources as a
  likelihood precision. Parr et al. 2022 (B.13–B.15) give precision as an
  exponent on `A`, not as a number of observations.
* In learning, each kind adds its count to its own table
  (`ModalLearning.KindCounts.learn`). Two sources add two counts to one
  table only if they are made to share it, which is a tying of parameters
  and is not stated.
* Nothing relates the multiset of corner elements to the likelihood
  statements by a theorem. The relation is the reading: an element supplied
  twice is a datum reported twice.
-/

namespace DarkTower.AIF.CascadeOfSquares

open DarkTower.WarMachine
open DarkTower.WarMachine.ThreeHalvesBlend
open DarkTower.AIF

/-! ## The relation between two feeders -/

namespace Joining

/-- One feeder is upstream of the other. -/
def InSequence (js : Finset Joining) (j k : Joining) : Prop :=
  Reach (arrow js) j.src k.src ∨ Reach (arrow js) k.src j.src

/-- Neither feeder is upstream of the other, and nothing is supplied by both. -/
def Parallel (js : Finset Joining) (j k : Joining) : Prop :=
  ¬ InSequence js j k ∧ j.Juxtaposed k

/-- Some corner element is supplied by both. -/
def Choice (j k : Joining) : Prop := (j.overlap k).Nonempty

/-- **The three relations cover every pair.** -/
theorem inSequence_or_parallel_or_choice (js : Finset Joining) (j k : Joining) :
    InSequence js j k ∨ Parallel js j k ∨ Choice j k := by
  by_cases hs : InSequence js j k
  · exact Or.inl hs
  · by_cases hj : j.Juxtaposed k
    · exact Or.inr (Or.inl ⟨hs, hj⟩)
    · right; right
      unfold Choice
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h => hj ((juxtaposed_iff_overlap_empty j k).mpr h)

theorem Parallel.not_inSequence {js : Finset Joining} {j k : Joining} (h : Parallel js j k) :
    ¬ InSequence js j k := h.1

theorem Parallel.not_choice {js : Finset Joining} {j k : Joining} (h : Parallel js j k) :
    ¬ Choice j k := by
  unfold Choice
  rw [Finset.not_nonempty_iff_eq_empty]
  exact (juxtaposed_iff_overlap_empty j k).mp h.2

end Joining

theorem reach_mono {α : Type*} {r r' : α → α → Prop} (h : ∀ a b, r a b → r' a b) {a b : α}
    (hab : Reach r a b) : Reach r' a b := by
  induction hab with
  | single hr => exact Reach.single (h _ _ hr)
  | tail _ hr ih => exact Reach.tail ih (h _ _ hr)

/-- Removing a joining leaves no chain of arrows leading back. -/
theorem acyclic_erase {js : Finset Joining} (hac : acyclicDescent (arrow js)) (k : Joining) :
    acyclicDescent (arrow (js.erase k)) := by
  intro x hx
  refine hac x (reach_mono ?_ hx)
  rintro a b ⟨j, hj, h1, h2⟩
  exact ⟨j, Finset.mem_of_mem_erase hj, h1, h2⟩

/-- **A joining whose supply another covers can be removed**: every corner
element is still supplied. -/
theorem covered_erase {V : Type*} [DecidableEq V] {n : Nat} {occ : Nat → Occurrence V}
    {js : Finset Joining} {sit : FromSituation} {j k : Joining} (hj : j ∈ js) (hne : j ≠ k)
    (htgt : j.tgt = k.tgt) (hcor : j.corner = k.corner) (hsub : k.image ⊆ j.image)
    (hcov : ∀ i < n, ∀ c : Corner, ∀ y ∈ ((occ i).square.object (cornerRole c)).elems,
      y ∈ sit i c ∨ ∃ j' ∈ js, j'.tgt = i ∧ j'.corner = c ∧ ∃ p ∈ j'.map.rel, p.2 = y) :
    ∀ i < n, ∀ c : Corner, ∀ y ∈ ((occ i).square.object (cornerRole c)).elems,
      y ∈ sit i c ∨ ∃ j' ∈ js.erase k, j'.tgt = i ∧ j'.corner = c ∧
        ∃ p ∈ j'.map.rel, p.2 = y := by
  intro i hi c y hy
  rcases hcov i hi c y hy with h0 | ⟨j', hj', ht, hc, p, hp, hpy⟩
  · exact Or.inl h0
  · right
    by_cases hk : j' = k
    · subst hk
      have hyk : y ∈ j'.image := Finset.mem_image.mpr ⟨p, hp, hpy⟩
      obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp (hsub hyk)
      exact ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, htgt.trans ht, hcor.trans hc, q, hq, hqy⟩
    · exact ⟨j', Finset.mem_erase.mpr ⟨hk, hj'⟩, ht, hc, p, hp, hpy⟩

/-- Under the hypotheses of `juxtaposed_of_disjoint_yields`, two joinings into
one corner are not a choice. -/
theorem not_choice_of_disjoint_yields {V : Type*} [DecidableEq V] (occ : Nat → Occurrence V)
    (j k : Joining)
    (hjw : j.WellFormed fun i => (occ i).square) (hkw : k.WellFormed fun i => (occ i).square)
    (htgt : j.tgt = k.tgt) (hcor : j.corner = k.corner)
    (hjs : (occ j.src).Fitted) (hks : (occ k.src).Fitted) (ht : (occ j.tgt).Fitted)
    (hja : j.Agrees occ Eq) (hka : k.Agrees occ Eq)
    (hd : Disjoint ((occ j.src).holds .B) ((occ k.src).holds .B)) :
    ¬ j.Choice k := by
  unfold Joining.Choice
  rw [Finset.not_nonempty_iff_eq_empty]
  exact (Joining.juxtaposed_iff_overlap_empty j k).mp
    (juxtaposed_of_disjoint_yields occ j k hjw hkw htgt hcor hjs hks ht hja hka hd)

/-! ## Set or multiset -/

namespace Joining

/-- What two joinings supply, kept once per source. -/
def suppliedMulti (j k : Joining) : Multiset Nat := j.image.val + k.image.val

theorem card_suppliedMulti (j k : Joining) :
    Multiset.card (j.suppliedMulti k) = j.image.card + k.image.card := by
  unfold suppliedMulti
  rw [Multiset.card_add]; rfl

theorem toFinset_suppliedMulti (j k : Joining) :
    (j.suppliedMulti k).toFinset = j.supplied k := by
  unfold suppliedMulti supplied
  rw [Multiset.toFinset_add, Finset.val_toFinset, Finset.val_toFinset]

/-- **An element counts twice exactly on the overlap.** -/
theorem count_suppliedMulti_eq_two_iff (j k : Joining) (y : Nat) :
    (j.suppliedMulti k).count y = 2 ↔ y ∈ j.overlap k := by
  unfold suppliedMulti overlap
  rw [Multiset.count_add, Multiset.count_eq_of_nodup j.image.nodup,
    Multiset.count_eq_of_nodup k.image.nodup, Finset.mem_inter]
  simp only [Finset.mem_val]
  by_cases h1 : y ∈ j.image <;> by_cases h2 : y ∈ k.image <;> simp [h1, h2]

end Joining

end DarkTower.AIF.CascadeOfSquares

/-! ## What counting twice means for evidence -/

namespace DarkTower.AIF.TwoSources

open scoped BigOperators
open DarkTower.AIF Modalities

variable {S O : Type*} [Fintype O]

/-- Two sources reporting on the state through the same likelihood, as two
kinds of outcome. Being a `Modal`, they are independent given the state. -/
def twoSources (A : S → O → ℝ) (hA : ∀ s o, 0 ≤ A s o) (hsum : ∀ s, ∑ o, A s o = 1) :
    Modal S (fun _ : Bool => O) :=
  ⟨fun _ => A, fun _ => hA, fun _ => hsum⟩

/-- One source. -/
def oneSource (A : S → O → ℝ) (hA : ∀ s o, 0 ≤ A s o) (hsum : ∀ s, ∑ o, A s o = 1) :
    Modal S (fun _ : Unit => O) :=
  ⟨fun _ => A, fun _ => hA, fun _ => hsum⟩

variable (A : S → O → ℝ) (hA : ∀ s o, 0 ≤ A s o) (hsum : ∀ s, ∑ o, A s o = 1)

/-- **Two agreeing reports multiply the likelihood in twice.** -/
theorem twoSources_joint_same (s : S) (o : O) :
    (twoSources A hA hsum).joint s (fun _ => o) = A s o ^ 2 := by
  simp [Modal.joint, prodMass, twoSources, sq]

/-- The normaliser of the likelihood at precision 2. -/
theorem partition_two (s : S) :
    (oneSource A hA hsum).partition (fun _ _ => 2) () s = ∑ a, A s a ^ 2 := by
  unfold Modal.partition oneSource
  exact Finset.sum_congr rfl fun a _ => Real.rpow_two _

/-- One source at precision 2: the squared likelihood, renormalised over
outcomes in each state. -/
theorem temper_two (s : S) (o : O) :
    ((oneSource A hA hsum).temper (fun _ _ => 2)).A () s o = A s o ^ 2 / ∑ a, A s a ^ 2 := by
  show (oneSource A hA hsum).A () s o ^ (2 : ℝ) / (oneSource A hA hsum).partition _ () s = _
  rw [partition_two, Real.rpow_two]; rfl

/-- Two agreeing reports are one report at precision 2 times the normaliser
of that state. -/
theorem twoSources_eq_partition_mul_temper (s : S) (o : O) :
    (twoSources A hA hsum).joint s (fun _ => o) =
      (∑ a, A s a ^ 2) * ((oneSource A hA hsum).temper (fun _ _ => 2)).A () s o := by
  have hpos : 0 < ∑ a, A s a ^ 2 := by
    rw [← partition_two A hA hsum s]
    exact (oneSource A hA hsum).partition_pos _ () s
  rw [twoSources_joint_same, temper_two]
  field_simp

/-- **Two agreeing sources are one source at precision 2, up to a constant
that is the same in every state, exactly when the normaliser `Σ_o A(o|s)²`
is the same in every state.** -/
theorem twoSources_proportional_iff :
    (∃ c : ℝ, ∀ s o, (twoSources A hA hsum).joint s (fun _ => o) =
        c * ((oneSource A hA hsum).temper (fun _ _ => 2)).A () s o) ↔
      ∃ c : ℝ, ∀ s, ∑ a, A s a ^ 2 = c := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun s => ?_⟩
    have hpos : 0 < ∑ a, A s a ^ 2 := by
      rw [← partition_two A hA hsum s]
      exact (oneSource A hA hsum).partition_pos _ () s
    have hex : ∃ o, 0 < A s o := by
      by_contra hno
      have h0 : ∑ o, A s o ≤ 0 :=
        Finset.sum_nonpos fun o _ => not_lt.mp (not_exists.mp hno o)
      rw [hsum s] at h0
      exact absurd h0 (by norm_num)
    obtain ⟨o, ho⟩ := hex
    have h := hc s o
    rw [twoSources_joint_same, temper_two] at h
    have hsq : 0 < A s o ^ 2 := by positivity
    field_simp at h
    nlinarith [h, hsq]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun s o => ?_⟩
    rw [twoSources_eq_partition_mul_temper, hc s]

end DarkTower.AIF.TwoSources
