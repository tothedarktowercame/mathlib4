import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.FieldSimp
import DarkTower.AIF.Carriers

/-!
# R1's slow update over any finite state

Extracted from `DarkTower.WarMachine.R1ThreeAxes`, whose module docstring
describes the update and its application to the benefit ladder.
-/

namespace DarkTower.AIF.SlowUpdate

open DarkTower.AIF.Carriers

noncomputable section

/-! ## The slow update over any finite state -/

variable {S : Type*} [Fintype S] {O : Type*}

/-- A belief over `S`: nonnegative, summing to one. -/
structure Belief (S : Type*) [Fintype S] where
  p : S → ℝ
  nonneg : ∀ k, 0 ≤ p k
  sum_one : ∑ k, p k = 1

/-- The joint likelihood of records at state `k` (conditionally independent given the state). -/
def lik (A : ProbabilityKernel S O) (os : List O) (k : S) : ℝ :=
  (os.map (fun o => A.mass k o)).prod

omit [Fintype S] in
theorem lik_nonneg (A : ProbabilityKernel S O) (os : List O) (k : S) : 0 ≤ lik A os k := by
  unfold lik
  apply List.prod_nonneg
  intro x hx
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hx
  exact A.nonnegative k o

def evid (p : S → ℝ) (A : ProbabilityKernel S O) (os : List O) : ℝ :=
  ∑ k, p k * lik A os k

def post (p : S → ℝ) (A : ProbabilityKernel S O) (os : List O) (k : S) : ℝ :=
  p k * lik A os k / evid p A os

theorem post_sum (p : S → ℝ) (A : ProbabilityKernel S O) (os : List O)
    (hZ : 0 < evid p A os) : ∑ k, post p A os k = 1 := by
  unfold post; rw [← Finset.sum_div]; exact div_self hZ.ne'

/-- Update a belief with records (Bayes, once). -/
def update (s : Belief S) (A : ProbabilityKernel S O) (os : List O)
    (hZ : 0 < evid s.p A os) : Belief S where
  p := post s.p A os
  nonneg := fun k => div_nonneg (mul_nonneg (s.nonneg k) (lik_nonneg A os k)) hZ.le
  sum_one := post_sum s.p A os hZ

/-- **No record counts twice**, for any state type. -/
theorem update_cons (s : Belief S) (A : ProbabilityKernel S O) (o : O) (os : List O)
    (h1 : 0 < evid s.p A [o]) (h2 : 0 < evid (update s A [o] h1).p A os)
    (h12 : 0 < evid s.p A (o :: os)) :
    (update (update s A [o] h1) A os h2).p = (update s A (o :: os) h12).p := by
  funext k
  have hlik : ∀ j, lik A (o :: os) j = A.mass j o * lik A os j := by intro j; simp [lik]
  have hpost1 : ∀ j, (update s A [o] h1).p j = s.p j * A.mass j o / evid s.p A [o] := by
    intro j; simp [update, post, lik]
  obtain ⟨Z1, hZ⟩ : ∃ Z1, evid s.p A [o] = Z1 := ⟨_, rfl⟩
  have hZne : Z1 ≠ 0 := by rw [← hZ]; exact h1.ne'
  simp only [hZ] at hpost1
  have hev2 : evid (update s A [o] h1).p A os = evid s.p A (o :: os) / Z1 := by
    rw [eq_div_iff hZne]
    show (∑ j, (update s A [o] h1).p j * lik A os j) * Z1 = ∑ j, s.p j * lik A (o :: os) j
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [hpost1, hlik]; field_simp
  have hZ12 : evid s.p A (o :: os) ≠ 0 := h12.ne'
  show (update s A [o] h1).p k * lik A os k / evid (update s A [o] h1).p A os =
    s.p k * lik A (o :: os) k / evid s.p A (o :: os)
  rw [hev2, hpost1, hlik]
  field_simp

/-- A record equally likely in every state leaves the belief unchanged. -/
theorem update_flat (s : Belief S) (A : ProbabilityKernel S O) (o : O) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (hflat : ∀ k, A.mass k o = ℓ) (hZ : 0 < evid s.p A [o]) :
    (update s A [o] hZ).p = s.p := by
  have hev : evid s.p A [o] = ℓ := by
    simp [evid, lik, hflat, ← Finset.sum_mul, s.sum_one]
  funext k
  simp only [update, post, hev]
  simp [lik, hflat]
  field_simp

/-- A record impossible outside a set of states leaves no mass outside it. -/
theorem update_zero_outside (s : Belief S) (A : ProbabilityKernel S O) (o : O) (P : S → Prop)
    (hout : ∀ j, ¬ P j → A.mass j o = 0) (hZ : 0 < evid s.p A [o]) (j : S) (hj : ¬ P j) :
    (update s A [o] hZ).p j = 0 := by
  simp [update, post, lik, hout j hj]

end
end DarkTower.AIF.SlowUpdate
