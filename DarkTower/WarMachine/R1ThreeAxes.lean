import DarkTower.WarMachine.R1DeepTemporal

/-!
# R1 over the benefit ladder's three axes

Joe's ruling of 2026-11-24 (futon3c `holes/missions/M-cascade-live-causal.md`, "Evidence bar"):
"capability and habit are different axes ... you need the capability before you can have the
habit, but that doesn't mean they are aligned on one axis". claude-5's licensing code
(`benefit_licensing.py`) reads the benefit ladder on three axes:

* availability: none < PROMISED < PENDING < CAPABILITY;
* use: HABIT or not, and HABIT requires CAPABILITY (a constraint, not a rung);
* reach: none < WITNESS < REALISED.

`R1DeepTemporal` held its belief over five rungs of claude-14's own (none, available, used,
witnessed, realised), which fit none of these; every reading licensed on 2026-11-25 is PROMISED
or PENDING, which those rungs cannot hold. This module states R1's slow update for any finite
state type (`Belief`, `update`, with `update_cons`, `update_flat`, `update_pinned` as in
`R1DeepTemporal`), and instantiates it at `BenefitState`: the triples satisfying the constraint.

* The constraint is in the type, so no belief can put mass on HABIT without CAPABILITY
  (`habit_implies_capability`); there are 15 such states (`card_benefitState`).
* A record seen only where HABIT holds makes CAPABILITY certain as well
  (`habit_record_pins_capability`): observing the habit is evidence of the capability.
* Each axis is read off as a marginal (`availMarginal`, `reachMarginal`, `habitMarginal`),
  and the marginals sum to one.
-/

namespace DarkTower.WarMachine.R1ThreeAxes

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE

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

/-! ## The benefit ladder's three axes -/

/-- Availability: none < PROMISED < PENDING < CAPABILITY. -/
inductive Avail
  | none
  | promised
  | pending
  | capability
  deriving DecidableEq, Fintype, Repr

/-- Reach: none < WITNESS < REALISED. -/
inductive Reach
  | none
  | witness
  | realised
  deriving DecidableEq, Fintype, Repr

/-- A benefit's state on the three axes; HABIT (`habit = true`) requires CAPABILITY. -/
def BenefitState := {s : Avail × Bool × Reach // s.2.1 = true → s.1 = .capability}

instance : DecidableEq BenefitState :=
  inferInstanceAs (DecidableEq {s : Avail × Bool × Reach // s.2.1 = true → s.1 = .capability})
instance : Fintype BenefitState :=
  inferInstanceAs (Fintype {s : Avail × Bool × Reach // s.2.1 = true → s.1 = .capability})

/-- 4 × 3 states without the habit, 1 × 3 with it. -/
theorem card_benefitState : Fintype.card BenefitState = 15 := by
  rfl

def BenefitState.avail (s : BenefitState) : Avail := s.1.1
def BenefitState.habit (s : BenefitState) : Bool := s.1.2.1
def BenefitState.reach (s : BenefitState) : Reach := s.1.2.2

/-- **The constraint holds in every state**, so in every belief. -/
theorem habit_implies_capability (s : BenefitState) (h : s.habit = true) :
    s.avail = .capability := s.2 h

/-- **Observing the habit is evidence of the capability.** After a record that can only be
produced where the habit holds, no mass is left on any state without CAPABILITY. -/
theorem habit_record_pins_capability (b : Belief BenefitState)
    (A : ProbabilityKernel BenefitState O) (o : O)
    (honly : ∀ j : BenefitState, j.habit = false → A.mass j o = 0)
    (hZ : 0 < evid b.p A [o]) (j : BenefitState) (hj : j.avail ≠ .capability) :
    (update b A [o] hZ).p j = 0 := by
  apply update_zero_outside b A o (fun k => k.habit = true) _ hZ j
  · intro hh; exact hj (habit_implies_capability j hh)
  · intro k hk; exact honly k (by simpa using hk)

/-! ## Each axis as a marginal -/

def availMarginal (b : Belief BenefitState) (a : Avail) : ℝ :=
  ∑ s, if s.avail = a then b.p s else 0

def reachMarginal (b : Belief BenefitState) (r : Reach) : ℝ :=
  ∑ s, if s.reach = r then b.p s else 0

def habitMarginal (b : Belief BenefitState) (h : Bool) : ℝ :=
  ∑ s, if s.habit = h then b.p s else 0

theorem availMarginal_sum (b : Belief BenefitState) : ∑ a, availMarginal b a = 1 := by
  unfold availMarginal
  rw [Finset.sum_comm]
  simp [b.sum_one]

theorem reachMarginal_sum (b : Belief BenefitState) : ∑ r, reachMarginal b r = 1 := by
  unfold reachMarginal
  rw [Finset.sum_comm]
  simp [b.sum_one]

theorem habitMarginal_sum (b : Belief BenefitState) : ∑ h, habitMarginal b h = 1 := by
  unfold habitMarginal
  rw [Finset.sum_comm]
  simp [b.sum_one]

end
end DarkTower.WarMachine.R1ThreeAxes
