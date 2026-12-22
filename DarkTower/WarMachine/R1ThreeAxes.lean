import DarkTower.WarMachine.R1DeepTemporal
import DarkTower.AIF.SlowUpdate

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

variable {S : Type*} [Fintype S] {O : Type*}

export DarkTower.AIF.SlowUpdate (Belief Belief.mk Belief.p Belief.nonneg Belief.sum_one
  lik lik_nonneg evid post post_sum update update_cons update_flat update_zero_outside)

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
