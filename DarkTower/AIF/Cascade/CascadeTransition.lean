import Mathlib

/-!
# Interpreted pattern cascade kernels

An interpreted pattern has token guards and a firing probability. Its kernel
updates the token set on success and otherwise leaves it unchanged. An ordered
cascade uses the first enabled pattern, or the identity kernel if none is enabled.
-/

namespace DarkTower.AIF.Cascade.CascadeTransition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A pattern with token sets and an interpretation `θ ∈ [0,1]`. -/
structure InterpretedPattern (V : Type*) [Fintype V] [DecidableEq V] where
  consumes : Finset V
  produces : Finset V
  forbids : Finset V
  theta : ℝ
  theta_nonneg : 0 ≤ theta
  theta_le_one : theta ≤ 1

/-- The guard of `p` holds at `s` iff `p.consumes ⊆ s` (tokens that must be present),
`p.forbids` is disjoint from `s` (tokens that must be absent when it fires), and
`p.produces` is not already established (a completed pattern does not keep
winning precedence; guards are re-evaluated at every step).

`forbids` is not the pattern's HOWEVER. In a square (`ThreeHalvesBlend.Square`) IF and
HOWEVER are the two inputs and both hold (Joe, 2026-10-16 and 2026-12-05). -/
def guard (p : InterpretedPattern V) (s : Finset V) : Prop :=
  p.consumes ⊆ s ∧ Disjoint p.forbids s ∧ ¬ (p.produces ⊆ s)

instance (p : InterpretedPattern V) (s : Finset V) : Decidable (guard p s) :=
  inferInstanceAs (Decidable (p.consumes ⊆ s ∧ Disjoint p.forbids s ∧ ¬ (p.produces ⊆ s)))

/-- The interpreted kernel of one pattern: to `s ∪ produces` with probability
`θ_p`, stay with probability `1 − θ_p`. -/
noncomputable def patternKernel (p : InterpretedPattern V) (s s' : Finset V) : ℝ :=
  (if s' = s ∪ p.produces then p.theta else 0) + (if s' = s then 1 - p.theta else 0)

theorem patternKernel_nonneg (p : InterpretedPattern V) (s s' : Finset V) :
    0 ≤ patternKernel p s s' := by
  unfold patternKernel
  split_ifs <;> linarith [p.theta_nonneg, p.theta_le_one]

theorem patternKernel_rowsum (p : InterpretedPattern V) (s : Finset V) :
    ∑ s' : Finset V, patternKernel p s s' = 1 := by
  simp only [patternKernel, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

/-- Idempotence: re-firing an achieved pattern changes nothing. -/
theorem patternKernel_of_achieved (p : InterpretedPattern V) (s s' : Finset V)
    (h : p.produces ⊆ s) :
    patternKernel p s s' = if s' = s then 1 else 0 := by
  have hus : s ∪ p.produces = s := by
    ext a
    simp only [Finset.mem_union]
    constructor
    · rintro (ha | ha)
      · exact ha
      · exact h ha
    · intro ha
      exact Or.inl ha
  by_cases hs : s' = s
  · simp only [patternKernel, hus, hs, if_true]
    ring
  · simp only [patternKernel, hus, hs, if_false]
    ring

/-- The first pattern in precedence whose guard holds at `s`. -/
def firstEnabled : List (InterpretedPattern V) → Finset V → Option (InterpretedPattern V)
  | [], _ => none
  | p :: ps, s => if guard p s then some p else firstEnabled ps s

/-- A pattern whose HOWEVER clause fails (a forbidden token is present) is
skipped, exactly like one whose IF clause fails. -/
theorem firstEnabled_skips_forbidden (p : InterpretedPattern V)
    (ps : List (InterpretedPattern V)) (s : Finset V) (h : ¬ Disjoint p.forbids s) :
    firstEnabled (p :: ps) s = firstEnabled ps s := by
  simp [firstEnabled, guard, h, if_false]

/-- A pattern whose guard fails for any reason is skipped. -/
theorem firstEnabled_skips_disabled (p : InterpretedPattern V)
    (ps : List (InterpretedPattern V)) (s : Finset V) (h : ¬ guard p s) :
    firstEnabled (p :: ps) s = firstEnabled ps s := by
  simp only [firstEnabled, h, if_false]

/-- A pattern whose produces are already established is skipped: a completed
pattern does not keep winning precedence and blocking the next one. -/
theorem firstEnabled_skips_achieved (p : InterpretedPattern V)
    (ps : List (InterpretedPattern V)) (s : Finset V) (h : p.produces ⊆ s) :
    firstEnabled (p :: ps) s = firstEnabled ps s := by
  exact firstEnabled_skips_disabled p ps s (fun hg => hg.2.2 h)

/-- The cascade kernel: the pattern kernel of the first enabled pattern, or
the identity when no pattern is enabled. -/
noncomputable def cascadeKernel (precedence : List (InterpretedPattern V))
    (s s' : Finset V) : ℝ :=
  match firstEnabled precedence s with
  | none => if s' = s then 1 else 0
  | some p => patternKernel p s s'

theorem cascadeKernel_nonneg (precedence : List (InterpretedPattern V)) (s s' : Finset V) :
    0 ≤ cascadeKernel precedence s s' := by
  cases h : firstEnabled precedence s with
  | none => simp only [cascadeKernel, h]; split_ifs <;> norm_num
  | some p =>
      simp only [cascadeKernel, h]
      exact patternKernel_nonneg p s s'

theorem cascadeKernel_rowsum (precedence : List (InterpretedPattern V)) (s : Finset V) :
    ∑ s' : Finset V, cascadeKernel precedence s s' = 1 := by
  cases h : firstEnabled precedence s with
  | none =>
      simp only [cascadeKernel, h, Finset.sum_ite_eq']
      norm_num
  | some p =>
      simp only [cascadeKernel, h]
      exact patternKernel_rowsum p s

theorem cascadeKernel_of_noEnabled (precedence : List (InterpretedPattern V)) (s s' : Finset V)
    (h : firstEnabled precedence s = none) :
    cascadeKernel precedence s s' = if s' = s then 1 else 0 := by
  simp only [cascadeKernel, h]

/-- The cascade kernel depends on the precedence only through `firstEnabled`. -/
theorem cascadeKernel_congr {π π' : List (InterpretedPattern V)} {s s' : Finset V}
    (h : firstEnabled π s = firstEnabled π' s) :
    cascadeKernel π s s' = cascadeKernel π' s s' := by
  simp only [cascadeKernel, h]

end DarkTower.AIF.Cascade.CascadeTransition
