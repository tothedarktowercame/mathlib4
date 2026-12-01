import DarkTower.WarMachine.PolicyRollout
import DarkTower.WarMachine.CascadeEFE
import DarkTower.WarMachine.CTauClassPreference

/-!
# A class observation modality derived from another outcome modality

Parr et al. 2022 explain that separating outcomes into modalities gives “a
separate A tensor for each modality” (`refs/parr2022.txt:6532-6543`), while
preferences `C` carry the same outcome-modality indexing as `A` and have the
same number of rows (`refs/parr2022.txt:13534-13541`).  Da Costa et al. 2020
likewise describe several outcome modalities and an `A` tensor integrating
hidden factors to outcomes (`refs/dacosta2020.txt:1273-1283`).

This module constructs such a class modality by composing a model's outcome
likelihood with an arbitrary stochastic kernel from original outcomes to
classes.  The acceptance-gated ending class is the first deterministic
instance; the general binding does not assume classification is deterministic.
-/

namespace DarkTower.WarMachine.ClassModality

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CTauClassPreference
open scoped Classical

noncomputable section

variable {S O C U V : Type*}
  [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype C] [DecidableEq C]

/-- Replace a model's outcome modality by its image through the stochastic
kernel `K`, retaining the transition and initial-state distributions exactly. -/
def classModel (M : ForwardModel S O U) (K : ProbabilityKernel O C) :
    ForwardModel S C U where
  B := M.B
  B_nonneg := M.B_nonneg
  B_rowsum := M.B_rowsum
  A s c := ∑ o, M.A s o * K.mass o c
  A_nonneg := by
    intro s c
    exact Finset.sum_nonneg fun o _ => mul_nonneg (M.A_nonneg s o) (K.nonnegative o c)
  A_colsum := by
    intro s
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, kernel_sum]
    simpa using M.A_colsum s
  q₀ := M.q₀
  q₀_nonneg := M.q₀_nonneg
  q₀_sum := M.q₀_sum

/-- Changing only the outcome modality leaves every hidden-state rollout
unchanged. -/
theorem rolloutState_classModel (M : ForwardModel S O U)
    (K : ProbabilityKernel O C) (σ : ℕ → U) (n : ℕ) :
    rolloutState (classModel M K) σ n = rolloutState M σ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [rolloutState_succ, rolloutState_succ]
    change (∑ x, M.B (σ n) x s * rolloutState (classModel M K) σ n x) = _
    rw [ih]

/-- The predicted class row is the pushforward of the original predicted
outcome row through `K`. -/
theorem predictedOutcome_classModel (M : ForwardModel S O U)
    (K : ProbabilityKernel O C) (σ : ℕ → U) (n : ℕ) (c : C) :
    predictedOutcome (classModel M K) σ n c =
      ∑ o, predictedOutcome M σ n o * K.mass o c := by
  unfold predictedOutcome
  change (∑ s, (∑ o, M.A s o * K.mass o c) *
    rolloutState (classModel M K) σ n s) = _
  rw [rolloutState_classModel]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-! ## Acceptance-gated ending-class instance -/

/-- A token set has the supplied target class exactly after it contains every
acceptance token; before that it is not yet evaluated. -/
def classFromTokenSet [DecidableEq V] (target : EndingClass)
    (acceptance o : Finset V) : EndingClass :=
  if acceptance ⊆ o then target else .notYetEvaluated

/-- The deterministic observation kernel induced by `classFromTokenSet`. -/
def classObservation [Fintype V] [DecidableEq V]
    (target : EndingClass) (acceptance : Finset V) :
    ProbabilityKernel (Finset V) EndingClass :=
  finiteKernel
    (fun o c => if classFromTokenSet target acceptance o = c then 1 else 0)
    (by intro o c; by_cases h : classFromTokenSet target acceptance o = c <;> simp [h]) (by intro; simp)

theorem classObservation_mass [Fintype V] [DecidableEq V]
    (target : EndingClass) (acceptance o : Finset V) (c : EndingClass) :
    (classObservation target acceptance).mass o c =
      if classFromTokenSet target acceptance o = c then 1 else 0 := rfl

/-- Under the acceptance-gated point kernel, predicted class mass is exactly
the total predicted token mass whose token sets receive that class. -/
theorem predictedOutcome_classObservation
    [Fintype V] [DecidableEq V]
    (M : ForwardModel S (Finset V) U) (target : EndingClass)
    (acceptance : Finset V) (σ : ℕ → U) (n : ℕ) (c : EndingClass) :
    predictedOutcome (classModel M (classObservation target acceptance)) σ n c =
      ∑ o, if classFromTokenSet target acceptance o = c then
        predictedOutcome M σ n o else 0 := by
  rw [predictedOutcome_classModel]
  apply Finset.sum_congr rfl
  intro o _
  rw [classObservation_mass]
  split_ifs <;> simp_all

/-- Requiring all acceptance tokens is substantive: a strict partial set is
still waiting, while the complete set has the target class. -/
theorem classFromTokenSet_requires_all [DecidableEq V]
    (a b : V) (h : a ≠ b) :
    classFromTokenSet .focused {a, b} {a} = .notYetEvaluated ∧
      classFromTokenSet .focused {a, b} {a, b} = .focused := by
  have hnot : ¬({a, b} : Finset V) ⊆ {a} := by
    intro hs
    have hb : b ∈ ({a} : Finset V) := hs (by simp)
    exact h (Finset.mem_singleton.mp hb).symm
  simp [classFromTokenSet, hnot]

/-! ## A genuinely stochastic class kernel -/

/-- Equal mass on two ending classes. -/
def splitClassMass : EndingClass → ℝ
  | .focused => 1 / 2
  | .related => 1 / 2
  | _ => 0

/-- A class observation that assigns equal mass to `focused` and `related`,
independently of the token outcome. -/
def splitClassObservation [Fintype V] [DecidableEq V] :
    ProbabilityKernel (Finset V) EndingClass :=
  finiteKernel
    (fun _ c => splitClassMass c)
    (by intro o c; cases c <;> norm_num [splitClassMass])
    (by
      intro
      simp [show (Finset.univ : Finset EndingClass) =
        {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by decide,
        splitClassMass]
      norm_num)

theorem splitClassObservation_mass [Fintype V] [DecidableEq V]
    (o : Finset V) (c : EndingClass) :
    (splitClassObservation (V := V)).mass o c =
      splitClassMass c := rfl

/-- The stochastic split row is not the row of any acceptance-gated point
kernel; hence the general class-modality binding is strictly more expressive
than its first deterministic instance. -/
theorem splitClassObservation_not_classObservation
    [Fintype V] [DecidableEq V]
    (target : EndingClass) (acceptance : Finset V) :
    (fun c => (splitClassObservation (V := V)).mass ∅ c) ≠
      (fun c => (classObservation target acceptance).mass ∅ c) := by
  intro h
  have hf := congrFun h EndingClass.focused
  rw [splitClassObservation_mass, classObservation_mass] at hf
  by_cases hc : classFromTokenSet target acceptance ∅ = EndingClass.focused <;>
    simp [hc, splitClassMass] at hf

#print axioms classModel
#print axioms rolloutState_classModel
#print axioms predictedOutcome_classModel
#print axioms classFromTokenSet
#print axioms classObservation
#print axioms classObservation_mass
#print axioms predictedOutcome_classObservation
#print axioms classFromTokenSet_requires_all
#print axioms splitClassMass
#print axioms splitClassObservation
#print axioms splitClassObservation_mass
#print axioms splitClassObservation_not_classObservation

end

end DarkTower.WarMachine.ClassModality
