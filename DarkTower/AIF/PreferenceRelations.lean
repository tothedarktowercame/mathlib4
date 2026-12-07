import DarkTower.AIF.Terms
import DarkTower.WarMachine.TokenPreferenceSchedule
import DarkTower.WarMachine.CTauClassPreference
import DarkTower.WarMachine.WantFreeEnergy

/-!
# Preferences C: the census entry and the other definitions

Parr, Pezzulo & Friston 2022, eq. (4.10), writes
`P(oτ | C) = Cat(Cτ)` (`refs/parr2022.txt:3764`) and explains that this is
"the prior belief about observations ... a categorical distribution" whose
"sufficient statistics are given in the C vector" (`refs/parr2022.txt:3772-3775`).
The index `τ` is therefore part of C.

Friston et al. 2017 gives the outcome form of risk as
`(A sπτ) · (log(A sπτ) − log C)` (`refs/friston2017.txt:3643-3645`, eq. 44).
Da Costa et al. 2020 uses the same outcome-preference form in eq. (44)
(`refs/dacosta2020.txt:1418-1423`).

The census entry `AIF.Preference` stores the *log* preference at each step.
Consequently the adapters below take `Real.log` of definitions which store
probability masses. Zeros remain representable as stored log values, but
`Real.exp (Real.log 0) ≠ 0`; canonicality requires positive masses. The click's
`WantEffect` is different: its values are effects in `[0,1]`, not asserted to
be a distribution. We relate its actual numbers directly to the class
preference without calling it a census preference.
-/

namespace DarkTower.AIF.PreferenceRelations

open DarkTower.AIF
open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.TokenPreferenceSchedule
open DarkTower.WarMachine.CTauClassPreference
open DarkTower.WarMachine.WantFreeEnergy

noncomputable section

/-- A kernel preference is constant in time; its census value is log mass. -/
def ofDistribution {Obs : Vertex → Type*} (C : PreferenceDistribution Obs) :
    Preference (Outcome Obs) :=
  ⟨fun _ o => Real.log (C.mass () o)⟩

theorem ofDistribution_log {Obs : Vertex → Type*} (C : PreferenceDistribution Obs)
    (t : ℕ) (o : Outcome Obs) :
    (ofDistribution C).log t o = Real.log (C.mass () o) := rfl

/-- A token specification supplies one constant preference family. -/
def ofTokenSpec {V : Type*} [Fintype V] [DecidableEq V]
    (c : PreferenceSpec V) : Preference (Finset V) :=
  ⟨fun _ o => Real.log (c.preference o)⟩

theorem ofTokenSpec_log {V : Type*} [Fintype V] [DecidableEq V]
    (c : PreferenceSpec V) (t : ℕ) (o : Finset V) :
    (ofTokenSpec c).log t o = Real.log (c.preference o) := rfl

/-- A token schedule retains its time index in the census carrier. -/
def ofTokenSchedule {V : Type*} [Fintype V] [DecidableEq V]
    (s : PreferenceSchedule V) : Preference (Finset V) :=
  ⟨fun t o => Real.log (tokenPreferenceMember s t o)⟩

theorem ofTokenSchedule_log {V : Type*} [Fintype V] [DecidableEq V]
    (s : PreferenceSchedule V) (t : ℕ) (o : Finset V) :
    (ofTokenSchedule s).log t o = Real.log (tokenPreferenceMember s t o) := rfl

/-- The exact class schedule, converted from rational masses to census log values. -/
def ofClassPreference (H : ℕ) : Preference EndingClass :=
  ⟨fun t o => Real.log (classPreference H t o : ℝ)⟩

theorem ofClassPreference_log (H t : ℕ) (o : EndingClass) :
    (ofClassPreference H).log t o = Real.log (classPreference H t o : ℝ) := rfl

theorem class_terminal_focused_example (H : ℕ) :
    (ofClassPreference H).log H .focused = Real.log (11 / 20) := by
  norm_num [ofClassPreference, classPreference, terminalPreference]

theorem class_waiting_example {H t : ℕ} (h : t ≠ H) :
    (ofClassPreference H).log t .notYetEvaluated = 0 := by
  simp [ofClassPreference, classPreference, h, waitingPreference]

/-- The log adapter is lossy on zero masses: before the terminal step `focused` has mass 0 and
`notYetEvaluated` has mass 1, and both are stored as log value 0 (`Real.log 0 = 0`). The census
carrier `AIF.Preference` therefore cannot tell a ruled-zero outcome from a certain one. -/
theorem ofClassPreference_loses_zero {H t : ℕ} (h : t ≠ H) :
    (ofClassPreference H).log t .focused = (ofClassPreference H).log t .notYetEvaluated ∧
      (classPreference H t .focused : ℝ) ≠ (classPreference H t .notYetEvaluated : ℝ) := by
  simp [ofClassPreference, classPreference, h, waitingPreference]

/-- At the terminal step the click want effect has exactly the class-preference masses. -/
theorem clickTerminalWant_eq_classPreference (H : ℕ) (o : EndingClass) :
    clickTerminalWant.c o = (classPreference H H o : ℝ) := by
  fin_cases o <;> norm_num [clickTerminalWant, classPreference, terminalPreference]

/-- Before the terminal step the click want effect has exactly the waiting masses. -/
theorem clickWaitingWant_eq_classPreference {H t : ℕ} (h : t ≠ H) (o : EndingClass) :
    clickWaitingWant.c o = (classPreference H t o : ℝ) := by
  fin_cases o <;> simp [clickWaitingWant, classPreference, h, waitingPreference]

theorem click_schedule_eq_classPreference {H : ℕ} (t : Fin H) (o : EndingClass) :
    (clickWantSchedule H t).c o = (classPreference H (t.val + 1) o : ℝ) := by
  by_cases h : t.val + 1 = H
  · rw [clickWantSchedule, if_pos h, h]
    exact clickTerminalWant_eq_classPreference H o
  · rw [clickWantSchedule, if_neg h]
    exact clickWaitingWant_eq_classPreference h o

theorem click_terminal_exact_example : clickTerminalWant.c .focused = 11 / 20 := by
  norm_num [clickTerminalWant]

theorem click_waiting_exact_example : clickWaitingWant.c .notYetEvaluated = 1 := by
  rfl

end
end DarkTower.AIF.PreferenceRelations

#print axioms DarkTower.AIF.PreferenceRelations.ofDistribution_log
#print axioms DarkTower.AIF.PreferenceRelations.ofTokenSpec_log
#print axioms DarkTower.AIF.PreferenceRelations.ofTokenSchedule_log
#print axioms DarkTower.AIF.PreferenceRelations.ofClassPreference_log
#print axioms DarkTower.AIF.PreferenceRelations.clickTerminalWant_eq_classPreference
#print axioms DarkTower.AIF.PreferenceRelations.clickWaitingWant_eq_classPreference
#print axioms DarkTower.AIF.PreferenceRelations.click_schedule_eq_classPreference
