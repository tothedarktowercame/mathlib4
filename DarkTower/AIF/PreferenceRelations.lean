import DarkTower.AIF.Terms
import DarkTower.AIF.AmbiguityRelations
import DarkTower.WarMachine.TokenPreferenceSchedule
import DarkTower.WarMachine.HorizonEFEAtTokenSchedule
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

The census entry `AIF.Preference` stores preference mass at each step.
Consequently the adapters below copy definitions which store probability
masses without loss. The click's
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

/-- A kernel preference is constant in time. -/
def ofDistribution {Obs : Vertex → Type*} (C : PreferenceDistribution Obs) :
    Preference (Outcome Obs) :=
  ⟨fun _ o => C.mass () o, fun _ o => C.nonnegative () o⟩

theorem ofDistribution_mass {Obs : Vertex → Type*} (C : PreferenceDistribution Obs)
    (t : ℕ) (o : Outcome Obs) :
    (ofDistribution C).mass t o = C.mass () o := rfl

theorem ofDistribution_mass_injective {Obs : Vertex → Type*}
    {C D : PreferenceDistribution Obs} (h : ofDistribution C = ofDistribution D) :
    C.mass () = D.mass () := by
  funext o
  exact congrFun (congrFun (congrArg Preference.mass h) 0) o

/-- A token specification supplies one constant preference family. -/
def ofTokenSpec {V : Type*} [Fintype V] [DecidableEq V]
    (c : PreferenceSpec V) : Preference (Finset V) :=
  ⟨fun _ o => c.preference o, fun _ o => c.preference_nonneg o⟩

theorem ofTokenSpec_mass {V : Type*} [Fintype V] [DecidableEq V]
    (c : PreferenceSpec V) (t : ℕ) (o : Finset V) :
    (ofTokenSpec c).mass t o = c.preference o := rfl

theorem ofTokenSpec_preference_injective {V : Type*} [Fintype V] [DecidableEq V]
    {c d : PreferenceSpec V} (h : ofTokenSpec c = ofTokenSpec d) :
    c.preference = d.preference := by
  funext o
  exact congrFun (congrFun (congrArg Preference.mass h) 0) o

/-- A token schedule retains its time index in the census carrier. -/
def ofTokenSchedule {V : Type*} [Fintype V] [DecidableEq V]
    (s : PreferenceSchedule V) : Preference (Finset V) :=
  ⟨fun t o => tokenPreferenceMember s t o, fun t o => tokenPreferenceMember_nonneg s t o⟩

theorem ofTokenSchedule_mass {V : Type*} [Fintype V] [DecidableEq V]
    (s : PreferenceSchedule V) (t : ℕ) (o : Finset V) :
    (ofTokenSchedule s).mass t o = tokenPreferenceMember s t o := rfl

theorem ofTokenSchedule_member_injective {V : Type*} [Fintype V] [DecidableEq V]
    {s r : PreferenceSchedule V} (h : ofTokenSchedule s = ofTokenSchedule r) :
    tokenPreferenceMember s = tokenPreferenceMember r := by
  funext t o
  exact congrFun (congrFun (congrArg Preference.mass h) t) o

/-- The exact class schedule, converted from rational to real masses. -/
def ofClassPreference (H : ℕ) : Preference EndingClass :=
  ⟨fun t o => (classPreference H t o : ℝ), fun t o => by
    by_cases h : t = H <;> fin_cases o <;>
      norm_num [classPreference, h, terminalPreference, waitingPreference]⟩

theorem ofClassPreference_mass (H t : ℕ) (o : EndingClass) :
    (ofClassPreference H).mass t o = (classPreference H t o : ℝ) := rfl

theorem ofClassPreference_function_injective {H K : ℕ}
    (h : ofClassPreference H = ofClassPreference K) :
    (fun t o => (classPreference H t o : ℝ)) =
      fun t o => (classPreference K t o : ℝ) := by
  funext t o
  exact congrFun (congrFun (congrArg Preference.mass h) t) o

theorem class_terminal_focused_example (H : ℕ) :
    (ofClassPreference H).mass H .focused = 11 / 23 := by
  norm_num [ofClassPreference, classPreference, terminalPreference]

theorem class_waiting_example {H t : ℕ} (h : t ≠ H) :
    (ofClassPreference H).mass t .notYetEvaluated = 1 := by
  simp [ofClassPreference, classPreference, h, waitingPreference]

theorem ofClassPreference_preserves_zero {H t : ℕ} (h : t ≠ H) :
    (ofClassPreference H).mass t .focused = 0 ∧
      (ofClassPreference H).mass t .notYetEvaluated = 1 := by
  simp [ofClassPreference, classPreference, h, waitingPreference]

theorem ofDistribution_canonical {Obs : Vertex → Type*} [Fintype (Outcome Obs)]
    (C : PreferenceDistribution Obs) : (ofDistribution C).IsCanonical := by
  intro t
  change ∑ o, C.mass () o = 1
  rw [← DarkTower.AIF.supportSum_eq C () (C.mass ()) (fun o h => h)]
  exact C.normalised ()

theorem ofClassPreference_canonical (H : ℕ) : (ofClassPreference H).IsCanonical := by
  intro t
  rw [show (Finset.univ : Finset EndingClass) =
    {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by native_decide]
  by_cases h : t = H <;> simp [Finset.sum_insert, ofClassPreference, classPreference, h,
    terminalPreference, waitingPreference] <;> norm_num

/-- At the terminal step the click want effect (R14 H1: the makeup c-kit 55/35/5/5 with the
null outcome 15, over 115) is exactly the terminal class preference, on all five classes,
null included. Until futon2 `f84d32915` (R19 piece 5) a second literal
(`futon2.aif.wm.cascade-decision/class-preference-weights`, 55/35/5/5 with no null class)
made this hold only off the null outcome, as `c o = 20/23 · classPreference H H o`, with a
gap 3/23 vs 0 at the null; that literal is removed and `terminalPreference` restated, so the
bridge is an equality. -/
theorem clickTerminalWant_eq_classPreference (H : ℕ) (o : EndingClass) :
    clickTerminalWant.c o = (classPreference H H o : ℝ) := by
  fin_cases o <;> norm_num [clickTerminalWant, classPreference, terminalPreference]

/-- Before the terminal step the click want effect has exactly the waiting masses. -/
theorem clickWaitingWant_eq_classPreference {H t : ℕ} (h : t ≠ H) (o : EndingClass) :
    clickWaitingWant.c o = (classPreference H t o : ℝ) := by
  fin_cases o <;> simp [clickWaitingWant, classPreference, h, waitingPreference]

theorem click_schedule_eq_classPreference_before_last {H : ℕ} (t : Fin H)
    (h : t.val + 1 ≠ H) (o : EndingClass) :
    (clickWantSchedule H t).c o = (classPreference H (t.val + 1) o : ℝ) := by
  rw [clickWantSchedule, if_neg h]
  exact clickWaitingWant_eq_classPreference h o

/-- The whole click schedule is the class-preference schedule: waiting masses before the
last epoch, the terminal preference at it. -/
theorem click_schedule_eq_classPreference {H : ℕ} (t : Fin H) (o : EndingClass) :
    (clickWantSchedule H t).c o = (classPreference H (t.val + 1) o : ℝ) := by
  by_cases h : t.val + 1 = H
  · rw [clickWantSchedule, if_pos h, h]
    exact clickTerminalWant_eq_classPreference H o
  · exact click_schedule_eq_classPreference_before_last t h o

theorem click_terminal_exact_example : clickTerminalWant.c .focused = 11 / 23 := by
  norm_num [clickTerminalWant]

theorem click_waiting_exact_example : clickWaitingWant.c .notYetEvaluated = 1 := by
  rfl

private noncomputable def exactModel : PolicyRollout.ForwardModel Unit Bool Unit where
  B := fun _ _ _ => 1
  B_nonneg := by intros; norm_num
  B_rowsum := by intros; simp
  A := fun _ o => if o then 0 else 1
  A_nonneg := by intros; split_ifs <;> norm_num
  A_colsum := by intros; simp
  q₀ := fun _ => 1
  q₀_nonneg := by intros; norm_num
  q₀_sum := by simp

def finiteZeroPreference : Preference Bool :=
  Preference.constant (fun o => if o then 0 else 1) (by intro o; split_ifs <;> norm_num)

def impossiblePreference : Preference Bool :=
  Preference.constant (fun o => if o then 1 else 0) (by intro o; split_ifs <;> norm_num)

theorem expectedFreeEnergy_zero_on_unproduced :
    expectedFreeEnergy exactModel (T := 1) (by norm_num) (fun _ => ()) finiteZeroPreference = 0 := by
  norm_num [expectedFreeEnergy, finiteZeroPreference, Preference.constant,
    PolicyHorizon.horizonEFE, PolicyHorizon.stepTerm, PolicyHorizon.stepRisk,
    PolicyHorizon.stepAmbiguity, PolicyHorizon.rowEntropy,
    PolicyRollout.predictedOutcome, PolicyRollout.rolloutState, exactModel]

theorem expectedFreeEnergy_zero_on_produced :
    expectedFreeEnergy exactModel (T := 1) (by norm_num) (fun _ => ()) impossiblePreference = ⊤ := by
  norm_num [expectedFreeEnergy, impossiblePreference, Preference.constant,
    PolicyHorizon.horizonEFE, PolicyHorizon.stepTerm, PolicyHorizon.stepRisk,
    PolicyHorizon.stepAmbiguity, PolicyHorizon.rowEntropy,
    PolicyRollout.predictedOutcome, PolicyRollout.rolloutState, exactModel]

end
end DarkTower.AIF.PreferenceRelations

#print axioms DarkTower.AIF.PreferenceRelations.ofDistribution_mass
#print axioms DarkTower.AIF.PreferenceRelations.ofTokenSpec_mass
#print axioms DarkTower.AIF.PreferenceRelations.ofTokenSchedule_mass
#print axioms DarkTower.AIF.PreferenceRelations.ofClassPreference_mass
#print axioms DarkTower.AIF.PreferenceRelations.clickTerminalWant_eq_classPreference
#print axioms DarkTower.AIF.PreferenceRelations.clickWaitingWant_eq_classPreference
#print axioms DarkTower.AIF.PreferenceRelations.click_schedule_eq_classPreference_before_last
#print axioms DarkTower.AIF.PreferenceRelations.click_schedule_eq_classPreference

namespace DarkTower.AIF.PreferenceRelations

open DarkTower.WarMachine.PolicyRollout DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.TokenPreferenceSchedule DarkTower.WarMachine.HorizonEFEAtTokenSchedule

/-- The token-schedule evaluator is the census expected free energy at the census preference
adapted from the same schedule (specification, horizon `T`, placement). Both are existing
definitions; the adapter is `ofTokenSchedule`, which copies the schedule's masses. -/
theorem horizonEFEAtTokenSchedule_eq_expectedFreeEnergy
    {S U V : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (M : ForwardModel S (Finset V) U) {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (spec : PreferenceSpec V) (placement : Placement) :
    horizonEFEAtTokenSchedule M hT π spec placement =
      DarkTower.AIF.expectedFreeEnergy M hT π (ofTokenSchedule ⟨spec, T, placement⟩) := rfl

end DarkTower.AIF.PreferenceRelations
