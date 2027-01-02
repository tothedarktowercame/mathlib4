import DarkTower.WarMachine.LifecycleRequestChoiceCore
import DarkTower.WarMachine.SituatedChancesChoiceCore

namespace DarkTower.WarMachine.LifecycleRequestChoice
open LifecycleRequestTable (Outcome Rates Receipt)
open scoped Classical ENNReal
noncomputable section

section Plan
open DarkTower.AIF.CascadeBuild
open LifecycleClick (ViewOn SavedOn)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry ModelTrial)

variable {V : Type} [Fintype V] [DecidableEq V]
  (v : ViewOn V) (fits : Catalogue V) (s : SavedOn V) (rs : Finset String)

theorem requestFactor (i : String) (cover : ℝ) :
    LifecycleRequestTable.requestChance s i cover =
      cover * SituatedHandOver.requestChance s i := by
  unfold LifecycleRequestTable.requestChance SituatedHandOver.requestChance SituatedTypingChoice.Forecast.chance
  ring

theorem requestBounds (c : Counts) (i : String) :
    0 ≤ LifecycleRequestTable.requestChance s i (law c .full) ∧
    LifecycleRequestTable.requestChance s i (law c .full) ≤ 1 := by
  have old := SituatedHandOver.requestBounds s i
  have lo : (0 : ℝ) ≤ law c .full := by exact_mod_cast (lawBounds c .full).1
  have hi : (law c .full : ℝ) ≤ 1 := by exact_mod_cast (lawBounds c .full).2
  rw [requestFactor]
  exact ⟨mul_nonneg lo old.1,mul_le_one₀ hi old.1 old.2⟩

theorem fullKeepsChance (r : Rates) (c : Counts) (i : String) :
    LifecycleRequestTable.requestChance s i (law c .full) ≤
    LifecycleRequestTable.requestChance s i (law (add r c .full) .full) := by
  rw [requestFactor,requestFactor]
  have h : (law c .full : ℝ) ≤ (law (add r c .full) .full : ℝ) := by
    exact_mod_cast fullKeepsCover r c
  exact mul_le_mul_of_nonneg_right h (SituatedHandOver.requestBounds s i).1

def chanceOf (c : Counts) : Entry fits rs → ℝ :=
  Sum.elim (fun i => SituatedHandOver.requestChance s (fits.get i).1.rowId)
    (fun i => LifecycleRequestTable.requestChance s i.val (law c .full))

theorem chanceBounds (c : Counts) (i : Entry fits rs) :
    0 ≤ chanceOf fits s rs c i ∧ chanceOf fits s rs c i ≤ 1 := by
  cases i with
  | inl i => exact SituatedHandOver.requestBounds s (fits.get i).1.rowId
  | inr i => exact requestBounds s c i.val

def prediction (c : Counts) := SituatedHandOver.predict (SituatedHandOver.attempts v s)
  s.mission.wantOf (SituatedHandOver.rate s) (SituatedFitRow.yields fits s rs) (chanceOf fits s rs c)
  (SituatedHandOver.rateBounds s) (chanceBounds fits s rs c)
  (SituatedHandOver.context s (SituatedFitRow.owner fits rs))

variable {T : ℕ} (ht : 2 ≤ T)

def expanded (c : Counts) : ModelTrial V (Entry fits rs) T :=
  SituatedFitRow.buildTrial s (prediction v fits s rs c) (SituatedFitRow.allowed v fits s rs) ht

theorem startChance :
    chanceOf fits s rs initial.counts = SituatedFitRow.chanceOf fits s rs := by
  funext i
  cases i with
  | inl _ => rfl
  | inr i =>
    change LifecycleRequestTable.requestChance s i.val (law startCounts .full) = _
    rw [startCover]
    simpa [SituatedFitRow.chanceOf] using LifecycleRequestTable.today s i.val

theorem asToday :
    expanded v fits s rs ht initial.counts = SituatedFitRow.expanded v fits s rs ht := by
  unfold expanded prediction SituatedFitRow.expanded SituatedFitRow.prediction
  generalize chanceBounds fits s rs initial.counts = bounded
  revert bounded
  rw [startChance]
  intro
  rfl

def trial (c : Counts) : ModelTrial V (SituatedMissionTrial.I fits) T ⊕ ModelTrial V (Entry fits rs) T :=
  if rs = ∅ then .inl (SituatedMissionTrial.trial v fits s (SituatedHandOver.forecast v fits s) ht)
  else .inr (expanded v fits s rs ht c)

theorem trialAsToday :
    trial v fits s rs ht initial.counts = SituatedFitRow.trialFor v fits s rs ht := by
  unfold trial SituatedFitRow.trialFor
  rw [asToday]

/-- First moves in the ordinary plan comparison, before the hole trial.
A caller with split entries needs the extended comparison separately. -/
def winners (t : Table) :=
  SituatedNextMove.winnersFor fits s ht (SituatedFitRow.requests v s)
    (trial v fits s (SituatedFitRow.requests v s) ht t.counts)

/-- A request is evaluated by the same first-move comparison, with the
table's forecast installed in the expanded trial. -/
theorem reads (t : Table) (present : SituatedFitRow.requests v s ≠ ∅) :
    let rs := SituatedFitRow.requests v s
    winners v fits s ht t = SituatedNextMove.winnersFor fits s ht rs
      (.inr (SituatedFitRow.buildTrial s (prediction v fits s rs t.counts)
        (SituatedFitRow.allowed v fits s rs) ht)) := by
  dsimp only
  unfold winners trial
  rw [if_neg present]
  rfl

theorem winnersAsToday (hand : SituatedFitRow.InHand v fits s)
    (ordinary : SituatedNextMove.extra v s = []) :
    winners v fits s ht initial = SituatedNextMove.winners v fits s ht hand := by
  rw [winners,trialAsToday,SituatedNextMove.ordinaryTrial v fits s ht hand ordinary]; rfl

theorem silent (r : Rates) (t : Table) (a : Receipt) (h : a.answer = none) :
    winners v fits s ht (update r t a) = winners v fits s ht t := by
  unfold winners
  rw [silentCounts r t a h]

/-- Supply only the learned request forecast. The shared choice reads
the other chances from the same save. -/
def learnedChances (c : Counts) : SituatedChancesChoice.Chances fits :=
  {SituatedChancesChoice.today fits s with
    request := fun i => ⟨LifecycleRequestTable.requestChance s i (law c .full),requestBounds s c i⟩}

theorem learnedStart :
    learnedChances fits s initial.counts = SituatedChancesChoice.today fits s := by
  apply SituatedChancesChoice.Chances.ext
  · funext i
    apply Subtype.ext
    change LifecycleRequestTable.requestChance s i (law startCounts .full) =
      SituatedHandOver.requestChance s i
    rw [startCover]
    simpa using LifecycleRequestTable.today s i
  · rfl
  · rfl
  · rfl
  · rfl

def wholeWinners (t : Table) :=
  SituatedChancesChoice.winners v fits s (learnedChances fits s t.counts) ht

def choose (t : Table) :=
  SituatedChancesChoice.choose v fits s (learnedChances fits s t.counts) ht

theorem wholeAsToday (hand : SituatedFitRow.InHand v fits s) :
    wholeWinners v fits s ht initial = SituatedNextMove.winners v fits s ht hand ∧
    SituatedChancesChoice.holeTies v fits s (learnedChances fits s initial.counts) =
      SituatedNextMove.holeTies v s ∧
    SituatedChancesChoice.handOver v fits s (learnedChances fits s initial.counts) =
      SituatedNextMove.handOver v s ∧
    choose v fits s ht initial = SituatedNextMove.choose v fits s ht hand := by
  unfold wholeWinners choose
  rw [learnedStart]
  exact SituatedChancesChoice.asToday v fits s ht hand

theorem silentChoice (r : Rates) (t : Table) (a : Receipt) (h : a.answer = none) :
    choose v fits s ht (update r t a) = choose v fits s ht t := by
  unfold choose
  rw [silentCounts r t a h]

end Plan

end
end DarkTower.WarMachine.LifecycleRequestChoice
