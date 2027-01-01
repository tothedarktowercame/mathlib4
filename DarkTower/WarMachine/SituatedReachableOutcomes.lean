import DarkTower.WarMachine.SituatedReachableStates
import DarkTower.AIF.ClosedTrialScores

/-!
At the first decision, follow positive prefixes of positive-weight plans
as in SituatedReachableStates. Take the union of the positive readings of
those states. Only then apply ClosedTrialScores.hard, with the identity
on the remaining states. This keeps the original habit and requires zero
novelty and a single positive preference ratio across the horizon.
No learning, later decision or shortened record is certified here.
-/
namespace DarkTower.WarMachine.SituatedReachableOutcomes
open DarkTower.AIF PolicyRollout PolicyPrecision
open scoped Classical
noncomputable section

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (y : Trial S O U T)

/-- ClosedTrial.Closed.read, obtained by enumerating the positive entries of
each retained likelihood row. The alphabet need not be enumerated first. -/
def given (o : O) := ∃ s, 0 < y.gen.model.A s o
abbrev Kept := {o // given y o}

local instance outcomeEq : DecidableEq (Kept y) := Subtype.instDecidableEq

theorem fromRows (rows : S → Finset O) (exactRow : ∀ s o, o ∈ rows s ↔ 0 < y.gen.model.A s o)
    (o : O) : o ∈ Finset.univ.biUnion rows ↔ given y o := by
  simp [given, exactRow]

def includeO : Kept y ↪ O := ⟨Subtype.val, Subtype.val_injective⟩

theorem closed : ClosedTrial.Closed (Function.Embedding.refl S) (includeO y) y where
  initial r h := (h ⟨r,rfl⟩).elim
  step _ _ r h := (h ⟨r,rfl⟩).elim
  read s o h := le_antisymm (not_lt.mp fun b => h ⟨⟨o,s,b⟩,rfl⟩) (y.gen.model.A_nonneg _ _)

variable (o : O) (law : ∀ s, y.gen.model.A s o * y.gen.model.q₀ s = y.gen.model.q₀ s)

include law in
theorem initial : given y o := by
  by_contra h
  have zero (s) : y.gen.model.q₀ s = 0 := by
    have e := le_antisymm (not_lt.mp fun b => h ⟨s,b⟩) (y.gen.model.A_nonneg s o)
    simpa [e] using (law s).symm
  have total := y.gen.model.q₀_sum
  simp [zero] at total

/-- The kept mass of the original preference. The plan's C is constant in time. -/
def Z := ∑ z : Kept y, y.gen.C.mass 0 z.val
def price : Preference (Kept y) where
  mass n z := y.gen.C.mass n z.val / Z y
  nonneg n _ := div_nonneg (y.gen.C.nonneg n _) (Finset.sum_nonneg fun _ _ => y.gen.C.nonneg _ _)

def cut := ClosedTrial.restrict (Function.Embedding.refl S) (includeO y) y (closed y) (price y)
def reading (h : given y o) : ℕ → Kept y := fun _ => ⟨o,h⟩

variable (pos : ∀ n z, 0 < y.gen.C.mass n z)
  (flat : ∀ n z, y.gen.C.mass n z = y.gen.C.mass 0 z)
  (zero : ∀ z s, y.novelty z s = 0)

include pos in
theorem positive (h : given y o) : 0 < Z y :=
  Finset.sum_pos' (fun _ _ => (pos _ _).le) ⟨⟨o,h⟩, Finset.mem_univ _, pos _ _⟩

theorem atMostOne (h : y.gen.C.IsCanonical) : Z y ≤ 1 := by
  unfold Z
  rw [← Finset.sum_subtype (Finset.univ.filter (given y)) (by simp) (y.gen.C.mass 0), ← h 0]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun z _ _ => y.gen.C.nonneg 0 z)

include pos flat in
theorem canonical (h : given y o) : (price y).IsCanonical := by
  intro n
  change ∑ z : Kept y, y.gen.C.mass n z.val / Z y = 1
  simp_rw [flat n]
  rw [← Finset.sum_div]
  exact div_self (positive y o pos h).ne'

include pos in
theorem scale (h : given y o) (n : ℕ) (z : Kept y) :
    y.gen.C.mass n (includeO y z) = Z y * (cut y).gen.C.mass n z :=
  (mul_div_cancel₀ _ (positive y o pos h).ne').symm

variable [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
include pos zero in
theorem hard (h : given y o) (p : Policy U T) (β : PolicyTemperature) :
    y.freeEnergy (fun _ => o) p 0 = (cut y).freeEnergy (reading y o h) p 0 ∧
    y.expectedFreeEnergy (fun _ => o) p 0 =
      (cut y).expectedFreeEnergy (reading y o h) p 0 + ↑((T : ℝ) * -Real.log (Z y)) ∧
    y.policyPosterior (fun _ => o) β 0 p = (cut y).policyPosterior (reading y o h) β 0 p := by
  have e := ClosedTrial.embedded _ _ y (closed y) (price y)
  have eq : includeO y ∘ reading y o h = (fun _ => o) := rfl
  simpa only [Nat.sub_zero, eq, cut] using ClosedTrialScores.hard e (fun z s => zero z.val s) zero
    (Z y) (positive y o pos h) (scale y o pos h) (reading y o h) p 0 β

include pos zero law in
theorem decision (β : PolicyTemperature) :
    let obs := reading y o (initial y o law)
    (cut y).policyPrior obs β 0 = y.policyPrior (fun _ => o) β 0 ∧
    (cut y).policyPosterior obs β 0 = y.policyPosterior (fun _ => o) β 0 ∧
    (cut y).actionMass obs β 0 y.horizon_pos = y.actionMass (fun _ => o) β 0 y.horizon_pos := by
  have post := funext fun p => (hard y o pos zero (initial y o law) p β).2.2.symm
  refine ⟨?_, post, by unfold Trial.actionMass; rw [post]⟩
  have f (p) := (SituatedReachableStates.first y (fun _ => o) p law).1
  have g (p) := (hard y o pos zero (initial y o law) p β).1.symm.trans (f p)
  unfold Trial.policyPrior
  unfold Trial.policyPosterior at post
  simpa only [f,g] using post

local instance stateEq (x : Trial S O U T) : DecidableEq (SituatedReachableStates.Kept x) :=
  Subtype.instDecidableEq

section Click
local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩
open CascadeBuild SituatedSmallState SituatedAllowedPlans
open LifecycleClick (Action ViewOn SavedOn delivered finish)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry InHand requests)
open SituatedNoReturn (seen)

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (s : SavedOn V) (ht : 2 ≤ T) (c : ViewOn V) (fits : Catalogue V)
  (q : EndPrediction V A Empty) (t : Full V A T)
  (live : ∃ p, 0 < t.gen.E.weight p)

def states :=
  SituatedReachableStates.trial (reduced (finish s) q t) (SituatedReachableStates.model _ live)
def obs := (seen (A := A) (finish s)) 0

theorem startLaw : ∀ z, (states s q t live).gen.model.A z (obs (A := A) s) *
    (states s q t live).gen.model.q₀ z = (states s q t live).gen.model.q₀ z :=
  fun z => smallLaw _ q z.val

theorem silent : ∀ o z, (states s q t live).novelty o z = 0 := fun _ _ => rfl

variable (pref : t.gen.C = SituatedTypingChoice.preference (SituatedMissionTrial.wanted s))

include pref in
theorem prices : ∀ n z, 0 < (states s q t live).gen.C.mass n z := by
  intro n z
  change 0 < t.gen.C.mass n z
  rw [pref]
  exact div_pos (canonicalPlan_pos _ _ _) (by norm_num)

include pref in
theorem constant : ∀ n z, (states s q t live).gen.C.mass n z =
    (states s q t live).gen.C.mass 0 z := by
  intro n z
  change t.gen.C.mass n z = t.gen.C.mass 0 z
  rw [pref]
  rfl

def firstObs := reading (states s q t live) (obs s) (initial _ _ (startLaw s q t live))

include pref in
theorem normalized : (cut (states s q t live)).gen.C.IsCanonical :=
  canonical _ _ (prices s q t live pref) (constant s q t live pref) (initial _ _ (startLaw s q t live))

include pref in
theorem score (agree : Agreement (finish s) q t) (p : Policy (Move A Empty) T)
    (hp : 0 < t.gen.E.weight p) :
    (cut (states s q t live)).expectedFreeEnergy (firstObs s q t live) p 0 =
      t.expectedFreeEnergy (seen (finish s)) p 0 + ↑(∑ _i : Fin T, Real.log (Z (states s q t live))) := by
  have a := (hard _ _ (prices s q t live pref) (silent s q t live)
    (initial _ _ (startLaw s q t live)) p t.betaPrior).2.1
  have b := (SituatedReachableStates.score (SituatedReachableStates.rows (reduced (finish s) q t) live) hp
    (seen (finish s)) (smallLaw _ q)).2
  have g := congrFun agree.score p
  change (states s q t live).expectedFreeEnergy (seen (finish s)) p 0 = _ at b
  change (states s q t live).expectedFreeEnergy (seen (finish s)) p 0 =
    (cut (states s q t live)).expectedFreeEnergy (firstObs s q t live) p 0 + _ at a
  rw [g, ← b, a, add_assoc, ← EReal.coe_add]
  simp [mul_neg]

include pref in
theorem masses (agree : Agreement (finish s) q t) :
    let u := cut (states s q t live)
    let o := firstObs s q t live
    u.policyPrior o t.betaPrior 0 = t.policyPrior (seen (finish s)) t.betaPrior 0 ∧
    u.policyPosterior o t.betaPrior 0 = t.policyPosterior (seen (finish s)) t.betaPrior 0 ∧
    u.actionMass o t.betaPrior 0 t.horizon_pos =
      t.actionMass (seen (finish s)) t.betaPrior 0 t.horizon_pos := by
  have a := decision _ _ (startLaw s q t live) (prices s q t live pref) (silent s q t live) t.betaPrior
  have b := SituatedReachableStates.decision (SituatedReachableStates.rows (reduced (finish s) q t) live) (seen (finish s))
    (smallLaw _ q) t.betaPrior
  have prior : (reduced (finish s) q t).policyPrior (seen (finish s)) t.betaPrior 0 =
      t.policyPrior (seen (finish s)) t.betaPrior 0 := by
    unfold Trial.policyPrior
    rw [agree.score]
    rfl
  exact ⟨a.1.trans (b.1.trans prior), a.2.1.trans (b.2.1.trans agree.posterior.symm),
    a.2.2.trans (b.2.2.trans agree.mass.symm)⟩

/-- The comparison for the actual constructors. The expanded and split
trials both use buildTrial. Only positive plans claim a score shift. -/
def comparison :=
  let u := cut (states s q t live)
  let o := firstObs s q t live
  (∀ p, 0 < t.gen.E.weight p → u.expectedFreeEnergy o p 0 =
    t.expectedFreeEnergy (seen (finish s)) p 0 + ↑(∑ _i : Fin T, Real.log (Z (states s q t live)))) ∧
  u.policyPrior o t.betaPrior 0 = t.policyPrior (seen (finish s)) t.betaPrior 0 ∧
  u.policyPosterior o t.betaPrior 0 = t.policyPosterior (seen (finish s)) t.betaPrior 0 ∧
  u.actionMass o t.betaPrior 0 t.horizon_pos =
    t.actionMass (seen (finish s)) t.betaPrior 0 t.horizon_pos

include pref in
theorem compared (agree : Agreement (finish s) q t) : comparison s q t live :=
  ⟨score s q t live pref agree, masses s q t live pref agree⟩

theorem onBuild (good : Finset A → Finset Empty → Prop) (h : good ∅ ∅) :
    comparison s q (SituatedFitRow.buildTrial s q good ht)
      (SituatedReachableStates.handLive good h ht) :=
  compared _ _ _ _ rfl (SituatedSmallState.build _ _ _ _)

theorem onMission :
    comparison s (SituatedHandOver.forecast c fits s)
      (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht)
      (SituatedReachableStates.handLive _ (by simp [SituatedMissionTrial.allowed]) ht) :=
  compared _ _ _ _ rfl (SituatedSmallState.mission _ _ _ _ _)

def ties :=
  let u := cut (states s q t live)
  Finset.univ.filter (selects u (firstObs s q t live) t.betaPrior 0 t.horizon_pos)

include pref in
theorem tiedEq : ties s q t live = SituatedReachableStates.shortTies s q t live := by
  have a := decision _ _ (startLaw s q t live) (prices s q t live pref) (silent s q t live) t.betaPrior
  have same : (cut (states s q t live)).actionMass (firstObs s q t live) t.betaPrior 0 t.horizon_pos =
      (states s q t live).actionMass (seen (finish s)) t.betaPrior 0 t.horizon_pos := a.2.2
  unfold ties SituatedReachableStates.shortTies selects
  dsimp only
  simp only [massEq, same]
  rfl

def winners :=
  let rs := requests c s
  let ps := (SituatedNextMove.extra c s).toFinset
  if SituatedNextMove.extra c s ≠ [] then
    (ties s (SituatedSplitRow.prediction c s fits rs ps)
      (SituatedFitRow.buildTrial s (SituatedSplitRow.prediction c s fits rs ps)
        (SituatedSplitRow.allowed c s fits rs ps) ht)
      (SituatedReachableStates.handLive _ (by simp [SituatedSplitRow.allowed]) ht)).image
      (SituatedNextMove.translate (SituatedNextMove.extendedAction fits rs ps))
  else if rs = ∅ then
    (ties s (SituatedHandOver.forecast c fits s)
      (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht)
      (SituatedReachableStates.handLive _ (by simp [SituatedMissionTrial.allowed]) ht)).image
        (SituatedNextMove.translate (SituatedNextMove.typing fits))
  else
    (ties s (SituatedFitRow.prediction c fits s rs)
      (SituatedFitRow.expanded c fits s rs ht)
      (SituatedReachableStates.handLive _ (by simp [SituatedFitRow.allowed]) ht)).image
        (SituatedNextMove.translate (Sum.elim (SituatedNextMove.typing fits) (fun i => .fitRow i.val)))

set_option maxHeartbeats 800000 in
theorem winnerSet (hand : InHand c fits s) :
    winners s ht c fits = SituatedNextMove.winners c fits s ht hand := by
  rw [← SituatedSmallState.sameWinners s ht c fits hand]
  unfold winners SituatedSmallState.winners
  dsimp only
  rw [tiedEq _ _ _ _ rfl, tiedEq _ _ _ _ rfl, tiedEq _ _ _ _ rfl]
  simp only [SituatedReachableStates.tiedEq, SituatedAllowedRecord.bothTiesEq]

def choose :=
  if delivered s then Action.done else
    (SituatedNextMove.first (SituatedNextMove.ordered c s)
      ((winners s ht c fits).biUnion fun u => match u with | none => ∅ | some a => {a})).getD
      (SituatedNextMove.handOver c s)

theorem choice (hand : InHand c fits s) :
    choose s ht c fits = SituatedNextMove.choose c fits s ht hand := by
  rw [choose, winnerSet s ht c fits hand]
  rfl

end Click

/-- Calculated by phase for the seven-entry, eight-order example of
SituatedReachableStates.sevenKept, with disjoint nonempty yields. Two
adequacy readings per last entry, one reading per just-handed set, and
one per done set and finish. The arithmetic is not an outcome bijection.
This is the earlier menu, before the complete-typing rule. -/
theorem seven :
    (1 + 7 * 2^7) + 2^7 + 3^7 = (3212 : ℕ) ∧
    (1 + 2*7) + (1+7) + (1+2*7) = (38 : ℕ) := by decide

end
end DarkTower.WarMachine.SituatedReachableOutcomes
