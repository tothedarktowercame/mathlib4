import DarkTower.WarMachine.SelectionPolicyConstruction
import DarkTower.WarMachine.SelectionGrounding

/-!
Rank is an ascending order key read only by a cascade with that step. The pick
supplies the same score inputs as any other row. There is no rank constructor in
SelectionPattern. The example uses a supplied step list, leaving the choice of
a library slot open. So are the tie law, budget, explanation record, publication
reader and the production of a field-wide reading for construction.
-/
namespace DarkTower.WarMachine.SelectionRankEvidence
open R20Step (Target Candidate SelectionStep cascadePick applySelectionStep)
open SelectionGOverCascades SelectionCascadeTrial SelectionR1
open SelectionPolicyConstruction (Code)
open DarkTower.AIF PolicyPrecision
noncomputable section

abbrev Rank := Target → ℕ
def rankOf (facts : Target → SelectionGrounding.FieldFact) : Rank := fun t => (facts t).rank
def rankStep (r : Rank) : SelectionStep := .order fun c => (r c.target : ℚ)

/-- A caller can supply a slot. No existing pattern is designated as that slot. -/
def withRank {L : CascadeSpec.Library} (code : Code L) (slot : SelectionPattern) (r : Rank) : Code L :=
  { code with step := fun p => if p = slot then rankStep r else code.step p }

theorem rankSlot {L : CascadeSpec.Library} (code : Code L) (slot : SelectionPattern) (r : Rank) :
    (withRank code slot r).step slot = rankStep r := by simp [withRank]

theorem compiledRank {L : CascadeSpec.Library} (code : Code L) (slot : SelectionPattern)
    (r : Rank) (c : CascadeSpec.Cascade L) {p : SelectionPolicy}
    (h : SelectionPolicyConstruction.compile (withRank code slot r) c = .ok p)
    (hs : slot ∈ p.patterns) : rankStep r ∈ p.steps := by
  rw [(SelectionPolicyConstruction.ordered _ _ h).2]
  exact List.mem_map.mpr ⟨slot, hs, rankSlot code slot r⟩

theorem top (r : Rank) (f : Target → R20Step.GiraffeFacts) (xs : List Candidate)
    (ready : ∀ a ∈ xs, (f a.target).ready = true) {a : Candidate}
    (h : cascadePick [.readyGate, rankStep r] f xs = some a) :
    ∀ b ∈ xs, r a.target ≤ r b.target := by
  let le := fun (x y : Candidate) => (r x.target : ℚ) ≤ r y.target
  letI : Std.Total le := ⟨fun x y => le_total _ _⟩
  letI : IsTrans Candidate le := ⟨fun _ _ _ => le_trans⟩
  have hf : xs.filter (fun x => (f x.target).ready) = xs := List.filter_eq_self.mpr ready
  change (List.insertionSort le (xs.filter (fun x => (f x.target).ready))).head? = some a at h
  rw [hf] at h
  have hs := List.pairwise_insertionSort le xs
  intro b hb
  have mem := (List.mem_insertionSort le).mpr hb
  cases eq : List.insertionSort le xs with
  | nil => simp [eq] at h
  | cons c tail =>
    rw [eq] at h hs mem
    cases h
    rcases List.mem_cons.mp mem with rfl | hm
    · exact le_rfl
    · have hle : (r a.target : ℚ) ≤ r b.target := (List.pairwise_cons.mp hs).1 b hm
      exact_mod_cast hle

namespace Example
open SelectionCascadeScores (scorePolicy)
open SelectionCascadeScores.Example SelectionBenefitScore
open SelectionMissionScore (links ticket)
open SelectionCascadeTrial.Example (R)
def publication (swap : Bool) (t : Target) : SelectionGrounding.FieldFact :=
  ⟨.ready, 0, 0, if decide (t = 1) == swap then 2 else 1, t⟩
def ranks (swap : Bool) := rankOf (publication swap)
def ranked (r : Rank) : SelectionPolicy := ⟨policy.patterns, [.readyGate, rankStep r]⟩
def menu (r : Rank) (read : Bool → Bool) (useRank : Bool) : Menu 2 Bool :=
  ⟨![if useRank then ranked r else policy, second], roster, facts, targetLink links,
    fun b => store (read b), 1, R20Step.outerExampleRelation, pref, fun _ => SelectionLumped.certainChance⟩

theorem rankRead :
    pick (menu (ranks false) id true) 0 = some 1 ∧ pick (menu (ranks true) id true) 0 = some 2 ∧
    pick (menu (ranks false) id true) 1 = some 2 ∧ pick (menu (ranks true) id true) 1 = some 2 := by
  norm_num [pick, row, menu, scorePolicy, ranked, rankStep, ranks, rankOf, publication,
    roster, ticket, second, facts, cascadePick, R20Step.applySelectionCascade, applySelectionStep,
    R20Step.GiraffeFacts.ready]

theorem blind (r s : Rank) (read : Bool → Bool) (i : Fin 2) :
    row (menu r read false) i = row (menu s read false) i ∧
    pick (menu r read false) i = pick (menu s read false) i ∧
    score (menu r read false) i = score (menu s read false) i :=
  ⟨rfl, rfl, rfl⟩


def rankedMenu (read : Bool → Bool) := menu (ranks false) read true
def values (read : Bool → Bool) (i : Fin 2) := R (if read (decide (i = 1)) then 11/12 else 1/7) - 1/4

theorem scores (read : Bool → Bool) (i : Fin 2) :
    score (rankedMenu read) i = some (.ok (values read i)) := by
  let b := decide (i = 1)
  have hp : cascadePick ((rankedMenu read).policies i).steps (fun t => (facts t).giraffe) roster =
      some (ticket b) := by
    fin_cases i <;> norm_num [b, rankedMenu, menu, ranked, rankStep, ranks, rankOf, publication,
      roster, ticket, second, facts, cascadePick, R20Step.applySelectionCascade, applySelectionStep,
      R20Step.GiraffeFacts.ready]
  have ht : targetLink links (ticket b).target = some b := by cases b <;> rfl
  unfold SelectionCascadeTrial.score row
  rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
  dsimp only [rankedMenu,menu] at hp ⊢
  rw [hp]
  simp only [Option.map_some, Option.bind_some, ht, store]
  have hs : ((rankedMenu read).policies i).patterns = policy.patterns := by fin_cases i <;> rfl
  have he : pickEnding 1 R20Step.outerExampleRelation (some (ticket b)) = .focused := by cases b <;> rfl
  rw [he]
  have hw : ((rankedMenu read).policies i) = ⟨policy.patterns, ((rankedMenu read).policies i).steps⟩ :=
    by rw [← hs]
  dsimp only [rankedMenu,menu] at hw
  simp only [if_true] at hw ⊢
  rw [hw]
  change some (benefitScore policy {SelectionToken.ready} (belowMass (SelectionMissionScore.readings (read b)))
    (belowMass_mem _).1 (belowMass_mem _).2 .focused 1 pref) = _
  rw [SelectionBenefitScore.score]
  change _ = some (Except.ok (R (if read b then 11/12 else 1/7) - 1/4))
  cases read b <;> norm_num [R, SelectionMissionScore.readings, belowMass, SelectionMissionScore.capability, b17_below]

def valid (read : Bool → Bool) : Admitted (rankedMenu read) := fun i => ⟨_, scores read i⟩
variable (β : PolicyTemperature)
abbrev x (read : Bool → Bool) := trial (rankedMenu read) (valid read) (Habit.uniform _) β
abbrev b (read : Bool → Bool) := bel (rankedMenu read) (valid read) (Habit.uniform _) β
abbrev f (read : Bool → Bool) := free (rankedMenu read) (valid read) (Habit.uniform _) β

theorem exactValues (read : Bool → Bool) (π : Policy (Fin 2) 1) :
    (x β read).gFrom (b β read) π 0 = ↑(values read (π 0)) :=
  exactG _ _ _ _ _ (scores read _)

theorem comparison : R (11/12) - 1/4 < R (1/7) - 1/4 :=
  sub_lt_sub_right (SelectionMissionScore.minimum _ (by norm_num) (by norm_num) (by norm_num)) _

theorem rankCanLose :
    ranks false 1 < ranks false 2 ∧ pick (rankedMenu id) 0 = some 1 ∧ pick (rankedMenu id) 1 = some 2 ∧
    values id 0 = R (1/7) - 1/4 ∧ values id 1 = R (11/12) - 1/4 ∧
    values id 1 < values id 0 ∧
    (x β id).SelectsFrom (b β id) (f β id) β 0 Nat.one_pos 1 := by
  refine ⟨by decide, rankRead.1, rankRead.2.2.1, rfl, rfl, comparison, ?_⟩
  apply selected _ _ _ _ _ (scores id) (fun _ => rfl)
  intro j; fin_cases j
  · exact comparison.le
  · exact le_rfl

theorem rankCanWin :
    pick (rankedMenu (!·)) 0 = some 1 ∧ pick (rankedMenu (!·)) 1 = some 2 ∧
    values (!·) 0 = R (11/12) - 1/4 ∧ values (!·) 1 = R (1/7) - 1/4 ∧
    values (!·) 0 < values (!·) 1 ∧
    (x β (!·)).SelectsFrom (b β (!·)) (f β (!·)) β 0 Nat.one_pos 0 := by
  refine ⟨rankRead.1, rankRead.2.2.1, rfl, rfl, comparison, ?_⟩
  apply selected _ _ _ _ _ (scores (!·)) (fun _ => rfl)
  intro j; fin_cases j
  · exact le_rfl
  · exact comparison.le

theorem equalRank (r : Rank) (h : r 1 = r 2) : pick (menu r id true) 0 = some 1 := by
  norm_num [pick, row, menu, scorePolicy, ranked, rankStep, roster, ticket, facts, cascadePick,
    R20Step.applySelectionCascade, applySelectionStep, R20Step.GiraffeFacts.ready, h]
end Example
end
end DarkTower.WarMachine.SelectionRankEvidence
