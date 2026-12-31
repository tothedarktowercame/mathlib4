import DarkTower.WarMachine.SelectionMissionField
import DarkTower.WarMachine.R1ThreeAxesWitness

/-!
Use a stored benefit belief or the uniform prior, then update on subsequent
records. A promised but unreadable belief refuses by name. An absent link uses
q = 1. Sets retain their members and use the prior through a separate menu key.
Joint beliefs for sets, the explanation, field-wide construction reading,
construction work, readers for the four guard flags and Q11 remain open.
-/
namespace DarkTower.WarMachine.SelectionMissionReading
open SelectionMissionField R1ThreeAxes R1ThreeAxesWitness SelectionR1
open SelectionBenefitScore SelectionGOverCascades CTauClassPreference Holes
open R20Step (Target)
noncomputable section
open scoped Classical

inductive Origin where
  | prior | stored | updated (n : ℕ) | unlinked | set
  deriving DecidableEq
structure Read (B : Type) where
  origin : Origin
  belief : Option (Belief BenefitState)
  members : List B
def Read.q {B} (r : Read B) : ℝ := r.belief.elim 1 belowMass
inductive Refusal (B : Type) where
  | unreadable (b : B) | impossible (b : B)
variable {B O : Type} (store : B → Option (Belief BenefitState)) (obs : B → List O)
  (A : ProbabilityKernel BenefitState O) (promised : B → Bool)

def readAt : Link B → Except (Refusal B) (Read B)
  | .none => .ok ⟨.unlinked, none, []⟩
  | .set bs => .ok ⟨.set, some uniform, bs⟩
  | .single b =>
    let saved := store b
    let base := saved.getD uniform
    if promised b && saved.isNone then .error (.unreadable b)
    else if (obs b).isEmpty then
      .ok ⟨if saved.isSome then .stored else .prior, some base, [b]⟩
    else if h : 0 < evid base.p A (obs b) then
      .ok ⟨.updated (obs b).length, some (update base A (obs b) h), [b]⟩
    else .error (.impossible b)

def readRow (x : Row B) :=
  (readAt store obs A promised x.kind).mapError (fun e => (x.id, e))

theorem noPrepared (k : Link B) :
    ∃ r, readAt (fun _ => none) (fun _ => []) A (fun _ => false) k = .ok r := by
  cases k <;> exact ⟨_, rfl⟩

abbrev Key (B : Type) := B ⊕ List B
def key : Link B → Option (Key B)
  | .none => none
  | .single b => some (.inl b)
  | .set bs => some (.inr bs)
def decode : Key B → Link B
  | .inl b => .single b
  | .inr bs => .set bs
variable [DecidableEq B] (xs : Ledger B)
def menuInputs : (Target → Option (Key B)) × (Key B → Option (Belief BenefitState)) :=
  (fun t => key (kind xs t), fun k =>
    (readAt store obs A promised (decode k)).toOption.bind Read.belief)

def menu {n : ℕ} (pol : Fin n → SelectionPolicy) (focus : Target)
    (rel : Target → Target → R20Step.TargetRelation) (C : Fin 1 → ProbabilityKernel Unit EndingClass) :
    SelectionCascadeTrial.Menu n (Key B) :=
  let inputs := menuInputs store obs A promised xs
  ⟨pol, field xs, facts xs, inputs.1, inputs.2, focus, rel, C, fun _ => SelectionLumped.certainChance⟩

theorem allRead {n : ℕ} (pol : Fin n → SelectionPolicy) (focus : Target)
    (rel : Target → Target → R20Step.TargetRelation) (C : Fin 1 → ProbabilityKernel Unit EndingClass)
    (h : ∀ a ∈ field xs, ∃ r, readAt store obs A promised (kind xs a.target) = .ok r)
    (i : Fin n) : (SelectionCascadeTrial.score (menu store obs A promised xs pol focus rel C) i).isSome := by
  unfold SelectionCascadeTrial.score SelectionCascadeTrial.row menu
  rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
  dsimp only [menuInputs]
  cases hp : R20Step.cascadePick (pol i).steps (fun t => (facts xs t).giraffe) (field xs) with
  | none => exact rfl
  | some a =>
    obtain ⟨r, hr⟩ := h a (R20Step.cascadePick_some_mem hp)
    simp only [Option.map_some, Option.bind_some]
    cases e : kind xs a.target
    case none => rfl
    case set => rfl
    case single =>
      rw [e] at hr
      simp only [key, decode, hr, Except.toOption]
      simp only [readAt] at hr
      split at hr <;> try contradiction
      split at hr
      · cases hr; rfl
      · split at hr <;> cases hr; rfl

theorem noPreparedMenu {n : ℕ} (pol : Fin n → SelectionPolicy) (focus : Target)
    (rel : Target → Target → R20Step.TargetRelation) (C : Fin 1 → ProbabilityKernel Unit EndingClass)
    (i : Fin n) : (SelectionCascadeTrial.score
      (menu (fun _ => none) (fun _ => []) A (fun _ => false) xs pol focus rel C) i).isSome :=
  allRead _ _ A _ xs pol focus rel C (fun _ _ => noPrepared A _) i

theorem priorQ : belowMass uniform = 3/5 := by
  have hc : (Finset.univ.filter (fun x : BenefitState => x.avail = .capability)).card = 6 := by decide
  unfold belowMass availMarginal
  simp only [uniform, sum_indicator, hc]
  norm_num

theorem priorScore :
    belowMass uniform = 3/5 ∧
    SelectionCascadeScores.scorePolicy policy SelectionCascadeScores.Example.roster
      SelectionCascadeScores.Example.placed (fun _ => some ()) (fun _ => some uniform)
      1 R20Step.outerExampleRelation 1 pref =
      (some 1, some (.ok (riskTwo (3/5) (11/23) (1/23) - 1/4))) := by
  refine ⟨priorQ, ?_⟩
  rw [SelectionCascadeScores.defaultPolicy]
  change (some 1, some (benefitScore policy {.ready, .placedWork} (belowMass uniform)
    _ _ .focused 1 pref)) = _
  rw [SelectionCascadeScores.Example.firstPlaced, priorQ]

theorem pendingQ : belowMass (update uniform pendingReading [true] (by rw [evid_pending]; norm_num)) = 5/7 := by
  have hc : (Finset.univ.filter (fun x : BenefitState => x.avail = .capability)).card = 6 := by decide
  unfold belowMass availMarginal
  have h (x : BenefitState) :
      (if x.avail = .capability then (update uniform pendingReading [true]
        (by rw [evid_pending]; norm_num)).p x else 0) =
      (if x.avail = .capability then 1/15 * (1/4) / (7/20) else 0) := by
    simp only [update, post, lik_pending, uniform, one_div, evid_pending']
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun x _ => h x), sum_indicator, hc]
  norm_num

namespace Example
open SelectionMissionField.Example (a b c ledger)
def empty (_ : String) : Option (Belief BenefitState) := none
def quiet (_ : String) : List Bool := []
def absent (_ : String) := false
def one (id : String) := if id = "x" then [true] else []
def reads (os : String → List Bool) (t : Target) :=
  readAt empty os pendingReading absent (kind ledger t)
def showRead (os : String → List Bool) (t : Target) :=
  (reads os t).toOption.map fun r => (r.origin, r.q, r.members)

theorem initial :
    showRead quiet 1 = some (.prior, 3/5, ["x"]) ∧
    showRead quiet 2 = some (.unlinked, 1, []) ∧
    showRead quiet 3 = some (.set, 3/5, ["y","z"]) := by
  rw [← priorQ]
  exact ⟨rfl, rfl, rfl⟩

theorem observed :
    showRead one 1 = some (.updated 1, 5/7, ["x"]) ∧
    reads one 2 = reads quiet 2 ∧ reads one 3 = reads quiet 3 := by
  refine ⟨?_, rfl, rfl⟩
  change (readAt empty one pendingReading absent (.single "x")).toOption.map
    (fun r => (r.origin, r.q, r.members)) = _
  have h : 0 < evid uniform.p pendingReading [true] := by rw [evid_pending]; norm_num
  simp only [readAt, empty, absent, one, if_true, Option.getD_none, Bool.false_and,
    Bool.false_eq_true, List.isEmpty_cons, dif_pos h, if_false]
  rw [← pendingQ]
  rfl

theorem broken :
    readRow empty quiet pendingReading (fun x => x == "x") a = .error ("a", .unreadable "x") ∧
    readRow empty quiet pendingReading (fun x => x == "x") b = .ok ⟨.unlinked, none, []⟩ ∧
    readRow empty quiet pendingReading (fun x => x == "x") c = .ok ⟨.set, some uniform, ["y","z"]⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem setKey :
    (menuInputs empty quiet pendingReading absent ledger).1 3 = some (.inr ["y","z"]) ∧
    (menuInputs empty quiet pendingReading absent ledger).2 (.inr ["y","z"]) = some uniform ∧
    ∀ x, (menuInputs empty quiet pendingReading absent ledger).1 3 ≠ some (.inl x) :=
  ⟨rfl, rfl, fun _ h => by cases h⟩

theorem unlinkedScore :
    benefitScore policy {SelectionToken.ready} 1 zero_le_one le_rfl .focused 1 pref =
      .ok (riskTwo 1 (11/23) (1/23) - 1/4) :=
  SelectionBenefitScore.score 1 zero_le_one le_rfl

theorem stored (v : Belief BenefitState) :
    readAt (fun _ => some v) quiet pendingReading (fun _ => true) (.single "x") =
      .ok ⟨.stored, some v, ["x"]⟩ := rfl
end Example
end
end DarkTower.WarMachine.SelectionMissionReading
