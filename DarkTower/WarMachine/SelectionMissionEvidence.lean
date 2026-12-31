import DarkTower.WarMachine.SelectionMissionReading

/-!
Extend SelectionMissionReading.menuInputs with a stable mission id alongside
the benefit key. Provisional ruling by claude-67: each mission reads only
its own evidence. An adequate typing means pending work by interpretation.
The prior, channel, preference and score are unchanged. A shared belief for
the kind above these realisations is a possible later refinement.
-/
namespace DarkTower.WarMachine.SelectionMissionEvidence
open SelectionMissionField SelectionMissionReading R1ThreeAxes R1ThreeAxesWitness
open SelectionGOverCascades CTauClassPreference Holes
open R20Step (Target)
noncomputable section

abbrev Lookup (B : Type) := String × Key B
variable {B O : Type} (store : String → Option (Belief BenefitState)) (obs : String → List O)
  (A : ProbabilityKernel BenefitState O) (promised : String → Bool)

def readFor (id : String) : Link B → Except (Refusal String) (Read B)
  | .none => .ok ⟨.unlinked,none,[]⟩
  | .single b => (readAt store obs A promised (.single id)).map fun r =>
      ⟨r.origin,r.belief,[b]⟩
  | .set bs => if (obs id).isEmpty then .ok ⟨.set,some uniform,bs⟩ else
      (readAt (fun _ => none) obs A (fun _ => false) (.single id)).map fun r =>
        ⟨r.origin,r.belief,bs⟩

variable [DecidableEq B]

def missionInputs (xs : Ledger B) : (Target → Option (Lookup B)) × (Lookup B → Option (Belief BenefitState)) :=
  (fun t => (atTarget xs t).bind fun x => (key x.kind).map fun k => (x.id,k),
    fun k => (readFor store obs A promised k.1 (decode k.2)).toOption.bind Read.belief)

def missionMenu {n : ℕ} (xs : Ledger B) (pol : Fin n → SelectionPolicy) (focus : Target)
    (rel : Target → Target → R20Step.TargetRelation) (C : Fin 1 → ProbabilityKernel Unit EndingClass)
    (feasible : Target → SelectionLumped.Chance := fun _ => SelectionLumped.certainChance) :
    SelectionCascadeTrial.Menu n (Lookup B) :=
  let inputs := missionInputs store obs A promised xs
  ⟨pol,field xs,facts xs,inputs.1,inputs.2,focus,rel,C,feasible⟩

omit [DecidableEq B] in
theorem sameRead (id : String) (b : B) (old : B → Option (Belief BenefitState))
    (reports : B → List O) (required : B → Bool)
    (hs : store id = old b) (ho : obs id = reports b) (hp : promised id = required b) :
    (readFor store obs A promised id (.single b)).toOption =
      (readAt old reports A required (.single b)).toOption := by
  simp only [readFor,readAt,hs,ho,hp]
  split_ifs <;> rfl

omit [DecidableEq B] in
theorem singlePending (id : String) (b : B) (os : String → List Bool)
    (h : os id = [true]) (empty : store id = none) (absent : promised id = false) :
    (readFor store os pendingReading promised id (.single b)).toOption.bind Read.belief =
      some (update uniform pendingReading [true] (by rw [evid_pending]; norm_num)) := by
  have pos : 0 < evid uniform.p pendingReading [true] := by rw [evid_pending]; norm_num
  simp only [readFor,readAt,h,empty,absent,Option.getD_none,Bool.false_and,
    Bool.false_eq_true,List.isEmpty_cons,if_false,dif_pos pos]
  rfl

omit [DecidableEq B] in
theorem setPending (id : String) (bs : List B) (os : String → List Bool) (h : os id = [true]) :
    (readFor store os pendingReading promised id (.set bs)).toOption.map
      (fun r => (r.origin,r.q,r.members)) = some (.updated 1,5/7,bs) := by
  have pos : 0 < evid uniform.p pendingReading [true] := by rw [evid_pending]; norm_num
  simp only [readFor,h,readAt,List.isEmpty_cons, Bool.false_eq_true,if_false, Bool.false_and,
    Option.getD_none,dif_pos pos,Except.map,Except.toOption,Option.map_some,Read.q,Option.elim_some,pendingQ]
  rfl
end
end DarkTower.WarMachine.SelectionMissionEvidence
