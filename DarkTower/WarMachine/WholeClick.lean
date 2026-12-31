import DarkTower.WarMachine.SelectionRunRecord
import DarkTower.WarMachine.LifecycleClick

/-!
A new mission takes its open facts from a usable judged list, or starts
with one fact. A later list leaves the saved mission alone. The list is
judged outside the click. An adequate typing can shrink the goal and allow
delivery with an open condition unheld. This is open pending item 56.
Run selection before asking for a verdict. Only the selected row can supply
the starting mission and only its saved entry can change. The provisional
planned length limits one run and does not guarantee delivery. A mission
stopped or at length may be chosen again until layer 1 has a feasibility belief.
The hole trial ends at each choice. The next move gets the saved state,
the view with any written patterns, and the remaining length. No plan trial
runs here and no learned count carries over. Entry 13 will use the plan.
-/
namespace DarkTower.WarMachine.WholeClick
open SelectionRunRecord
open SelectionMissionField (Row atTarget)
open SelectionBenefitUnrealised (intake)
open LifecycleStart (StartInput fromRow)
open LifecycleTurn (MissionReading)
open LifecycleClick (Saved Action Verdict SavedOn ViewOn VerdictOn)
open R20Step (Target)
noncomputable section

abbrev MissionId := String
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev StoreOn (V : Type) [Fintype V] [DecidableEq V] := MissionId → Option (SavedOn V)

structure ClickInputOn (V : Type) [Fintype V] [DecidableEq V] where
  raw : Raw
  text : MissionId → MissionReading
  saved : (StoreOn V)
  view : MissionId → (ViewOn V)
  fact : MissionId → V
  conditions : MissionId → Option (LifecycleClick.JudgedList V) := fun _ => none

def startIssue (i : ClickInputOn V) (id : MissionId) : Option LifecycleClick.ListIssue :=
  match i.conditions id with
  | none => some .noList
  | some l => if (i.saved id).isSome then some .alreadySaved else l.issue (i.text id).contentHash

inductive Failure where
  | missingTarget (t : Target)
  | emptySet (id : MissionId)
  | missingPin (id : MissionId)
  | staleReading (id : MissionId)
  | wrongSavedId (id : MissionId)
  deriving DecidableEq

inductive DecisionOn (V : Type) [Fintype V] [DecidableEq V] where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (t : Target) (row : Row String) (start : StartInput)
      (before : (SavedOn V)) (view : (ViewOn V)) (action : Action)

def lookup (i : (ClickInputOn V)) (t : Target) : Option (Row String) :=
  (dispose i.raw).toOption.bind fun a => atTarget (intake a) t

def decide (i : (ClickInputOn V)) : (DecisionOn V) :=
  let r := run i.raw
  match selected r with
  | none => .noMission r
  | some t => match lookup i t with
    | none => .error r (.missingTarget t)
    | some row =>
      let text := i.text row.id
      if h : row.kind = .set [] then .error r (.emptySet row.id)
      else match row.pin with
        | none => .error r (.missingPin row.id)
        | some pin =>
          if text.source ≠ pin ∨ text.contentHash ≠ pin.sha256 then .error r (.staleReading row.id)
          else
            let x := fromRow row text h
            let s := LifecycleClick.resumeOn x (i.fact row.id) (i.saved row.id) (i.conditions row.id)
            if s.mission.entry.id ≠ row.id then .error r (.wrongSavedId row.id)
            else .work r t row x s (i.view row.id) (LifecycleClick.choose (i.view row.id) s)

/-- Fit, type, attempt, one further move. This length belongs to the run. -/
def plannedLength := 4

abbrev ReplyOn (V : Type) [Fintype V] [DecidableEq V] := (SavedOn V) → (ViewOn V) → Action → (VerdictOn V)

structure MoveOn (V : Type) [Fintype V] [DecidableEq V] where
  action : Action
  verdict : (VerdictOn V)
  before : (SavedOn V)
  after : (SavedOn V)

def step (s : (SavedOn V)) (c : (ViewOn V)) (a : Action) (v : (VerdictOn V)) : (MoveOn V) :=
  ⟨a,v,s,LifecycleClick.apply c s a v⟩

/-- ActionRunEnding has only settled and lengthReached. Here delivery and
a chosen stop differ. Entry 13 will add operator return at the stop test. -/
inductive Ending where
  | delivered
  | stopped
  | lengthReached (n : ℕ)
  deriving DecidableEq

def Ending.advance : Ending → Ending
  | .lengthReached n => .lengthReached (n+1)
  | other => other

structure TraceOn (V : Type) [Fintype V] [DecidableEq V] where
  moves : List (MoveOn V)
  last : (SavedOn V)
  view : (ViewOn V)
  ending : Ending
  listIssue : Option LifecycleClick.ListIssue := some .noList

def drive (reply : (ReplyOn V)) : ℕ → (SavedOn V) → (ViewOn V) → (TraceOn V)
  | 0,s,c => ⟨[],s,c,if LifecycleClick.delivered s then .delivered else .lengthReached 0,some .noList⟩
  | n+1,s,c =>
    if LifecycleClick.delivered s then ⟨[],s,c,.delivered,some .noList⟩ else
    let a := LifecycleClick.choose c s
    if a = .stop then ⟨[],s,c,.stopped,some .noList⟩ else
    let v := reply s c a
    let m := step s c a v
    let rest := drive reply n m.after (LifecycleClick.next c s v)
    {rest with moves := m :: rest.moves, ending := rest.ending.advance}

@[simp] theorem driveIssue (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) :
    (drive reply n s c).listIssue = some .noList := by
  induction n generalizing s c with
  | zero => rfl
  | succ n ih =>
    rw [drive]
    dsimp only
    split
    · rfl
    split
    · rfl
    exact ih _ _

def saveMoves (st : (StoreOn V)) (id : MissionId) (ms : List (MoveOn V)) :=
  ms.foldl (fun saved m => Function.update saved id (some m.after)) st

/-- Replay the given verdicts on one mission, without reselecting it. -/
def replay (id : MissionId) : List (VerdictOn V) → (StoreOn V) → (SavedOn V) → (ViewOn V) → (StoreOn V) × (SavedOn V) × (ViewOn V)
  | [],st,s,c => (st,s,c)
  | v::vs,st,s,c =>
    let z := LifecycleClick.click c s v
    replay id vs (Function.update st id (some z)) z (LifecycleClick.next c s v)

theorem replay_prefix (reply : (ReplyOn V)) (id : MissionId) (n k : ℕ) (s : (SavedOn V))
    (c : (ViewOn V)) (st : (StoreOn V)) :
    let ms := (drive reply n s c).moves.take k
    (replay id (ms.map MoveOn.verdict) st s c).1 = saveMoves st id ms := by
  induction n generalizing k s c st with
  | zero => simp [drive,replay,saveMoves]
  | succ n ih =>
    cases k with
    | zero => simp [replay,saveMoves]
    | succ k =>
      rw [drive]
      dsimp only
      split
      · rfl
      split
      · rfl
      exact ih k _ _ _

theorem untouched (st : (StoreOn V)) (id other : MissionId) (ne : other ≠ id) (ms : List (MoveOn V)) :
    saveMoves st id ms other = st other := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih => rw [saveMoves,List.foldl_cons,← saveMoves,ih,Function.update_of_ne ne]

theorem bounded (reply : (ReplyOn V)) (n : ℕ) (s : (SavedOn V)) (c : (ViewOn V)) :
    let t := drive reply n s c
    t.moves.length ≤ n ∧
    (t.ending = .delivered ↔ LifecycleClick.delivered t.last = true) ∧
    (t.ending = .stopped ↔ LifecycleClick.delivered t.last = false ∧ t.moves.length < n ∧
      LifecycleClick.choose t.view t.last = .stop) ∧
    (t.ending = .lengthReached n ↔ LifecycleClick.delivered t.last = false ∧ t.moves.length = n) := by
  induction n generalizing s c with
  | zero => cases h : LifecycleClick.delivered s <;> simp [drive,h]
  | succ n ih =>
    rw [drive]
    dsimp only
    split
    · simp_all
    split
    · simp_all
    · dsimp only
      generalize h : drive reply n _ _ = t
      have z := ih (step s c (LifecycleClick.choose c s) (reply s c (LifecycleClick.choose c s))).after
        (LifecycleClick.next c s (reply s c (LifecycleClick.choose c s)))
      rw [h] at z
      cases he : t.ending <;> simp [Ending.advance,he] at z ⊢
      all_goals exact z

theorem lengthExact (reply : (ReplyOn V)) (n m : ℕ) (s : (SavedOn V)) (c : (ViewOn V))
    (h : (drive reply n s c).ending = .lengthReached m) : m = n := by
  induction n generalizing m s c with
  | zero => simp [drive] at h; split at h <;> simp_all
  | succ n ih =>
    rw [drive] at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · contradiction
    dsimp only at h
    generalize he : (drive reply n _ _).ending = e at h
    cases e <;> simp [Ending.advance] at h
    exact h.symm.trans (congrArg Nat.succ (ih _ _ _ he))

theorem shortStop (reply : (ReplyOn V)) (n : ℕ) (s : (SavedOn V)) (c : (ViewOn V))
    (short : (drive reply n s c).moves.length < n)
    (openRow : LifecycleClick.delivered (drive reply n s c).last = false) :
    (drive reply n s c).ending = .stopped ∧
    LifecycleClick.choose (drive reply n s c).view (drive reply n s c).last = .stop := by
  have b := bounded reply n s c
  cases h : (drive reply n s c).ending with
  | delivered => simp [b.2.1.mp h] at openRow
  | stopped => exact ⟨rfl,(b.2.2.1.mp h).2.2⟩
  | lengthReached m =>
    rw [lengthExact reply n m s c h] at h
    exact (short.ne (b.2.2.2.mp h).2).elim

theorem emptyLast (reply : (ReplyOn V)) (n : ℕ) (s : (SavedOn V)) (c : (ViewOn V))
    (h : (drive reply n s c).moves.isEmpty) : (drive reply n s c).last = s := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [drive] at h ⊢
    dsimp only at h ⊢
    by_cases d : LifecycleClick.delivered s
    · simp [d]
    by_cases a : LifecycleClick.choose c s = .stop
    · simp [d,a]
    · simp [d,a] at h

theorem savedLast (reply : (ReplyOn V)) (n : ℕ) (s : (SavedOn V)) (c : (ViewOn V)) (st : (StoreOn V)) (id : MissionId) :
    let t := drive reply n s c
    saveMoves st id t.moves = if t.moves.isEmpty then st else Function.update st id (some t.last) := by
  induction n generalizing s c st with
  | zero => rfl
  | succ n ih =>
    rw [drive]
    dsimp only
    split
    · rfl
    split
    · rfl
    simp only [saveMoves,List.foldl_cons,List.isEmpty_cons,if_false,Bool.false_eq_true]
    rw [← saveMoves,ih]
    split
    · rename_i h
      rw [emptyLast _ _ _ _ h]
    · simp

inductive ClickRecordOn (V : Type) [Fintype V] [DecidableEq V] where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (id : MissionId) (action : Action) (trace : (TraceOn V))

def complete (d : (DecisionOn V)) (reply : (ReplyOn V))
    (issue : MissionId → Option LifecycleClick.ListIssue := fun _ => some .noList) : (ClickRecordOn V) :=
  match d with
  | .noMission r => .noMission r
  | .error r e => .error r e
  | .work r _ row _ s view a =>
    let trace := drive reply plannedLength s view
    .work r row.id a {trace with listIssue := issue row.id}

def click (i : (ClickInputOn V)) (reply : (ReplyOn V)) := complete (decide i) reply (startIssue i)

/-- The checkpoint after k moves, or the final store if the run ended sooner. -/
def storeAt (st : (StoreOn V)) (record : (ClickRecordOn V)) (k : ℕ) : (StoreOn V) :=
  match record with
  | .work _ id _ t => saveMoves st id (t.moves.take k)
  | _ => st

def store' (i : (ClickInputOn V)) (reply : (ReplyOn V)) : (StoreOn V) :=
  storeAt i.saved (click i reply) plannedLength

theorem click_total (i : (ClickInputOn V)) (v : (ReplyOn V)) : ∃ w, click i v = w := ⟨_, rfl⟩

inductive Case where
  | noMission | error (why : Failure) | work (id : MissionId) (a : Action)

def DecisionOn.kind : (DecisionOn V) → Case
  | .noMission _ => .noMission
  | .error _ e => .error e
  | .work _ _ row _ _ _ a => .work row.id a

def ClickRecordOn.kind : (ClickRecordOn V) → Case
  | .noMission _ => .noMission
  | .error _ e => .error e
  | .work _ id a _ => .work id a

theorem exactly_one (i : (ClickInputOn V)) (v : (ReplyOn V)) :
    ∃! c, (click i v).kind = c ∧ (decide i).kind = c := by
  have eq : (click i v).kind = (decide i).kind := by
    unfold click
    cases decide i <;> rfl
  exact ⟨_, ⟨eq,rfl⟩, fun _ h => h.2.symm⟩

theorem noMission (i : (ClickInputOn V)) (v : (ReplyOn V)) (h : selected (run i.raw) = none) :
    click i v = .noMission (run i.raw) ∧ store' i v = i.saved := by
  have e : click i v = .noMission (run i.raw) := by simp [click, decide, h, complete]
  exact ⟨e, by rw [store',e]; rfl⟩

theorem failed (i : (ClickInputOn V)) (v : (ReplyOn V)) {r : RunRecord} {why : Failure}
    (h : decide i = .error r why) : click i v = .error r why ∧ store' i v = i.saved := by
  simp [store',click,h,complete,storeAt]

theorem others_untouched (i : (ClickInputOn V)) (v : (ReplyOn V)) (id : MissionId)
    (h : ∀ a, (click i v).kind ≠ .work id a) : store' i v id = i.saved id := by
  unfold store' storeAt
  cases e : click i v with
  | noMission | error => rfl
  | work r j a _ =>
    have ne : id ≠ j := by intro eq; subst j; exact h a (by rw [e]; rfl)
    exact untouched _ _ _ ne _

theorem checkpoint (i : (ClickInputOn V)) (v : (ReplyOn V)) {r t row x s c a}
    (h : decide i = .work r t row x s c a) (k : ℕ) :
    let ms := (drive v plannedLength s c).moves.take k
    storeAt i.saved (click i v) k = (replay row.id (ms.map MoveOn.verdict) i.saved s c).1 ∧
    ∀ other ≠ row.id, storeAt i.saved (click i v) k other = i.saved other := by
  rw [click,h,complete,storeAt]
  exact ⟨(replay_prefix _ _ _ _ _ _ _).symm,fun other ne => untouched _ _ _ ne _⟩

theorem chosen_is_layer1 (i : (ClickInputOn V)) {r t row x s c a}
    (h : decide i = .work r t row x s c a) :
    r = run i.raw ∧ selected r = some t ∧ lookup i t = some row ∧
    x.id = row.id ∧ s = LifecycleClick.resumeOn x (i.fact row.id) (i.saved row.id) (i.conditions row.id) ∧ a = LifecycleClick.choose (i.view row.id) s ∧ c = i.view row.id := by
  unfold decide at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, by assumption, by assumption, rfl, rfl, rfl,rfl⟩

theorem worked (i : (ClickInputOn V)) (v : (ReplyOn V)) {r id a u}
    (h : click i v = .work r id a u) :
    r = run i.raw ∧ ∃ t row, selected r = some t ∧ lookup i t = some row ∧ row.id = id := by
  unfold click at h
  cases d : decide i with
  | noMission | error => rw [d] at h; cases h
  | work r' t row x before view act =>
    rw [d] at h
    cases h
    have e := chosen_is_layer1 i d
    exact ⟨e.1, t, row, e.2.1, e.2.2.1, rfl⟩

abbrev Store := StoreOn Unit
abbrev ClickInput := ClickInputOn Unit
abbrev Decision := DecisionOn Unit
abbrev Reply := ReplyOn Unit
abbrev Move := MoveOn Unit
abbrev Trace := TraceOn Unit
abbrev ClickRecord := ClickRecordOn Unit
abbrev Decision.work := @DecisionOn.work Unit _ _
abbrev ClickRecord.kind (c : ClickRecord) := ClickRecordOn.kind c
@[simp] theorem ClickRecordOn.kindError (r : RunRecord) (why : Failure) :
    (ClickRecordOn.error r why : ClickRecordOn V).kind = .error why := rfl
abbrev Decision.error := @DecisionOn.error Unit _ _
abbrev Move.action := @MoveOn.action Unit _ _
abbrev Move.verdict := @MoveOn.verdict Unit _ _

namespace Example
open SelectionMissionField.Example (a b e pin pub)
open SelectionSurvivors SelectionGOverCascades
open SelectionBenefitRequired.Example (G)
open SelectionLiveInputs.Example (stop)
open SelectionExpandedExplanation.Example (temp)

def raw : Raw := { SelectionRunRecord.Example.one with
  pub := { pub with candidates := ["e","a","b"], sources := ["a","b","e"].map (·,pin) }
  roster := [e,a,b]
  draw := none
  budget := 39 }

def account : Account :=
  [⟨a,.old (.old .candidate),["x"]⟩, ⟨b,.old .noBenefitStated,[]⟩, ⟨e,.old (.old .delivered),[]⟩]

theorem disposed3 : dispose raw = .ok account := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    raw, pub, a,b,e,SelectionMissionField.Example.row, Row.id, List.map_cons, List.map_nil,
    List.insertionSort, List.foldr_cons, List.foldr_nil, List.orderedInsert, String.le_iff_toList_le]
  rfl

abbrev m := menu raw account
abbrev y := expand m

theorem profile3 (d : SelectionStepLists.StepCode SelectionFieldReading.Example.lib)
    (h : d.pattern = (code account).pattern) (ho : d.order = (code account).order) :
    SelectionCandidateReading.profiles d m.facts m.field = [[0]] := by
  rw [SelectionCandidateReading.profiles]
  have e : m.field.map (SelectionCandidateReading.profile d m.facts) =
      m.field.map (SelectionCandidateReading.profile (code account) m.facts) := by
    congr 1
    funext c
    simp [SelectionCandidateReading.profile,SelectionFieldReading.active,h,ho]
  rw [e, show m.field.map (SelectionCandidateReading.profile (code account) m.facts) =
    [[0]] by decide +kernel]
  simp

theorem shape : (cs account).map (fun c => c.units.image (·.pattern)) = [{0}] := by
  have h : cs account = SelectionCandidateReading.rows SelectionFieldReading.Example.code
      SelectionBenefitUnrealised.Example.facts' SelectionBenefitUnrealised.Example.field' := by
    unfold cs SelectionCandidateReading.rows SelectionCandidateReading.raw
    rw [SelectionBenefitUnrealised.Example.profilesNow.2,
      show SelectionCandidateReading.profiles (code account) (SelectionMissionField.facts (intake account))
        (SelectionMissionField.field (intake account)) = [[0]] from profile3 _ rfl rfl]
    rfl
  rw [h, SelectionBenefitUnrealised.Example.shape]
  exact SelectionBenefitRequired.Example.shape

theorem pairs3 : (pairs m).map (fun z => (z.1.val,z.2)) = [(0,1)] := by
  have n : (cs account).length = 1 := by simpa using congrArg List.length shape
  have h : ∀ i, bestTied m i = [1] := by
    intro i
    have p := congrFun (SelectionRunRecord.Example.polEq account shape) i
    have hs : survivors m i = [⟨1,1⟩] := by
      unfold survivors
      rw [show m.policies i = SelectionBenefitScore.policy from p]
      rfl
    have k : lastKey m i = fun _ _ => True := by
      unfold lastKey
      rw [show m.policies i = SelectionBenefitScore.policy from p]
      rfl
    simp [bestTied,hs,k,Finset.sort_singleton]
  simp only [pairs,h, List.map_flatMap, List.map_cons, List.map_nil]
  change (List.finRange (cs account).length).flatMap (fun i => [(i.val,1)]) = _
  rw [n]
  rfl

theorem cost3 : work m (code account) = 39 := by
  have h : (pairs m).length = 1 := by simpa using congrArg List.length pairs3
  rw [SelectionRunRecord.Example.workEq, work, h]
  have hw : SelectionBoundedChoice.work SelectionFieldReading.Example.code m.facts m.field = 24 := by
    unfold SelectionBoundedChoice.work SelectionCandidateReading.work
    have hc := profile3 SelectionFieldReading.Example.code rfl rfl
    rw [SelectionCandidateReading.constructionWork, hc]
    rw [SelectionCandidateReading.rows, SelectionCandidateReading.raw, hc]
    rw [show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel]
    exact (by rw [show m.field.length = 1 from rfl]; decide +kernel)
  rw [hw, show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel]
  decide +kernel

theorem score3 (j : Fin (N m)) : SelectionCascadeTrial.score y j = some (.ok G) := by
  rw [SelectionCascadeTrial.score, scoreAt]
  have e := List.get_mem (pairs m) j
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) e
  rw [pairs3, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get j).1
  unfold SelectionSurvivors.atTarget targetPolicy
  rw [show m.policies ((pairs m).get j).1 = SelectionBenefitScore.policy from p, (Prod.mk.inj h).2]
  have read : m.reading ("a",.inl "x") = some R1ThreeAxesWitness.uniform := by
    rfl
  unfold SelectionCascadeScores.scorePolicy
  dsimp only
  rw [show (R20Step.cascadePick _ _ _).map (·.target) = some 1 from rfl]
  rw [show (some 1).bind m.link = some ("a",.inl "x") from rfl]
  simp only [read, Option.map_some]
  change some (SelectionBenefitScore.benefitScore SelectionBenefitScore.policy {SelectionToken.ready}
    (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (SelectionR1.belowMass_mem _).1
    (SelectionR1.belowMass_mem _).2 .focused 1 SelectionBenefitScore.pref) = _
  rw [SelectionBenefitScore.score, SelectionMissionReading.priorQ]
  rfl

def used : RunRecord → Option SelectionDraw.Draw
  | .finished _ _ _ _ rec => SelectionExpandedExplanation.used rec.outcome
  | _ => none

theorem result3 : (selected (run raw) = some 1 ∧ used (run raw) = none) ∧
    SelectionRunRecord.stop raw account = .ok stop := by
  classical
  have hs : SelectionRunRecord.stop raw account = .ok stop :=
    SelectionRunRecord.Example.stopOk _ _ rfl
  have runEq := (finishValid raw account disposed3 (by decide +kernel) hs).1
  refine ⟨?_,hs⟩
  have chosen : SelectionExpandedExplanation.chosen (liveRun m (code account) temp none 39) = some 1 ∧
      SelectionExpandedExplanation.used (liveRun m (code account) temp none 39) = none := by
    rw [sameWithin _ _ _ _ _ cost3.le hs]
    have n : N m = 1 := by simpa using congrArg List.length pairs3
    letI : NeZero (N m) := ⟨by omega⟩
    let j : Fin (N m) := ⟨0, by omega⟩
    have one (i : Fin (N m)) : i = j := by apply Fin.ext; change i.val = 0; omega
    have ok : SelectionCascadeTrial.Admitted y := fun i => ⟨_,score3 i⟩
    have win : SelectionDecision.eligible y stop j :=
      ⟨by rw [forced]; rfl, G, score3 j, SelectionLiveInputs.Example.lower⟩
    have tie : SelectionDecision.tied y (keys m) ok (DarkTower.AIF.Habit.uniform _) temp stop =
        {SelectionDecision.key y (keys m) j} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩
      · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,win,
          fun i _ => by rw [one i]⟩,rfl⟩
      · intro k hk
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
        rw [one i]
    rw [SelectionDecision.run, dif_neg (show N m ≠ 0 by omega), dif_pos ok, SelectionDecision.decide,
      if_neg (show y.field ≠ [] from List.cons_ne_nil _ _),
      if_neg (not_not.mpr (show ∃ i, SelectionDecision.eligible y stop i from ⟨j,win⟩)), tie]
    simp [SelectionDecision.drawAt,receipt,SelectionExpandedExplanation.chosen,SelectionExpandedExplanation.used,SelectionDecision.key,forced]
    have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) (List.get_mem (pairs m) j)
    rw [pairs3, List.mem_singleton] at h
    exact (Prod.mk.inj h).2
  rw [runEq]
  exact chosen

def fixtureView (id : String) : LifecycleClick.View :=
  LifecycleClick.seen ⟨id,⟨pin,pin.sha256,"receipt"⟩,.none,by decide⟩
def input3 (st : Store) : ClickInput := ⟨raw, fun _ => ⟨pin,pin.sha256,"receipt"⟩, st,fixtureView,fun _ => (),fun _ => none⟩
def x := fromRow a ((input3 (fun _ => none)).text "a") (by decide)
def q := "The checker rejects empty names and accepts x"
def v₀ := LifecycleClick.fitReply x q
def v₁ : Verdict := LifecycleClick.proposal x q .adequate
def v₂ : Verdict := .fill q (LifecycleClick.evidence .passingWitness)
def i₁ := input3 (fun _ => none)
def i₂ := input3 (Function.update i₁.saved "a" (some (LifecycleClick.first x q)))
def i₃ := input3 (Function.update i₂.saved "a" (some (LifecycleClick.second x q)))
def replies : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => v₂

theorem found3 (st : Store) : lookup (input3 st) 1 = some a := by
  simp [lookup, input3, disposed3]
  rfl

theorem handoff (st : Store) (z : Saved) (h : LifecycleClick.resume x (st "a") = z)
    (id : z.mission.entry.id = "a") :
    decide (input3 st) = .work (run raw) 1 a x z (fixtureView "a") (LifecycleClick.choose (fixtureView "a") z) := by
  unfold decide
  dsimp only
  simp only [show (input3 st).raw = raw from rfl, result3.1.1, found3]
  dsimp only [input3]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  change (if (LifecycleClick.resume x (st "a")).mission.entry.id ≠ "a" then _
    else Decision.work (run raw) 1 a x (LifecycleClick.resume x (st "a"))
      (fixtureView "a") (LifecycleClick.choose (fixtureView "a") (LifecycleClick.resume x (st "a")))) = _
  rw [h, id]
  simp

def fitStep := step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀
def typeStep := step (LifecycleClick.fitted x q) (LifecycleClick.seen x)
  (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁

theorem firstSteps : fitStep.after = LifecycleClick.fitted x q ∧ typeStep.after = LifecycleClick.first x q := by
  constructor
  · rw [LifecycleClick.fitted,LifecycleClick.click,(LifecycleClick.run_two x q).1.1]; rfl
  · rw [LifecycleClick.first,LifecycleClick.click,(LifecycleClick.typedChoice x q).1]; rfl

theorem firstMoves (v : Reply) (f : v (LifecycleClick.resume x none) (LifecycleClick.seen x) fitStep.action = v₀)
    (t : v (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action = v₁) :
    click i₁ v = .work (run raw) "a" (.fitRow "initial")
      (let z := drive v 2 (LifecycleClick.first x q) (LifecycleClick.seen x)
       {z with moves := fitStep :: typeStep :: z.moves, ending := z.ending.advance.advance, listIssue := some .noList}) := by
  rw [click,i₁,handoff _ (LifecycleClick.resume x none) rfl rfl,complete,
    show fixtureView "a" = LifecycleClick.seen x from rfl,(LifecycleClick.run_two x q).1.1]
  have openRow : LifecycleClick.delivered (LifecycleClick.resume x none) = false := LifecycleClick.freshOpen x ()
  have still : LifecycleClick.delivered (LifecycleClick.fitted x q) = false := by
    rw [LifecycleClick.fittedOne]
    exact openRow
  change v (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") = v₀ at f
  change v (LifecycleClick.fitted x q) (LifecycleClick.seen x)
    (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) = v₁ at t
  simp only [show plannedLength = 4 from rfl,drive,openRow,Bool.false_eq_true,if_false,
    (LifecycleClick.run_two x q).1.1,show Action.fitRow "initial" ≠ .stop by decide,f,
    show step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ = fitStep from rfl,firstSteps.1,LifecycleClick.next,LifecycleClick.proposed,
    LifecycleClick.keys,List.map_nil,List.nil_append,still,(LifecycleClick.typedChoice x q).1,
    show Action.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)) ≠ .stop by decide,t,
    show step (LifecycleClick.fitted x q) (LifecycleClick.seen x)
      (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁ = typeStep from rfl,firstSteps.2]
  rfl

theorem fixture_click1 :
    click i₁ replies = .work (run raw) "a" (.fitRow "initial")
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂],
       LifecycleClick.second x q, LifecycleClick.seen x, .delivered,some .noList⟩ ∧
    storeAt i₁.saved (click i₁ replies) 2 = i₂.saved ∧ store' i₁ replies = i₃.saved := by
  have t := LifecycleClick.run_two x q
  have finish : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂).after =
        LifecycleClick.second x q := by rw [LifecycleClick.second,LifecycleClick.click,t.2.2.2.2.1.1]; rfl
  have eq : click i₁ replies = .work (run raw) "a" (.fitRow "initial")
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂],
       LifecycleClick.second x q, LifecycleClick.seen x, .delivered,some .noList⟩ := by
    rw [firstMoves replies rfl rfl]
    simp only [drive,t.2.2.2.1,Bool.false_eq_true,if_false,t.2.2.2.2.1.1,
      show Action.attemptFill "initial" ≠ .stop by decide,replies,finish,
      LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,List.map_nil,List.nil_append,t.2.2.2.2.2.2]
    rfl
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    simp [storeAt,saveMoves,firstSteps.2,i₂,input3]
  · rw [store',eq]
    simp [storeAt,saveMoves,show plannedLength = 4 from rfl,finish,i₃,i₂,input3]

theorem fixture_click2 : i₂.saved "a" = some (LifecycleClick.first x q) ∧
    i₃.saved "a" = some (LifecycleClick.second x q) := by
  simp [i₂,i₃,input3]

theorem fixture_click3 (v : Reply) :
    click i₃ v = .work (run raw) "a" .done
      ⟨[],LifecycleClick.second x q,fixtureView "a",.delivered,some .noList⟩ ∧ store' i₃ v = i₃.saved := by
  have t := LifecycleClick.run_two x q
  have eq : click i₃ v = .work (run raw) "a" .done
      ⟨[],LifecycleClick.second x q,fixtureView "a",.delivered,some .noList⟩ := by
    rw [click,i₃,handoff _ (LifecycleClick.second x q)
      (by change LifecycleClick.resume x (i₃.saved "a") = _; rw [fixture_click2.2]; rfl)
      (by rw [t.2.2.2.2.2.1]; rfl)]
    rw [(LifecycleClick.done_stays (fixtureView "a") _ t.2.2.2.2.2.2 .nothing).1]
    simp [complete,show plannedLength = 4 from rfl,drive,t.2.2.2.2.2.2]
    exact ⟨rfl,rfl⟩
  exact ⟨eq,by rw [store',eq]; rfl⟩

def bad : Verdict := .fill q (LifecycleClick.evidence .recordedMismatch)
def misses : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => bad
def tried := LifecycleClick.click (LifecycleClick.seen x) (LifecycleClick.first x q) bad

theorem failedRun :
    click i₁ misses = .work (run raw) "a" (.fitRow "initial")
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad],
       tried, LifecycleClick.seen x, .stopped,some .noList⟩ ∧
    LifecycleClick.prior tried (.attemptFill "initial") = 1/10 ∧
    LifecycleClick.choose (LifecycleClick.seen x) tried = .stop := by
  have t := LifecycleClick.run_two x q
  have fail := LifecycleClick.run_failed_fill x q
  have again : LifecycleClick.delivered tried = false := by
    rw [tried,bad,fail.1]
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  have finish : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      tried := by rw [tried,LifecycleClick.click,t.2.2.2.2.1.1]; rfl
  refine ⟨?_,by rw [tried,bad,fail.1]; rfl,fail.2.1⟩
  rw [firstMoves misses rfl rfl]
  simp only [drive,t.2.2.2.1,Bool.false_eq_true,if_false,t.2.2.2.2.1.1,
    show Action.attemptFill "initial" ≠ .stop by decide,misses,finish,
    LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,List.map_nil,List.nil_append,
    again,show LifecycleClick.choose (LifecycleClick.seen x) tried = .stop from fail.2.1,if_true]
  rfl

def emptyView : LifecycleClick.View := ⟨"",x.text.contentHash,[]⟩
def emptyReply : Reply := fun _ _ _ => .supply []

theorem emptySupply (n : ℕ) (l : List LifecycleClick.Entry)
    (asked : LifecycleClick.needsWrite "initial" emptyView.textHash l.reverse = true) :
    let t := drive emptyReply n (LifecycleClick.state x .untyped (1/2) l) emptyView
    t.moves.map Move.action = List.replicate n (.writePattern "initial") ∧
    t.ending = .lengthReached n ∧ t.last.trail.length = l.length + n := by
  have openRow (l : List LifecycleClick.Entry) : LifecycleClick.delivered (LifecycleClick.state x .untyped (1/2) l) = false := by
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
  induction n generalizing l with
  | zero => rw [drive,if_neg (fun h => Bool.false_ne_true ((openRow l).symm.trans h))]; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have choose : LifecycleClick.choose emptyView (LifecycleClick.state x .untyped (1/2) l) =
        .writePattern "initial" := by
      apply (LifecycleClick.askChoice emptyView x l _ _ rfl rfl).1
      have empty : LifecycleClick.fitsInHand emptyView (LifecycleClick.state x .untyped (1/2) l)
          (LifecycleStart.row x) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro e he
        cases e <;> try rfl
        rename_i f d
        cases d <;> try rfl
        simp [LifecycleClick.listedPattern,emptyView]
      rw [LifecycleClick.offer,empty]
      simp [LifecycleClick.state,LifecycleStart.row,asked]
    simp only [drive,openRow l,Bool.false_eq_true,if_false,choose,show Action.writePattern "initial" ≠ .stop by decide,
      emptyReply,step,LifecycleClick.apply,LifecycleClick.additions,List.filterMap_nil,if_true,
      LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,List.map_nil,List.nil_append]
    have t := ih (l ++ [.rejected (.writePattern "initial") .noUsablePattern (.supply [])])
      (by simpa [LifecycleClick.needsWrite] using asked)
    dsimp only at t
    rw [List.length_append,List.length_singleton] at t
    refine ⟨by rw [List.map_cons,List.replicate_succ]; exact congrArg (List.cons _) t.1,congrArg Ending.advance t.2.1,?_⟩
    exact t.2.2.trans (by omega)

def offered (n : ℕ) := {LifecycleClick.pattern x with patternId := toString n, patternHash := toString n}
def four := [offered 0,offered 1,offered 2,offered 3]
def fourView : LifecycleClick.View := ⟨LifecycleClick.passage,x.text.contentHash,LifecycleClick.keys four⟩
def decline (n : ℕ) : Verdict := .fit [(offered n,q,.doesNot)]
def declines : Reply := fun s _ _ => decline s.trail.length
def declined (n : ℕ) : LifecycleClick.Entry := .fitted (LifecycleClick.note (offered n) q (offered n).judge .doesNot) .doesNot
def declinedState (n : ℕ) := LifecycleClick.state x .untyped (1/2) ((List.range n).map declined)

theorem declineStep (n : ℕ) (h : n < 4) :
    let s := declinedState n
    LifecycleClick.delivered s = false ∧ LifecycleClick.choose fourView s = .fitRow "initial" ∧
    LifecycleClick.apply fourView s (.fitRow "initial") (declines s fourView (.fitRow "initial")) =
      declinedState (n+1) := by
  dsimp only
  constructor
  · simp [declinedState,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  constructor
  · apply (LifecycleClick.askChoice _ _ _ _ _ rfl rfl).1
    have noFit : LifecycleClick.fitsInHand fourView (declinedState n) (LifecycleStart.row x) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro e he
      simp [declinedState,LifecycleClick.state] at he
      obtain ⟨i,_,rfl⟩ := he
      rfl
    have noWrite : LifecycleClick.needsWrite "initial" fourView.textHash ((List.range n).map declined).reverse = false := by
      clear noFit h
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ,List.map_append,List.reverse_append]; exact ih
    unfold declinedState at noFit
    rw [LifecycleClick.offer,noFit]
    simp [LifecycleClick.state,LifecycleStart.row,noWrite]
  · have old : (offered n).patternHash ∉ LifecycleClick.answered "initial" fourView.textHash (declinedState n) := by
      simp [LifecycleClick.answered,LifecycleClick.refused,declinedState,LifecycleClick.state,
        List.filterMap_map,declined,LifecycleClick.note,LifecycleClick.citation,
        offered,LifecycleClick.pattern,LifecycleClick.patternOn,fourView]
    have listed : LifecycleClick.listedPattern fourView "initial" (offered n) := by
      refine ⟨rfl,rfl,List.mem_map_of_mem (show offered n ∈ four from ?_)⟩
      interval_cases n <;> simp [four]
    have len : (declinedState n).trail.length = n := by simp [declinedState,LifecycleClick.state]
    rw [declines,len]
    simp only [
      decline,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,
      LifecycleClick.recordFit,if_neg old,if_neg (not_not.mpr listed)]
    simp only [declinedState,List.range_succ,List.map_append,List.map_singleton]
    rfl

theorem refusedRun :
    let t := drive declines plannedLength (LifecycleClick.resume x none) fourView
    t.moves.map Move.action = List.replicate 4 (.fitRow "initial") ∧
    t.moves.map Move.verdict = (List.range 4).map decline ∧
    LifecycleClick.answered "initial" x.text.contentHash t.last = ["0","1","2","3"] ∧
    t.ending = .lengthReached plannedLength := by
  change (drive declines 4 (declinedState 0) fourView).moves.map Move.action = _ ∧
    (drive declines 4 (declinedState 0) fourView).moves.map Move.verdict = _ ∧
    LifecycleClick.answered "initial" x.text.contentHash (drive declines 4 (declinedState 0) fourView).last = _ ∧
    (drive declines 4 (declinedState 0) fourView).ending = _
  have a := declineStep 0 (by decide)
  have b := declineStep 1 (by decide)
  have c := declineStep 2 (by decide)
  have d := declineStep 3 (by decide)
  have openRow : LifecycleClick.delivered (declinedState 4) = false := by
    simp [declinedState,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  simp only [drive,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2,d.1,d.2.1,d.2.2,openRow,
    Bool.false_eq_true,if_false,show Action.fitRow "initial" ≠ .stop by decide,step,
    LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,List.map_nil,List.nil_append]
  exact ⟨rfl,rfl,by simp [LifecycleClick.answered,LifecycleClick.refused,declinedState,LifecycleClick.state,
    declined,LifecycleClick.note,LifecycleClick.citation,offered,LifecycleClick.pattern,LifecycleClick.patternOn,
    show List.range 4 = [0,1,2,3] from rfl]; decide +kernel,rfl⟩

def writtenRun : Reply := fun s _ a => match a with
  | .fitRow _ => if s.trail.isEmpty then LifecycleClick.noneAnswer x else LifecycleClick.altReply x q
  | .writePattern _ => LifecycleClick.supply x
  | .typeHole .. => LifecycleClick.retry x q
  | _ => v₂

theorem writtenThenDelivered :
    let t := drive writtenRun plannedLength (LifecycleClick.resume x none) (LifecycleClick.seen x)
    let u := drive writtenRun plannedLength t.last t.view
    t.moves.map Move.action = [.fitRow "initial",.writePattern "initial",.fitRow "initial",
      .typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x))] ∧
    t.ending = .lengthReached 4 ∧ t.view = LifecycleClick.enlarged x ∧
    LifecycleClick.choose t.view t.last = .attemptFill "initial" ∧
    u.moves.map Move.action = [.attemptFill "initial"] ∧ u.ending = .delivered := by
  let c := LifecycleClick.seen x
  let s := LifecycleClick.resume x none
  let a := LifecycleClick.click c s (LifecycleClick.noneAnswer x)
  let b := LifecycleClick.click c a (LifecycleClick.supply x)
  let d := LifecycleClick.next c a (LifecycleClick.supply x)
  let f := LifecycleClick.click d b (LifecycleClick.altReply x q)
  let e := LifecycleClick.click d f (LifecycleClick.retry x q)
  have h := LifecycleClick.writtenFit x q
  have openS : LifecycleClick.delivered s = false := LifecycleClick.freshOpen x ()
  have openA : LifecycleClick.delivered a = false := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]
    simp only [LifecycleClick.noneAnswer,LifecycleClick.apply]
    split <;> exact openS
  have openB : LifecycleClick.delivered b = false := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,h.2.1]
    simp only [LifecycleClick.supply,LifecycleClick.apply]
    split <;> exact openA
  have openF : LifecycleClick.delivered f = false := by
    rw [show f = LifecycleClick.click d b _ from rfl,LifecycleClick.click,h.2.2.2.1]
    simp only [LifecycleClick.altReply,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false]
    unfold LifecycleClick.delivered
    rw [LifecycleClick.fitKeeps]
    exact openB
  have notEmpty : b.trail.isEmpty = false := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,h.2.1]
    simp only [LifecycleClick.supply,LifecycleClick.apply]
    split <;> simp
  have first : LifecycleClick.choose c s = .fitRow "initial" := h.1
  have write : LifecycleClick.choose c a = .writePattern "initial" := h.2.1
  have fit : LifecycleClick.choose d b = .fitRow "initial" := h.2.2.2.1
  have typ : LifecycleClick.choose d f = .typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x)) :=
    h.2.2.2.2.1
  have attempt : LifecycleClick.choose d e = .attemptFill "initial" := h.2.2.2.2.2.1
  have no : LifecycleClick.delivered e = false := h.2.2.2.2.2.2.1
  have done : LifecycleClick.delivered (LifecycleClick.click d e v₂) = true := h.2.2.2.2.2.2.2
  have firstStep : (step s c (.fitRow "initial") (LifecycleClick.noneAnswer x)).after = a := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,first]; rfl
  have writeStep : (step a c (.writePattern "initial") (LifecycleClick.supply x)).after = b := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,write]; rfl
  have fitStep : (step b d (.fitRow "initial") (LifecycleClick.altReply x q)).after = f := by
    rw [show f = LifecycleClick.click d b _ from rfl,LifecycleClick.click,fit]; rfl
  have typeStep : (step f d (.typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x)))
      (LifecycleClick.retry x q)).after = e := by
    rw [show e = LifecycleClick.click d f _ from rfl,LifecycleClick.click,typ]; rfl
  have last : (step e d (.attemptFill "initial") v₂).after = LifecycleClick.click d e v₂ := by
    rw [LifecycleClick.click,attempt]; rfl
  have one : LifecycleClick.next c s (LifecycleClick.noneAnswer x) = c := by
    simp [LifecycleClick.next,first,LifecycleClick.proposed,LifecycleClick.keys]
  have two : LifecycleClick.next d b (LifecycleClick.altReply x q) = d := by
    simp [LifecycleClick.next,fit,LifecycleClick.proposed,LifecycleClick.keys]
  have three : LifecycleClick.next d f (LifecycleClick.retry x q) = d := by
    simp [LifecycleClick.next,typ,LifecycleClick.proposed,LifecycleClick.keys]
  dsimp only
  rw [show plannedLength = 4 from rfl]
  change (drive writtenRun 4 s c).moves.map Move.action = _ ∧
    (drive writtenRun 4 s c).ending = _ ∧ (drive writtenRun 4 s c).view = _ ∧
    LifecycleClick.choose (drive writtenRun 4 s c).view (drive writtenRun 4 s c).last = _ ∧
    (drive writtenRun 4 (drive writtenRun 4 s c).last (drive writtenRun 4 s c).view).moves.map Move.action = _ ∧
    (drive writtenRun 4 (drive writtenRun 4 s c).last (drive writtenRun 4 s c).view).ending = _
  simp only [drive,openS,openA,openB,openF,no,done,Bool.false_eq_true,if_false,first,write,fit,typ,attempt,
    show Action.fitRow "initial" ≠ .stop by decide,show Action.writePattern "initial" ≠ .stop by decide,
    show Action.typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x)) ≠ .stop by decide,
    show Action.attemptFill "initial" ≠ .stop by decide,writtenRun,show s.trail.isEmpty = true from rfl,
    notEmpty,if_true,firstStep,writeStep,fitStep,typeStep,last,one,two,three,
    show LifecycleClick.next c a (LifecycleClick.supply x) = d from rfl]
  exact ⟨rfl,rfl,h.2.2.1,trivial,rfl,rfl⟩


/- A saved two-fact mission. Both rows are typed and the first needs the
second, so the second is attempted first. The run takes two of four moves. -/
namespace TwoFacts
open LifecycleClick (delivered actions settled canFill waitingNeed met assumed)
open LifecycleHoleContext (held Filled)
open LifecycleHoleRows (Available)
open LifecycleStart (row)

def view : ViewOn Bool := ⟨LifecycleClick.passage,x.text.contentHash,[]⟩
def first := {row x with hole := {(row x).hole with typing := .typed q}, needs := some ["other"]}
def other := {row x with hole := {(row x).hole with id := "other", typing := .typed "Show the other fact"}}
def initial : SavedOn Bool :=
  ⟨{(LifecycleClick.fresh x true).mission with rows := [first,other], wantOf := fun i => if i = "initial" then {true} else {false}},[]⟩
def input : ClickInputOn Bool :=
  ⟨raw,i₁.text,fun id => if id = "a" then some initial else none,fun _ => view,fun id => id == "a",fun _ => none⟩
def reply : ReplyOn Bool := fun _ _ act => match act with
  | .attemptFill "other" => .fill "Show the other fact"
      {LifecycleClick.evidence .passingWitness with holeId := "other"}
  | _ => .fill q (LifecycleClick.evidence .passingWitness)

def m₁ := step initial view (.attemptFill "other") (reply initial view (.attemptFill "other"))
def m₂ := step m₁.after view (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial"))

@[local simp] theorem uncredited (m : LifecyclePlanBoundary.Mission Bool (SelectionMissionReading.Key String))
    (r : LifecycleHoleRows.Row) (h : ¬ Filled r) : ¬ LifecyclePlanBoundary.credited m r :=
  fun c => h (LifecyclePlanBoundary.creditFilled _ _ c)

theorem firstMove : delivered initial = false ∧
    LifecycleClick.choose view initial = .attemptFill "other" := by
  have openRow : delivered initial = false := by
    simp [delivered,settled,initial,first,other,row,LifecycleClick.fresh,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff]
  refine ⟨openRow,(LifecycleClick.two view _ _ openRow ?_ rfl rfl).1⟩
  simp [actions,LifecycleClick.menu,settled,initial,first,other,row,LifecycleClick.fresh,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    held,Filled,Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,met,
    assumed,List.idxOf_cons]
  exact Finset.pair_comm _ _

theorem secondMove : delivered m₁.after = false ∧
    LifecycleClick.choose view m₁.after = .attemptFill "initial" := by
  have openRow : delivered m₁.after = false := by
    simp [delivered,settled,m₁,step,reply,LifecycleClick.apply,LifecycleClick.writeFill,initial,
      first,other,row,LifecycleClick.fresh,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs]
  refine ⟨openRow,(LifecycleClick.two view _ _ openRow ?_ rfl ?_).1⟩
  simp [actions,LifecycleClick.menu,settled,m₁,step,reply,LifecycleClick.apply,LifecycleClick.writeFill,initial,
    first,other,row,LifecycleClick.fresh,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    LifecycleHoleWork.CanWork,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
    LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,waitingNeed,met]
  · exact Finset.pair_comm _ _
  · simp [LifecycleClick.prior,m₁,step,reply,LifecycleClick.apply,LifecycleClick.writeFill,initial,
      first,other,row,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs]

theorem both : delivered m₂.after = true ∧ LifecycleClick.finish m₂.after = {true,false} := by
  let s := m₂.after
  let a := {LifecycleHoleContext.fill first with belief := some (9/10)}
  let b := {LifecycleHoleContext.fill other with belief := some (9/10)}
  have one : m₁.after.mission = {initial.mission with rows := [first,b]} := by
    simp [m₁,step,reply,LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,row,
      b,LifecycleHoleContext.fill,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,LifecycleClick.update,
      LifecycleTurn.Examples.instrument]
    norm_num
  have two : s.mission = {initial.mission with rows := [a,b]} := by
    change (LifecycleClick.apply view m₁.after (.attemptFill "initial") (.fill q (LifecycleClick.evidence .passingWitness))).mission = _
    simp [LifecycleClick.apply,one,first,b,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      waitingNeed,met,settled,assumed,LifecycleHoleContext.fill,Filled,LifecycleClick.writeFill,a,
      LifecycleClick.update,LifecycleTurn.Examples.instrument]
    norm_num
  have rs : s.mission.rows = [a,b] := by rw [two]
  have cb : LifecyclePlanBoundary.credited s.mission b := by
    simp [b,other,row,LifecycleHoleContext.fill,Filled]
  have ca : LifecyclePlanBoundary.credited s.mission a := by
    apply LifecyclePlanBoundary.creditRule
    · simp [a,first,row,LifecycleHoleContext.fill,Filled]
    · intro i hi
      have eq : i = "other" := by simpa [a,first,row,LifecycleHoleContext.fill] using hi
      exact ⟨b,by simp [rs],eq.symm,.inl cb⟩
  have goals : s.mission.wantOf = initial.mission.wantOf := by rw [two]
  change delivered s = true ∧ LifecycleClick.finish s = _
  constructor
  · simp [delivered,settled,rs,ca,cb]
  · ext v
    have stated : s.mission.stated.holds = ∅ := by rw [two]; rfl
    cases v <;> simp [LifecycleClick.finish,LifecycleFirstFit.factsHeld,rs,stated,goals,initial,a,b,
      first,other,row,LifecycleHoleContext.fill,Filled]
    exact ca

theorem whole : click input reply = .work (run raw) "a" (.attemptFill "other")
    ⟨[m₁,m₂],m₂.after,view,.delivered,some .noList⟩ ∧ store' input reply "a" = some m₂.after := by
  have d : decide input = .work (run raw) 1 a x initial view (.attemptFill "other") := by
    have found : lookup input 1 = some a := found3 (fun _ => none)
    unfold decide
    dsimp only
    simp only [show input.raw = raw from rfl,result3.1.1,found]
    dsimp only [input]
    simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
      show a.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false,
      show (i₁.text "a").source = pin from rfl, show (i₁.text "a").contentHash = pin.sha256 from rfl]
    change (if initial.mission.entry.id ≠ "a" then DecisionOn.error (run raw) (.wrongSavedId "a")
      else DecisionOn.work (run raw) 1 a x initial view (LifecycleClick.choose view initial)) = _
    simp [firstMove.2,show initial.mission.entry.id = "a" from rfl]
  have eq : click input reply = .work (run raw) "a" (.attemptFill "other")
      ⟨[m₁,m₂],m₂.after,view,.delivered,some .noList⟩ := by
    rw [click,d,complete]
    change ClickRecordOn.work _ _ _ {drive reply 4 initial view with listIssue := some .noList} = _
    have next₁ : LifecycleClick.next view initial (reply initial view (.attemptFill "other")) = view := by
      simp [LifecycleClick.next,LifecycleClick.proposed,firstMove.2,LifecycleClick.keys]
    have next₂ : LifecycleClick.next view m₁.after (reply m₁.after view (.attemptFill "initial")) = view := by
      simp [LifecycleClick.next,LifecycleClick.proposed,secondMove.2,LifecycleClick.keys]
    simp only [drive,firstMove.1,firstMove.2,show Action.attemptFill "other" ≠ .stop by decide,
      Bool.false_eq_true,if_false,next₁,
      show step initial view (.attemptFill "other") (reply initial view (.attemptFill "other")) = m₁ from rfl,
      secondMove.1,secondMove.2,show Action.attemptFill "initial" ≠ .stop by decide,
      next₂,
      show step m₁.after view (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial")) = m₂ from rfl,
      both.1,if_true]
    rfl
  exact ⟨eq,by rw [store',eq]; simp [storeAt,saveMoves,plannedLength]⟩

end TwoFacts


theorem no_benefit_today (st : Store) :
    SelectionBenefitRequired.revise b .candidate = .noBenefitStated ∧
    ∀ t, selected (run (input3 st).raw) = some t → lookup (input3 st) t ≠ some b := by
  refine ⟨rfl,?_⟩
  intro t h
  have e := Option.some.inj (h.symm.trans result3.1.1)
  rw [e, found3]
  intro bad
  exact (by decide : "a" ≠ "b") (congrArg Row.id (Option.some.inj bad))

end Example
end
end DarkTower.WarMachine.WholeClick
