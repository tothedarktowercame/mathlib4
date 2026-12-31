import DarkTower.WarMachine.SelectionRunRecord
import DarkTower.WarMachine.LifecycleClick

/-!
Run selection before asking for a verdict. Only the selected row can supply
the starting mission and only its saved entry can change. The provisional
planned length limits one run and does not guarantee delivery. A mission
stopped or at length may be chosen again until layer 1 has a feasibility belief.
Each move uses today's one-step trial. Entry 13 will use the plan's choice.
No learning from the run happens yet.
-/
namespace DarkTower.WarMachine.WholeClick
open SelectionRunRecord
open SelectionMissionField (Row atTarget)
open SelectionBenefitUnrealised (intake)
open LifecycleStart (StartInput fromRow)
open LifecycleTurn (MissionReading)
open LifecycleClick (Saved Action Verdict)
open R20Step (Target)
noncomputable section

abbrev MissionId := String
abbrev Store := MissionId → Option Saved

structure ClickInput where
  raw : Raw
  text : MissionId → MissionReading
  saved : Store
  view : MissionId → LifecycleClick.View

inductive Failure where
  | missingTarget (t : Target)
  | emptySet (id : MissionId)
  | missingPin (id : MissionId)
  | staleReading (id : MissionId)
  | wrongSavedId (id : MissionId)
  deriving DecidableEq

inductive Decision where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (t : Target) (row : Row String) (start : StartInput)
      (before : Saved) (view : LifecycleClick.View) (action : Action)

def lookup (i : ClickInput) (t : Target) : Option (Row String) :=
  (dispose i.raw).toOption.bind fun a => atTarget (intake a) t

def decide (i : ClickInput) : Decision :=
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
            let s := LifecycleClick.resume x (i.saved row.id)
            if s.mission.entry.id ≠ row.id then .error r (.wrongSavedId row.id)
            else .work r t row x s (i.view row.id) (LifecycleClick.choose (i.view row.id) s)

/-- The current plan horizon, read from SituatedTypingChoice.Forecast.Plan. -/
def horizon {U : Type} {n : ℕ} (_ : DarkTower.AIF.Policy U n) := n
def plannedLength := horizon SituatedTypingChoice.Forecast.hand

abbrev Reply := Saved → LifecycleClick.View → Action → Verdict

structure Move where
  action : Action
  verdict : Verdict
  before : Saved
  after : Saved

def step (s : Saved) (c : LifecycleClick.View) (a : Action) (v : Verdict) : Move :=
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

structure Trace where
  moves : List Move
  last : Saved
  view : LifecycleClick.View
  ending : Ending

def drive (reply : Reply) : ℕ → Saved → LifecycleClick.View → Trace
  | 0,s,c => ⟨[],s,c,if LifecycleClick.delivered s then .delivered else .lengthReached 0⟩
  | n+1,s,c =>
    if LifecycleClick.delivered s then ⟨[],s,c,.delivered⟩ else
    let a := LifecycleClick.choose c s
    if a = .stop then ⟨[],s,c,.stopped⟩ else
    let v := reply s c a
    let m := step s c a v
    let rest := drive reply n m.after (LifecycleClick.next c s v)
    {rest with moves := m :: rest.moves, ending := rest.ending.advance}

def saveMoves (st : Store) (id : MissionId) (ms : List Move) :=
  ms.foldl (fun saved m => Function.update saved id (some m.after)) st

/-- Replay the given verdicts on one mission, without reselecting it. -/
def replay (id : MissionId) : List Verdict → Store → Saved → LifecycleClick.View → Store × Saved × LifecycleClick.View
  | [],st,s,c => (st,s,c)
  | v::vs,st,s,c =>
    let z := LifecycleClick.click c s v
    replay id vs (Function.update st id (some z)) z (LifecycleClick.next c s v)

theorem replay_prefix (reply : Reply) (id : MissionId) (n k : ℕ) (s : Saved)
    (c : LifecycleClick.View) (st : Store) :
    let ms := (drive reply n s c).moves.take k
    (replay id (ms.map Move.verdict) st s c).1 = saveMoves st id ms := by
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

theorem untouched (st : Store) (id other : MissionId) (ne : other ≠ id) (ms : List Move) :
    saveMoves st id ms other = st other := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih => rw [saveMoves,List.foldl_cons,← saveMoves,ih,Function.update_of_ne ne]

theorem bounded (reply : Reply) (n : ℕ) (s : Saved) (c : LifecycleClick.View) :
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

theorem emptyLast (reply : Reply) (n : ℕ) (s : Saved) (c : LifecycleClick.View)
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

theorem savedLast (reply : Reply) (n : ℕ) (s : Saved) (c : LifecycleClick.View) (st : Store) (id : MissionId) :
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

inductive ClickRecord where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (id : MissionId) (action : Action) (trace : Trace)

def complete (d : Decision) (reply : Reply) : ClickRecord :=
  match d with
  | .noMission r => .noMission r
  | .error r e => .error r e
  | .work r _ row _ s view a => .work r row.id a (drive reply plannedLength s view)

def click (i : ClickInput) (reply : Reply) := complete (decide i) reply

/-- The checkpoint after k moves, or the final store if the run ended sooner. -/
def storeAt (st : Store) (record : ClickRecord) (k : ℕ) : Store :=
  match record with
  | .work _ id _ t => saveMoves st id (t.moves.take k)
  | _ => st

def store' (i : ClickInput) (reply : Reply) : Store :=
  storeAt i.saved (click i reply) plannedLength

theorem click_total (i : ClickInput) (v : Reply) : ∃ w, click i v = w := ⟨_, rfl⟩

inductive Case where
  | noMission | error (why : Failure) | work (id : MissionId) (a : Action)

def Decision.kind : Decision → Case
  | .noMission _ => .noMission
  | .error _ e => .error e
  | .work _ _ row _ _ _ a => .work row.id a

def ClickRecord.kind : ClickRecord → Case
  | .noMission _ => .noMission
  | .error _ e => .error e
  | .work _ id a _ => .work id a

theorem exactly_one (i : ClickInput) (v : Reply) :
    ∃! c, (click i v).kind = c ∧ (decide i).kind = c := by
  have eq : (click i v).kind = (decide i).kind := by
    unfold click
    cases decide i <;> rfl
  exact ⟨_, ⟨eq,rfl⟩, fun _ h => h.2.symm⟩

theorem noMission (i : ClickInput) (v : Reply) (h : selected (run i.raw) = none) :
    click i v = .noMission (run i.raw) ∧ store' i v = i.saved := by
  have e : click i v = .noMission (run i.raw) := by simp [click, decide, h, complete]
  exact ⟨e, by rw [store',e]; rfl⟩

theorem failed (i : ClickInput) (v : Reply) {r : RunRecord} {why : Failure}
    (h : decide i = .error r why) : click i v = .error r why ∧ store' i v = i.saved := by
  simp [store',click,h,complete,storeAt]

theorem others_untouched (i : ClickInput) (v : Reply) (id : MissionId)
    (h : ∀ a, (click i v).kind ≠ .work id a) : store' i v id = i.saved id := by
  unfold store' storeAt
  cases e : click i v with
  | noMission | error => rfl
  | work r j a _ =>
    have ne : id ≠ j := by intro eq; subst j; exact h a (by rw [e]; rfl)
    exact untouched _ _ _ ne _

theorem checkpoint (i : ClickInput) (v : Reply) {r t row x s c a}
    (h : decide i = .work r t row x s c a) (k : ℕ) :
    let ms := (drive v plannedLength s c).moves.take k
    storeAt i.saved (click i v) k = (replay row.id (ms.map Move.verdict) i.saved s c).1 ∧
    ∀ other ≠ row.id, storeAt i.saved (click i v) k other = i.saved other := by
  rw [click,h,complete,storeAt]
  exact ⟨(replay_prefix _ _ _ _ _ _ _).symm,fun other ne => untouched _ _ _ ne _⟩

theorem chosen_is_layer1 (i : ClickInput) {r t row x s c a}
    (h : decide i = .work r t row x s c a) :
    r = run i.raw ∧ selected r = some t ∧ lookup i t = some row ∧
    x.id = row.id ∧ s = LifecycleClick.resume x (i.saved row.id) ∧ a = LifecycleClick.choose (i.view row.id) s ∧ c = i.view row.id := by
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

theorem worked (i : ClickInput) (v : Reply) {r id a u}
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
def input3 (st : Store) : ClickInput := ⟨raw, fun _ => ⟨pin,pin.sha256,"receipt"⟩, st,fixtureView⟩
def x := fromRow a ((input3 (fun _ => none)).text "a") (by decide)
def q := "The checker rejects empty names and accepts x"
def v₁ : Verdict := LifecycleClick.proposal x q .adequate
def v₂ : Verdict := .fill q (LifecycleClick.evidence .passingWitness)
def i₁ := input3 (fun _ => none)
def i₂ := input3 (Function.update i₁.saved "a" (some (LifecycleClick.first x q)))
def i₃ := input3 (Function.update i₂.saved "a" (some (LifecycleClick.second x q)))
def replies : Reply := fun _ _ a => if a = .typeHole "initial" then v₁ else v₂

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

theorem fixture_click1 :
    click i₁ replies = .work (run raw) "a" (.typeHole "initial")
      ⟨[step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.typeHole "initial") v₁,
        step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂],
       LifecycleClick.second x q, LifecycleClick.seen x, .delivered⟩ ∧
    storeAt i₁.saved (click i₁ replies) 1 = i₂.saved ∧ store' i₁ replies = i₃.saved := by
  have t := LifecycleClick.run_two x q
  have first : (step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.typeHole "initial") v₁).after =
        LifecycleClick.first x q := by rw [LifecycleClick.first,LifecycleClick.click,t.1.1]; rfl
  have second : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂).after =
        LifecycleClick.second x q := by rw [LifecycleClick.second,LifecycleClick.click,t.2.2.2.2.1.1]; rfl
  have eq : click i₁ replies = .work (run raw) "a" (.typeHole "initial")
      ⟨[step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.typeHole "initial") v₁,
        step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂],
       LifecycleClick.second x q, LifecycleClick.seen x, .delivered⟩ := by
    rw [click,i₁,handoff _ (LifecycleClick.resume x none) rfl rfl,complete,
      show fixtureView "a" = LifecycleClick.seen x from rfl, t.1.1]
    have openRow : LifecycleClick.delivered (LifecycleClick.resume x none) = false :=
      LifecycleClick.freshOpen x ()
    rw [show plannedLength = 3 from rfl,drive,if_neg (by simp [openRow])]
    dsimp only
    rw [t.1.1,if_neg (by decide),show replies (LifecycleClick.resume x none) (LifecycleClick.seen x) (.typeHole "initial") = v₁ by simp [replies],first,
      show LifecycleClick.next (LifecycleClick.seen x) (LifecycleClick.resume x none) v₁ = LifecycleClick.seen x by
        simp [LifecycleClick.next,t.1.1,LifecycleClick.proposed,LifecycleClick.keys]]
    rw [drive,if_neg (by simp [t.2.2.2.1])]
    dsimp only
    rw [t.2.2.2.2.1.1,if_neg (by decide),show replies (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") = v₂ by simp [replies],second,
      show LifecycleClick.next (LifecycleClick.seen x) (LifecycleClick.first x q) v₂ = LifecycleClick.seen x by
        simp [LifecycleClick.next,t.2.2.2.2.1.1,LifecycleClick.proposed,LifecycleClick.keys]]
    rw [drive,if_pos t.2.2.2.2.2.2]
    rfl
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    change Function.update i₁.saved "a" (some (step _ _ _ _).after) = _
    rw [first]; rfl
  · rw [store',eq]
    change Function.update (Function.update i₁.saved "a" (some (step _ _ _ _).after)) "a"
      (some (step _ _ _ _).after) = _
    rw [first,second]; rfl

theorem fixture_click2 : i₂.saved "a" = some (LifecycleClick.first x q) ∧
    i₃.saved "a" = some (LifecycleClick.second x q) := by
  simp [i₂,i₃,input3]

theorem fixture_click3 (v : Reply) :
    click i₃ v = .work (run raw) "a" .done
      ⟨[],LifecycleClick.second x q,fixtureView "a",.delivered⟩ ∧ store' i₃ v = i₃.saved := by
  have t := LifecycleClick.run_two x q
  have eq : click i₃ v = .work (run raw) "a" .done
      ⟨[],LifecycleClick.second x q,fixtureView "a",.delivered⟩ := by
    rw [click,i₃,handoff _ (LifecycleClick.second x q)
      (by change LifecycleClick.resume x (i₃.saved "a") = _; rw [fixture_click2.2]; rfl)
      (by rw [t.2.2.2.2.2.1]; rfl)]
    rw [(LifecycleClick.done_stays (fixtureView "a") _ t.2.2.2.2.2.2 .nothing).1]
    simp [complete,show plannedLength = 3 from rfl,drive,t.2.2.2.2.2.2]
    rfl
  exact ⟨eq,by rw [store',eq]; rfl⟩

def bad : Verdict := .fill q (LifecycleClick.evidence .recordedMismatch)
def misses : Reply := fun _ _ a => if a = .typeHole "initial" then v₁ else bad
def tried := LifecycleClick.click (LifecycleClick.seen x) (LifecycleClick.first x q) bad
def retried := LifecycleClick.click (LifecycleClick.seen x) tried bad

theorem failedRun :
    click i₁ misses = .work (run raw) "a" (.typeHole "initial")
      ⟨[step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.typeHole "initial") v₁,
        step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad,
        step tried (LifecycleClick.seen x) (.attemptFill "initial") bad],
       retried, LifecycleClick.seen x, .lengthReached 3⟩ ∧
    LifecycleClick.prior tried (.attemptFill "initial") = 1/10 ∧
    LifecycleClick.prior retried (.attemptFill "initial") = 1/82 := by
  have t := LifecycleClick.run_two x q
  have fail : tried = LifecycleClick.state x (.typed q) (1/10)
      ([.typing (LifecycleClick.judge x q .adequate)] ++
        [.fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10)]) := by
    rw [tried,t.2.1,bad,LifecycleClick.fillClick]
    norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
      show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]
  have retry : LifecycleClick.choose (LifecycleClick.seen x) tried = .attemptFill "initial" := by
    rw [fail]
    exact (LifecycleClick.fillChoice _ _ _ _ _ (.inr rfl)).1
  have again : LifecycleClick.delivered tried = false := by
    simp [fail,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  have finish : LifecycleClick.delivered retried = false ∧
      LifecycleClick.prior retried (.attemptFill "initial") = 1/82 := by
    rw [retried,LifecycleClick.click,retry,fail]
    simp [bad,LifecycleClick.apply,LifecycleClick.state,LifecycleStart.row,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
      LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleStart.start,LifecycleClick.prior,
      LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleTurn.Examples.instrument,show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]
    norm_num
  refine ⟨?_,by rw [fail]; rfl,finish.2⟩
  rw [click,i₁,handoff _ (LifecycleClick.resume x none) rfl rfl,complete,
    show fixtureView "a" = LifecycleClick.seen x from rfl,t.1.1]
  have openRow : LifecycleClick.delivered (LifecycleClick.resume x none) = false :=
    LifecycleClick.freshOpen x ()
  have first : (step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.typeHole "initial") v₁).after =
      LifecycleClick.first x q := by rw [LifecycleClick.first,LifecycleClick.click,t.1.1]; rfl
  have second : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      tried := by rw [tried,LifecycleClick.click,t.2.2.2.2.1.1]; rfl
  have third : (step tried (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      retried := by rw [retried,LifecycleClick.click,retry]; rfl
  simp only [show plannedLength = 3 from rfl,drive,openRow,Bool.false_eq_true,if_false,t.1.1,
    show Action.typeHole "initial" ≠ .stop by decide,misses,if_true,first,LifecycleClick.next,
    LifecycleClick.proposed,LifecycleClick.keys,List.map_nil,List.nil_append,t.2.2.2.1,t.2.2.2.2.1.1,
    show Action.attemptFill "initial" ≠ .stop by decide,
    show Action.attemptFill "initial" ≠ .typeHole "initial" by decide,second,again,retry,third,finish.1]
  rfl

def emptyView : LifecycleClick.View := ⟨"",x.text.contentHash,[]⟩
def emptyReply : Reply := fun _ _ _ => .supply []

theorem emptySupply (n : ℕ) (l : List LifecycleClick.Entry)
    (asked : LifecycleClick.needsWrite "initial" emptyView.textHash l.reverse = true) :
    let t := drive emptyReply n (LifecycleClick.state x .untyped (1/2) l) emptyView
    t.moves.map Move.action = List.replicate n (.writePattern "initial") ∧
    t.ending = .lengthReached n ∧ t.last.trail.length = l.length + n := by
  have openRow (l : List LifecycleClick.Entry) : LifecycleClick.delivered (LifecycleClick.state x .untyped (1/2) l) = false := by
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
  induction n generalizing l with
  | zero => rw [drive,if_neg (fun h => Bool.false_ne_true ((openRow l).symm.trans h))]; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have choose : LifecycleClick.choose emptyView (LifecycleClick.state x .untyped (1/2) l) =
        .writePattern "initial" := by
      rw [(LifecycleClick.askChoice emptyView x l).1,LifecycleClick.offer]
      exact if_pos asked
    simp only [drive,openRow l,Bool.false_eq_true,if_false,choose,show Action.writePattern "initial" ≠ .stop by decide,
      emptyReply,step,LifecycleClick.apply,LifecycleClick.additions,List.filterMap_nil,if_true,
      LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,List.map_nil,List.nil_append]
    have t := ih (l ++ [.rejected (.writePattern "initial") .noUsablePattern (.supply [])])
      (by simpa [LifecycleClick.needsWrite] using asked)
    dsimp only at t
    rw [List.length_append,List.length_singleton] at t
    refine ⟨by rw [List.map_cons,List.replicate_succ]; exact congrArg (List.cons _) t.1,congrArg Ending.advance t.2.1,?_⟩
    exact t.2.2.trans (by omega)

def declines : Reply := fun s _ _ =>
  if s.trail.isEmpty then .refusedFit (LifecycleClick.pattern x) .doesNot
  else if s.trail.length = 1 then .refusedFit (LifecycleClick.alternative x) .doesNot
  else LifecycleClick.noneAnswer x

theorem refusedRun :
    let t := drive declines plannedLength (LifecycleClick.resume x none) (LifecycleClick.enlarged x)
    t.moves.map Move.action = List.replicate 3 (.typeHole "initial") ∧
    t.moves.map Move.verdict = [.refusedFit (LifecycleClick.pattern x) .doesNot,
      .refusedFit (LifecycleClick.alternative x) .doesNot, LifecycleClick.noneAnswer x] ∧
    LifecycleClick.refused "initial" x.text.contentHash t.last = ["name-v1","name-v2"] ∧
    t.ending = .lengthReached plannedLength := by
  let c := LifecycleClick.enlarged x
  let a := LifecycleClick.resume x none
  let l : List LifecycleClick.Entry := [.rejected (.typeHole "initial") .doesNotFit
    (.fit (LifecycleClick.citation (LifecycleClick.pattern x)) "author" "judge" .doesNot)]
  let m := l ++ [.rejected (.typeHole "initial") .doesNotFit
    (.fit (LifecycleClick.citation (LifecycleClick.alternative x)) "author" "judge" .doesNot)]
  let b := LifecycleClick.state x .untyped (1/2) l
  let d := LifecycleClick.state x .untyped (1/2) m
  have openRow (l : List LifecycleClick.Entry) : LifecycleClick.delivered (LifecycleClick.state x .untyped (1/2) l) = false := by
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
  have first : LifecycleClick.apply c a (.typeHole "initial")
      (.refusedFit (LifecycleClick.pattern x) .doesNot) = b := by
    simp [LifecycleClick.apply,LifecycleClick.listedPattern,LifecycleClick.refused,LifecycleClick.describe,
      LifecycleClick.pattern,LifecycleClick.patternOn,LifecycleClick.enlarged,LifecycleClick.seen,LifecycleClick.keys,
      a,b,c,l,LifecycleClick.state,LifecycleClick.resume,LifecycleStart.initial,LifecycleStart.start,LifecycleStart.row]
  have second : LifecycleClick.apply c b (.typeHole "initial")
      (.refusedFit (LifecycleClick.alternative x) .doesNot) = d := by
    simp [LifecycleClick.apply,LifecycleClick.listedPattern,LifecycleClick.refused,LifecycleClick.describe,
      LifecycleClick.alternative,LifecycleClick.pattern,LifecycleClick.patternOn,LifecycleClick.enlarged,
      LifecycleClick.seen,LifecycleClick.keys,b,c,d,l,m,LifecycleClick.state,LifecycleClick.citation]
  have third : LifecycleClick.apply c d (.typeHole "initial") (LifecycleClick.noneAnswer x) =
      LifecycleClick.state x .untyped (1/2) (m ++ [.noneFits "initial" x.text.contentHash "author" "no matching tension"]) := by
    simp [LifecycleClick.apply,LifecycleClick.noneAnswer,LifecycleClick.enlarged,LifecycleClick.seen,c,d,LifecycleClick.state]
  have choice (l : List LifecycleClick.Entry) (h : LifecycleClick.needsWrite "initial" c.textHash l.reverse = false) :
      LifecycleClick.choose c (LifecycleClick.state x .untyped (1/2) l) = .typeHole "initial" := by
    rw [(LifecycleClick.askChoice c x l).1,LifecycleClick.offer]
    exact if_neg (fun e => Bool.false_ne_true (h.symm.trans e))
  have pick₁ := (LifecycleClick.freshTyping c x).1
  have pick₂ : LifecycleClick.choose c b = .typeHole "initial" := choice l rfl
  have pick₃ : LifecycleClick.choose c d = .typeHole "initial" := choice m rfl
  have openA : LifecycleClick.delivered a = false := LifecycleClick.freshOpen x ()
  have openB : LifecycleClick.delivered b = false := openRow l
  have openD : LifecycleClick.delivered d = false := openRow m
  have r₁ : declines a c (.typeHole "initial") = .refusedFit (LifecycleClick.pattern x) .doesNot := rfl
  have r₂ : declines b c (.typeHole "initial") = .refusedFit (LifecycleClick.alternative x) .doesNot := rfl
  have r₃ : declines d c (.typeHole "initial") = LifecycleClick.noneAnswer x := rfl
  dsimp only
  rw [show plannedLength = 3 from rfl]
  change (drive declines 3 a c).moves.map Move.action = _ ∧
    (drive declines 3 a c).moves.map Move.verdict = _ ∧
    LifecycleClick.refused "initial" x.text.contentHash (drive declines 3 a c).last = _ ∧
    (drive declines 3 a c).ending = _
  change LifecycleClick.choose c a = _ at pick₁
  simp only [drive,openA,openB,openD,Bool.false_eq_true,if_false,pick₁,pick₂,pick₃,
    show Action.typeHole "initial" ≠ .stop by decide,r₁,r₂,r₃,step,first,second,third,
    LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,List.map_nil,List.nil_append,
    List.map_cons,List.map_nil,List.replicate_succ,List.replicate_zero,openRow]
  simp [LifecycleClick.refused,LifecycleClick.state,LifecycleClick.citation,LifecycleClick.pattern,
    LifecycleClick.patternOn,LifecycleClick.alternative,m,l,Ending.advance]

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
