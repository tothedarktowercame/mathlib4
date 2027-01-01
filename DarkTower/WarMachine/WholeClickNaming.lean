import DarkTower.WarMachine.WholeClickUnnamed

/-!
Entry 14. A naming asks whether the mission text states this benefit.
The judge answers that question, not the adequacy of a hole statement.
Keep the answer separately until EntryOn has its naming constructor. Read
the saved single link before delivery and the ordinary field decision.
-/
namespace DarkTower.WarMachine.WholeClickNaming
open LifecycleClick (SavedOn EntryOn ViewOn)
open LifecycleStart (StartInput fromRow startingHole)
open SelectionMissionField (Row Link)
open WholeClick (ClickInput Store)
open scoped Classical
noncomputable section

inductive Verdict where
  | stated
  | notStated
  deriving DecidableEq

/-- The passage is a byte span in the pinned reading, as in LifecycleFirstFit.Cited. -/
structure Answer where
  benefit : String
  passage : LifecycleHole.HolePlace
  proposer : String
  judge : String
  receipt : String
  verdict : Verdict

/-- The same seat test as LifecycleClick.FitNote.independent. -/
def Answer.independent (a : Answer) : Bool :=
  a.proposer != "" && a.judge != "" && a.judge != a.proposer

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Use the selected reading, not a quotation from another mission. The
reader supplies the text at its hash. The answer supplies the judgment. -/
def accepts (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer) : Prop :=
  x.benefits = .none ∧ s.mission.entry.id = x.id ∧ s.mission.entry.link = none ∧
  a.passage.reading = x.text ∧ v.textHash = x.text.contentHash ∧
  a.passage.span.startByte < a.passage.span.endByte ∧ a.passage.span.endByte ≤ v.text.utf8ByteSize ∧
  a.independent ∧ a.verdict = .stated

/-- One naming, one answer. A positive judgment supplies a link, never a
typing, fill, or delivery. The second component is the one breadcrumb. -/
def act (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer) : SavedOn V × Answer :=
  (if accepts x s v a then
    { s with mission := { s.mission with entry := { s.mission.entry with
      link := SelectionMissionReading.key (.single a.benefit) } } }
   else s, a)

/-- The next unit supplies the constructor. No other entry is needed. -/
def record (wrap : Answer → EntryOn V) (step : SavedOn V × Answer) : SavedOn V :=
  {step.1 with trail := step.1.trail ++ [wrap step.2]}

theorem independent (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (h : accepts x s v a) : a.proposer ≠ "" ∧ a.judge ≠ "" ∧ a.judge ≠ a.proposer := by
  simpa [Answer.independent, and_assoc] using h.2.2.2.2.2.2.2.1

theorem selfJudgment (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (h : a.judge = a.proposer) : ¬ accepts x s v a :=
  fun ok => (independent x s v a ok).2.2 h

theorem accepted (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (h : accepts x s v a) :
    (act x s v a).1.mission.entry.link = some (.inl a.benefit) ∧
    (act x s v a).1.mission.entry.id = x.id ∧
    (act x s v a).1.mission.rows = s.mission.rows ∧
    (act x s v a).1.mission.wantOf = s.mission.wantOf ∧
    (act x s v a).1.mission.stated = s.mission.stated ∧
    (act x s v a).1.trail = s.trail ∧ (act x s v a).1.splits = s.splits := by
  rw [act, if_pos h]
  exact ⟨rfl,h.2.1,rfl,rfl,rfl,rfl,rfl⟩

theorem rejected (wrap : Answer → EntryOn V) (x : StartInput) (s : SavedOn V)
    (v : ViewOn V) (a : Answer) (h : ¬ accepts x s v a) :
    act x s v a = (s,a) ∧ record wrap (act x s v a) = {s with trail := s.trail ++ [wrap a]} := by
  rw [act, if_neg h]
  exact ⟨rfl,rfl⟩

theorem oneEntry (wrap : Answer → EntryOn V) (x : StartInput) (s : SavedOn V)
    (v : ViewOn V) (a : Answer) :
    (record wrap (act x s v a)).trail = s.trail ++ [wrap a] := by
  simp only [record,act]
  split <;> rfl

/-- Only an unnamed row can take a name from its own save. Both the kind
used by the menu and the single link used for needs must agree. -/
def readRow (r : Row String) (saved : Option (SavedOn V)) : Row String :=
  match saved with
  | some s =>
    if r.kind = .none ∧ s.mission.entry.id = r.id then
      match s.mission.entry.link with
      | some (.inl b) => {r with kind := .single b, mission := {r.mission with link := some b}}
      | _ => r
    else r
  | none => r

theorem fileName (r : Row String) (saved : Option (SavedOn V)) (h : r.kind ≠ .none) :
    readRow r saved = r := by
  cases saved <;> simp [readRow,h]

theorem otherMission (r : Row String) (s : SavedOn V) (h : s.mission.entry.id ≠ r.id) :
    readRow r (some s) = r := by simp [readRow,h]

theorem unnamed (r : Row String) (s : SavedOn V) (h : s.mission.entry.link = none) :
    readRow r (some s) = r := by simp [readRow,h]

theorem readAccepted (r : Row String) (text : LifecycleTurn.MissionReading)
    (h : r.kind ≠ .set []) (v : ViewOn V) (s : SavedOn V) (a : Answer)
    (ok : accepts (fromRow r text h) s v a) :
    let z := readRow r (some (act (fromRow r text h) s v a).1)
    z.kind = .single a.benefit ∧ z.mission.link = some a.benefit ∧
    z.id = r.id ∧ z.pin = r.pin ∧
    ∀ hz : z.kind ≠ .set [], startingHole (fromRow z text hz) =
      (LifecycleStart.row (fromRow z text hz), .unrealised [a.benefit]) := by
  have named := accepted _ _ _ _ ok
  have empty : r.kind = .none := ok.1
  have id : (act (fromRow r text h) s v a).1.mission.entry.id = r.id := named.2.1
  simp only [readRow, if_pos (And.intro empty id), named.1]
  exact ⟨trivial,trivial,rfl,trivial,fun _ => rfl⟩

theorem candidate (r : SelectionRunRecord.Raw) (x : Row String) (b : String)
    (link : x.kind = .single b) (openRow : SelectionMissionField.reason r.stated r.roster x = .candidate)
    (owed : r.stated b = false) :
    (WholeClickUnnamed.entry r x).status = .old (.old .candidate) ∧
    (WholeClickUnnamed.entry r x).remaining = [b] := by
  simp [WholeClickUnnamed.entry,SelectionBenefitUnrealised.entry,SelectionBenefitUnrealised.reason,
    SelectionBenefitRequired.reason,SelectionBenefitRequired.revise,
    SelectionBenefitUnrealised.unrealisedMembers,SelectionBenefitUnrealised.names,link,openRow,owed]

theorem refusedUnnamed (r : Row String) (s : SavedOn V) (x : StartInput)
    (v : ViewOn V) (a : Answer) (h : a.verdict = .notStated) (empty : s.mission.entry.link = none) :
    readRow r (some (act x s v a).1) = r := by
  have no : ¬ accepts x s v a := by simp [accepts,h]
  rw [act, if_neg no]
  exact unnamed r s empty

/-- A new reading reanchors rows under the existing rule. It leaves the
mission entry, including a saved name, and its trail intact. -/
theorem resumed (x : StartInput) (s : SavedOn V) (f : V) :
    (LifecycleClick.resumeOn x f (some s)).mission.entry = s.mission.entry ∧
    (LifecycleClick.resumeOn x f (some s)).trail = s.trail ∧
    (LifecycleClick.resumeOn x f (some s)).mission.rows = s.mission.rows.map (LifecycleClick.reanchor x) :=
  ⟨rfl,rfl,rfl⟩

/-- Make a reading of the roster. The publication and the input roster stay
where they are. WholeClickUnnamed.decide still feeds delivery and feasibility. -/
def ready (i : ClickInput) : ClickInput :=
  {i with raw := {i.raw with roster := i.raw.roster.map fun r => readRow r (i.saved r.id)}}

def dispose (i : ClickInput) :=
  WholeClickUnnamed.dispose (WholeClickDelivered.ready (ready i)).raw

def decide (i : ClickInput) := WholeClickUnnamed.decide (ready i)

theorem ownSave (r : Row String) (st : Store) (id : String) (s : Option LifecycleClick.Saved)
    (h : r.id ≠ id) :
    readRow r (Function.update st id s r.id) = readRow r (st r.id) := by
  simp [h]

theorem noChange (i : ClickInput) (h : ∀ r ∈ i.raw.roster, readRow r (i.saved r.id) = r) :
    ready i = i ∧ decide i = WholeClickUnnamed.decide i := by
  have eq : i.raw.roster.map (fun r => readRow r (i.saved r.id)) = i.raw.roster := by
    conv_rhs => rw [← List.map_id i.raw.roster]
    exact List.map_congr_left h
  have same : ready i = i := by simp [ready,eq]
  exact ⟨same, congrArg WholeClickUnnamed.decide same⟩

theorem namedField (i : ClickInput) (h : ∀ r ∈ i.raw.roster, r.kind ≠ .none) :
    decide i = WholeClickUnnamed.decide i :=
  (noChange i fun r hr => fileName r _ (h r hr)).2

theorem noSavedName (i : ClickInput)
    (h : ∀ r ∈ i.raw.roster, r.kind = .none → ∀ s, i.saved r.id = some s → s.mission.entry.link = none) :
    decide i = WholeClickUnnamed.decide i := by
  apply (noChange i ?_).2
  intro r hr
  by_cases k : r.kind = .none
  · cases e : i.saved r.id with
    | none => rfl
    | some s => exact unnamed r s (h r hr k s e)
  · exact fileName _ _ k

/-- Only a selected, unnamed mission has a naming turn. Until the trail
constructor exists the store and the answer are returned together. -/
def naming (i : ClickInput) (a : Answer) : Option (Store × Answer) :=
  match decide i with
  | .work _ _ r x s v _ _ =>
    if r.kind = .none then
      let result := act x s v a
      some (Function.update i.saved r.id (some (WholeClick.persisted result.1)), result.2)
    else none
  | _ => none
/-- Both verdicts use the same write. Only the selected row's save can
change, and its working counts never enter the store. -/
theorem namingSaved (i : ClickInput) (a : Answer) {st : Store} {reply : Answer}
    (h : naming i a = some (st,reply)) :
    ∃ id, (∃ s, st id = some s ∧ s.current = none) ∧
      ∀ j, j ≠ id → st j = i.saved j := by
  unfold naming at h
  cases d : decide i with
  | noMission | error => simp [d] at h
  | work _ _ r x s v _ _ =>
    simp only [d] at h
    split at h
    · cases h
      exact ⟨r.id,⟨_,Function.update_self _ _ _,rfl⟩,fun j ne => Function.update_of_ne ne _ _⟩
    · contradiction

theorem namingClean (i : ClickInput) (a : Answer) {st : Store} {reply : Answer}
    (h : naming i a = some (st,reply))
    (clean : ∀ id s, i.saved id = some s → s.current = none) :
    ∀ id s, st id = some s → s.current = none := by
  obtain ⟨id,⟨t,here,empty⟩,other⟩ := namingSaved i a h
  intro j s saved
  by_cases eq : j = id
  · subst j
    rw [here] at saved
    cases saved
    exact empty
  · exact clean j s ((other j eq).symm.trans saved)

/-- With no working counts the old result already has the stored form. -/
theorem unchanged (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (h : s.current = none) :
    WholeClick.persisted (act x s v a).1 = (act x s v a).1 := by
  apply WholeClick.persistedEq
  unfold act
  split <;> exact h

namespace Example
open SelectionRunRecord (Raw Account selected code)
open SelectionMissionField.Example (a b e)
open SelectionSurvivors (N pairs work)
open SelectionGOverCascades SelectionGOverCascades.SelectionToken CTauClassPreference
open SelectionR1
open WholeClickUnnamed (run menu y)
open WholeClickUnnamed.Example (i3 xb mixed after last)
open WholeClickDelivered.Example (finishedA)

/-- Keep the mixed field and the store after a's real click. The fixture
view says only "Name required." Supply the proposed sentence as b's text
for this example, under the fixture's synthetic pin. -/
def view : LifecycleClick.View :=
  { LifecycleClick.seen xb with text := WholeClickUnnamed.Example.name }

def before : ClickInput := {i3 with view := Function.update i3.view "b" view}
def answer : Answer :=
  ⟨"a reproducible check", ⟨xb.text, ⟨0,view.text.utf8ByteSize⟩⟩,
    "author", "judge", "naming receipt", .stated⟩

theorem savedA : before.saved = WholeClick.Example.i₃.saved :=
  WholeClickUnnamed.Example.fixture_click2

theorem absent (id : String) (h : id ≠ "a") : before.saved id = none := by
  rw [savedA,WholeClickDelivered.Example.saved2,WholeClickDelivered.Example.saved1]
  simp [WholeClick.Example.i₁,WholeClick.Example.input3,h]

/-- Costs affect the working copy, not this selection. -/
theorem firstWith (costs : LifecycleCostLearning.Table) :
    let i := {before with costs}
    let s := WholeClick.working i (LifecycleClick.resume xb none)
    decide i = .work (run after) 1 b xb s view (WholeClick.plan s view (i.patterns "b")) (i.patterns "b") := by
  intro i s
  have same : ready i = i := (noChange i (by
    intro r hr
    simp [i,before,i3,WholeClickUnnamed.Example.i1,mixed,WholeClick.Example.raw] at hr
    rcases hr with rfl | rfl | rfl
    · rw [show e.id = "e" from rfl, absent "e" (by decide)]; rfl
    · exact fileName _ _ (by decide)
    · rw [show b.id = "b" from rfl,absent "b" (by decide)]; rfl)).1
  have fed : (WholeClickDelivered.ready i).raw = after := by
    change WholeClickDelivered.feed before.saved mixed = _
    rw [savedA]
    exact congrArg (fun r : Raw => {r with budget := 120}) WholeClickDelivered.Example.feed3
  rw [decide,same, WholeClickUnnamed.Example.step i after 1 b xb s
    (by intro h; exact h b (by simp [i,before,i3,WholeClickUnnamed.Example.i1,mixed,WholeClick.Example.raw]) rfl)
    fed WholeClickUnnamed.Example.resultLast.1
    (by simp [WholeClickUnnamed.lookup,WholeClickUnnamed.Example.accounts.2.2]; rfl)
    (by decide) rfl rfl rfl (by rw [show b.id = "b" from rfl,absent "b" (by decide)]) (by unfold s WholeClick.working; split <;> rfl)]
  simp [show b.id = "b" from rfl,i,before]

theorem first :
    decide before = .work (run after) 1 b xb (LifecycleClick.resume xb none) view
      (WholeClick.plan (LifecycleClick.resume xb none) view (before.patterns "b")) (before.patterns "b") := by
  exact firstWith before.costs

def savedB := (act xb (LifecycleClick.resume xb none) view answer).1
def next : ClickInput := {before with saved := Function.update before.saved "b" (some savedB)}

theorem positive : accepts xb (LifecycleClick.resume xb none) view answer := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel,le_rfl,by decide +kernel,rfl⟩

theorem namedClick :
    naming before answer = some (next.saved,answer) ∧ next.saved "a" = before.saved "a" ∧
    next.saved "b" = some savedB ∧ savedB.mission.entry.link = some (.inl answer.benefit) := by
  rw [naming,first]
  dsimp only
  rw [if_pos (show b.kind = .none from rfl), unchanged _ _ _ _ rfl]
  refine ⟨rfl,by simp [next],by simp [next],(accepted _ _ _ _ positive).1⟩

def charged := LifecycleCostLearning.update LifecycleCostLearning.initial
  (LifecycleCostLearning.Example.high "old")

/-- The selected mission uses the high attempt receipt while deciding.
The same storage rule applies to a positive and a negative naming. -/
theorem chargedNaming :
    let i := {before with costs := charged}
    let s := WholeClick.working i (LifecycleClick.resume xb none)
    s.current = some (LifecyclePreferenceTable.project charged.counts i.preferences) ∧
    naming i answer = some (next.saved,answer) ∧
    naming i {answer with verdict := .notStated} =
      some (Function.update before.saved "b" (some (LifecycleClick.resume xb none)),
        {answer with verdict := .notStated}) ∧
    next.saved "b" = some savedB ∧ savedB.current = none := by
  dsimp only
  rw [naming,firstWith,naming,firstWith]
  dsimp only
  refine ⟨rfl,?_,?_,namedClick.2.2.1,?_⟩
  · rw [if_pos (show b.kind = .none from rfl)]
    unfold next savedB act
    rw [if_pos positive, if_pos (show accepts xb (WholeClick.working {before with costs := charged}
      (LifecycleClick.resume xb none)) view answer from positive)]
    rfl
  · rw [if_pos (show b.kind = .none from rfl)]
    unfold act
    rw [if_neg (show ¬ accepts xb _ view {answer with verdict := .notStated} from fun h => by cases h.2.2.2.2.2.2.2.2)]
    rfl
  · unfold savedB act
    rw [if_pos positive]
    rfl

def namedB : Row String :=
  {b with kind := .single answer.benefit, mission := {b.mission with link := some answer.benefit}}
def field : Raw := {after with roster := [e,finishedA,namedB]}
def account : Account :=
  [⟨finishedA,.old (.old .delivered),["x"]⟩,⟨namedB,.old (.old .candidate),[answer.benefit]⟩,
    ⟨e,.old (.old .delivered),[]⟩]

theorem secondField : (WholeClickDelivered.ready (ready next)).raw = field := by
  have row : readRow b (some savedB) = namedB := by
    have link : savedB.mission.entry.link = some (.inl answer.benefit) := namedClick.2.2.2
    have id : savedB.mission.entry.id = b.id := (accepted _ _ _ _ positive).2.1
    simp [readRow,show b.kind = .none from rfl,id,link,namedB]
  have quiet : WholeClickDelivered.pending savedB = false ∧
      SelectionFeasibility.fromSave (some savedB) = SelectionFeasibility.fromSave (V := Unit) none ∧
      LifecycleClick.delivered savedB = false := by
    unfold savedB
    rw [act,if_pos positive]
    exact ⟨rfl,rfl,LifecycleClick.freshOpen xb ()⟩
  obtain ⟨hp,hc,hd⟩ := quiet
  have heldA := (LifecycleClick.run_two WholeClick.Example.x WholeClick.Example.q).2.2.2.2.2.2
  have pendingA : WholeClickDelivered.pending (LifecycleClick.second WholeClick.Example.x WholeClick.Example.q) = true := by
    rw [(LifecycleClick.run_two WholeClick.Example.x WholeClick.Example.q).2.2.2.2.2.1]
    rfl
  change WholeClickDelivered.feed (Function.update before.saved "b" (some savedB))
    {mixed with roster := mixed.roster.map fun r => readRow r (Function.update before.saved "b" (some savedB) r.id)} = _
  rw [savedA,WholeClickDelivered.Example.saved2,WholeClickDelivered.Example.saved1]
  have fileA (u : Option LifecycleClick.Saved) : readRow a u = a := fileName a _ (by decide)
  have noE : readRow e (none : Option LifecycleClick.Saved) = e := rfl
  simp [WholeClickDelivered.feed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
    mixed,WholeClick.Example.raw,field,after,WholeClickDelivered.Example.emptyRaw,
    WholeClickDelivered.Example.typedRaw,finishedA,WholeClick.Example.i₁,WholeClick.Example.input3,
    show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
    show namedB.id = "b" from rfl, fileA,noE,row,heldA,hd]
  constructor
  · funext id
    by_cases h : id = "a" <;> by_cases k : id = "b" <;>
      simp [h,k,hp,pendingA,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
  · funext id
    by_cases h : id = "a" <;> by_cases k : id = "b" <;> simp [h,k,hc]

theorem disposed : dispose next = .ok account := by
  rw [dispose,secondField]
  simp only [WholeClickUnnamed.dispose, SelectionMissionField.dispose, SelectionMissionField.ids,
    SelectionMissionField.sorted,field,after,WholeClickDelivered.Example.emptyRaw,
    WholeClickDelivered.Example.typedRaw,WholeClick.Example.raw,SelectionMissionField.Example.pub,
    namedB,finishedA,a,b,e,SelectionMissionField.Example.row,Row.id,List.map_cons,List.map_nil,
    List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl

theorem picked : selected (run field) = some 1 := by
  have pair : (pairs (menu field account)).map (fun z => (z.1.val,z.2)) = [(0,1)] :=
    WholeClickUnnamed.Example.onePair _ _ rfl rfl (by decide +kernel)
  have cost : work (menu field account) (code account) = 39 := by
    rw [SelectionRunRecord.Example.workEq,work,show (pairs (menu field account)).length = 1 by
      simpa using congrArg List.length pair]
    decide +kernel
  have scores (j : Fin (N (menu field account))) :
      SelectionCascadeTrial.score (y field account) j = some (.ok WholeClickUnnamed.Example.blockedValue) := by
    let m := menu field account
    have pos := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs m) j)
    rw [pair,List.mem_singleton] at pos
    have shape : (SelectionRunRecord.cs account).map (fun c => c.units.image (·.pattern)) = [{3}] := by
      decide +kernel
    let p := m.policies ((pairs m).get j).1
    have pat : p.patterns = [.findOutBeforeBuilding] := by
      have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern))
        (List.get_mem (SelectionRunRecord.cs account) ((pairs m).get j).1)
      rw [shape,List.mem_singleton] at e
      change SelectionPolicyConstruction.patterns (SelectionStepLists.base (code account)) _ = _
      rw [SelectionPolicyConstruction.patterns,e]
      rfl
    have read : m.reading ("b",.inl answer.benefit) = some R1ThreeAxesWitness.uniform := rfl
    change SelectionCascadeTrial.score (SelectionSurvivors.expand m) j = _
    rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
    dsimp only
    rw [(Prod.mk.inj pos).2,show m.link 1 = some ("b",.inl answer.benefit) from rfl]
    dsimp only
    rw [read,show initialTokens (m.facts 1) = {undetermined} from rfl,
      show pickEnding m.focus m.rel (some ⟨1,0⟩) = .focused from rfl,
      show m.C = SelectionFeasibility.preference from rfl,
      show m.feasible 1 = SelectionFeasibility.fromSave (V := Unit) none from rfl, SelectionFeasibility.noSave]
    have fire : SelectionLumped.firing p {undetermined} = Finset.univ := by
      ext i
      simp [SelectionLumped.firing,SelectionBenefitScore.pat,pat,
        interpret,mkPattern,CascadeTransition.guard]
    have form : SelectionLumped.shape p {undetermined} .focused (belowMass R1ThreeAxesWitness.uniform) =
        some (3/5,.focused,false,1) := by
      simp [SelectionLumped.shape,fire,pat,SelectionBenefitScore.pat,
        interpret,mkPattern,SelectionMissionReading.priorQ]
    rw [Option.bind_some,form]
    change SelectionFeasibility.score SelectionFeasibility.preference (2/3) (3/5) .focused false 1 = _
    rw [SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
    simp [WholeClickUnnamed.Example.blockedValue]
  have d := disposed
  rw [dispose,secondField] at d
  exact (WholeClickUnnamed.Example.resultOne _ _ d (by decide +kernel) rfl
    (cost.trans_le (by decide)) (List.cons_ne_nil _ _) pair scores).1

theorem second :
    let start := fromRow namedB (next.text "b") (by decide)
    let s := LifecycleClick.resume start (some savedB)
    (startingHole start).2 = .unrealised [answer.benefit] ∧
    decide next = .work (run field) 1 namedB start s view
      (WholeClick.plan s view (next.patterns "b")) (next.patterns "b") := by
  refine ⟨rfl,?_⟩
  let start := fromRow namedB (next.text "b") (by decide)
  have no : ¬ ∀ r ∈ (ready next).raw.roster, r.kind ≠ .none := by
    intro h
    have savedE : next.saved e.id = none := by
      change Function.update before.saved "b" (some savedB) "e" = _
      simp [absent "e" (by decide)]
    apply h e _ rfl
    change e ∈ mixed.roster.map (fun r => readRow r (next.saved r.id))
    exact List.mem_map.mpr ⟨e,by simp [mixed,WholeClick.Example.raw],by rw [savedE]; rfl⟩
  have lookup : WholeClickUnnamed.lookup field 1 = some namedB := by
    have d := disposed
    rw [dispose,secondField] at d
    rw [WholeClickUnnamed.lookup,d]; rfl
  have id : savedB.mission.entry.id = "b" := (accepted _ _ _ _ positive).2.1
  rw [decide, WholeClickUnnamed.Example.step (ready next) field 1 namedB start
    (LifecycleClick.resume start (some savedB)) no secondField picked lookup
    (by decide) rfl rfl rfl (by rw [show (ready next).saved namedB.id = some savedB from namedClick.2.2.1]; rfl)
    id]
  simp [show namedB.id = "b" from rfl,ready,next,before,start]

end Example
end
end DarkTower.WarMachine.WholeClickNaming
