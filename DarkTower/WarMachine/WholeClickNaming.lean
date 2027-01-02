import DarkTower.WarMachine.WholeClickUnnamed

/-!
Entry 14. A naming asks whether the mission text states this benefit.
The judge answers that question, not the adequacy of a hole statement.
Keep the answer in EntryOn.naming, with the click's acceptance. Read
the saved single link before delivery and the ordinary field decision.
-/
namespace DarkTower.WarMachine.WholeClickNaming
open LifecycleClick (SavedOn EntryOn ViewOn)
open LifecycleStart (StartInput fromRow startingHole)
open SelectionMissionField (Row Link)
open WholeClick (ClickInput Store)
open scoped Classical
noncomputable section

abbrev Verdict := LifecycleClick.NamingVerdict
abbrev Answer := LifecycleClick.NamingJudgment
abbrev Proposal := LifecycleClick.NamingProposal
abbrev NamingAnswer := LifecycleClick.NamingAnswer

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Use the selected reading, not a quotation from another mission. The
reader supplies the text at its hash. The answer supplies the judgment. -/
def accepts (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer) : Prop :=
  x.benefits = .none ∧ s.mission.entry.id = x.id ∧ s.mission.entry.link = none ∧
  a.passage.reading = x.text ∧ v.textHash = x.text.contentHash ∧
  a.passage.span.startByte < a.passage.span.endByte ∧ a.passage.span.endByte ≤ v.text.utf8ByteSize ∧
  a.independent ∧ a.verdict = .stated ∧ a.benefit.toList.all Char.isWhitespace = false ∧ a.receipt.toList.all Char.isWhitespace = false

/-- One naming, one answer. A positive judgment supplies a link, never a
typing, fill, or delivery. The second component is the one breadcrumb. -/
def act (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer) : SavedOn V × Answer :=
  (if accepts x s v a then
    { s with mission := { s.mission with entry := { s.mission.entry with
      link := SelectionMissionReading.key (.single a.benefit) } } }
   else s, a)

/-- The answer is appended once, separately from any typing or fill. -/
def record (wrap : Answer → EntryOn V) (step : SavedOn V × Answer) : SavedOn V :=
  {step.1 with trail := step.1.trail ++ [wrap step.2]}

theorem independent (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (h : accepts x s v a) : a.proposer ≠ "" ∧ a.judge ≠ "" ∧ a.judge ≠ a.proposer := by
  simpa [LifecycleClick.NamingJudgment.independent, and_assoc] using h.2.2.2.2.2.2.2.1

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

/-- The frame checks codes against the store. A code is not required
when the text states the benefit in its own words. -/
abbrev purpose := LifecycleClick.purpose

def retained (s : SavedOn V) (hash : String) : Bool :=
  s.mission.rows.any fun row =>
    decide (row.hole.typing ≠ .untyped ∧ row.hole.place.reading.contentHash = hash)

def holdsFor (s : SavedOn V) (r : Row String) (hash : String) :=
  (r.pin.any fun p => p.sha256 == hash) || retained s hash

/-- An operator names the benefit in the answer to the purpose return.
The return must immediately follow the proposer's finding. -/
def purposeAt (s : SavedOn V) (i : ℕ) : Option LifecycleTurn.MissionReading := do
  let .returned ds false ← s.trail[i]? | none
  guard (ds = purpose ∧ 0 < i)
  let .naming (.noneStated text _ _) ← s.trail[i-1]? | none
  return text

def backs (s : SavedOn V) (r : Row String) (b : String) : EntryOn V → Bool
  | .naming (.judged a true hash true) =>
    a.benefit == b && a.passage.reading.contentHash == hash && holdsFor s r hash
  | .operatorAnswer i words receipt true _ =>
    words == b && !(words.toList.all Char.isWhitespace) && !(receipt.toList.all Char.isWhitespace) &&
      (purposeAt s i).any fun text => holdsFor s r text.contentHash
  | _ => false

def waiting (r : Row String) (s : SavedOn V) :=
  r.kind == .none && s.mission.entry.id == r.id && s.mission.entry.link.isNone &&
    s.trail.any fun e => match e with
      | .naming (.noneStated text _ _) => r.pin.any fun p => p.sha256 == text.contentHash
      | _ => false

/-- A file name wins. An unnamed row can take a link only from its own
judgment or the answer to its purpose return. The row is awaiting an analysis of its expected benefit.
The publication and the file stay put. -/
def readRow (r : Row String) (saved : Option (SavedOn V)) : Row String :=
  match saved with
  | some s =>
    if r.kind = .none ∧ s.mission.entry.id = r.id then
      match s.mission.entry.link with
      | some (.inl b) =>
        if s.trail.any (backs s r b) then
          {r with kind := .single b, mission := {r.mission with link := some b}}
        else r
      | _ => r
    else r
  | none => r

theorem readAgain (r : Row String) (s : Option (SavedOn V)) :
    let x := readRow r s
    x.id = r.id ∧ readRow x s = x := by
  cases s with
  | none => exact ⟨rfl,rfl⟩
  | some s =>
    by_cases h : r.kind = .none ∧ s.mission.entry.id = r.id
    · cases l : s.mission.entry.link with
      | none => simp [readRow,h,l]
      | some b =>
        cases b with
        | inr bs => simp [readRow,h,l]
        | inl b =>
          simp only [readRow,if_pos h,l]
          split
          · exact ⟨rfl,by simp⟩
          · simp
    · simp [readRow,h]

theorem fileName (r : Row String) (saved : Option (SavedOn V)) (h : r.kind ≠ .none) :
    readRow r saved = r := by
  cases saved <;> simp [readRow,h]

theorem otherMission (r : Row String) (s : SavedOn V) (h : s.mission.entry.id ≠ r.id) :
    readRow r (some s) = r := by simp [readRow,h]

theorem unnamed (r : Row String) (s : SavedOn V) (h : s.mission.entry.link = none) :
    readRow r (some s) = r := by simp [readRow,h]

/-- A judgment can close a proposal only if the seats and the citation
are usable. Keep that fact at the time of the question. -/
def reviewed (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer) :=
  Decidable.decide (accepts x s v {a with verdict := .stated})

theorem acceptedReview (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (ok : accepts x s v a) : reviewed x s v a = true := by
  apply decide_eq_true
  exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,
    ok.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2.1,rfl,ok.2.2.2.2.2.2.2.2.2⟩

def judged (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer) :=
  record (fun answer => .naming (.judged answer (Decidable.decide (accepts x s v a)) x.text.contentHash (reviewed x s v a))) (act x s v a)

theorem readAccepted (r : Row String) (text : LifecycleTurn.MissionReading)
    (h : r.kind ≠ .set []) (v : ViewOn V) (s : SavedOn V) (a : Answer)
    (ok : accepts (fromRow r text h) s v a) (pin : r.pin = some text.source)
    (hash : text.contentHash = text.source.sha256) :
    let z := readRow r (some (judged (fromRow r text h) s v a))
    z.kind = .single a.benefit ∧ z.mission.link = some a.benefit ∧
    z.id = r.id ∧ z.pin = r.pin ∧
    ∀ hz : z.kind ≠ .set [], startingHole (fromRow z text hz) =
      (LifecycleStart.row (fromRow z text hz), .unrealised [a.benefit]) := by
  have named := accepted _ _ _ _ ok
  have empty : r.kind = .none := ok.1
  have id : (act (fromRow r text h) s v a).1.mission.entry.id = r.id := named.2.1
  have active : (judged (fromRow r text h) s v a).trail.any
      (backs (judged (fromRow r text h) s v a) r a.benefit) = true := by
    apply List.any_eq_true.mpr
    refine ⟨.naming (.judged a true text.contentHash),?_,?_⟩
    · rw [judged,oneEntry]
      simp only [decide_eq_true ok,acceptedReview _ _ _ _ ok]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp [backs,holdsFor,pin,show a.passage.reading = text from ok.2.2.2.1,hash]
  simp only [readRow, if_pos (And.intro empty (show (judged (fromRow r text h) s v a).mission.entry.id = r.id from id)),
    show (judged (fromRow r text h) s v a).mission.entry.link = some (.inl a.benefit) from named.1,active,if_true]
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
    (h : ∀ r ∈ i.raw.roster, r.kind = .none → ∀ s, i.saved r.id = some s →
      s.mission.entry.link = none) :
    decide i = WholeClickUnnamed.decide i := by
  apply (noChange i ?_).2
  intro r hr
  by_cases k : r.kind = .none
  · cases e : i.saved r.id with
    | none => rfl
    | some s => exact unnamed r s (h r hr k s e)
  · exact fileName _ _ k

/-- The selected row has no current name. Keep the prior judgments in
place, clearing only a superseded link before a new naming. -/
def unname (s : SavedOn V) :=
  {s with mission := {s.mission with entry := {s.mission.entry with link := none}}}

def refusedOn (s : SavedOn V) (hash benefit : String) : Prop :=
  ∃ a, EntryOn.naming (.judged a false hash true) ∈ s.trail ∧ a.verdict = .notStated ∧ a.benefit = benefit

/-- The proposing seat sees the excluded names before it supplies an answer.
A repeated proposal does not issue another question. -/
def available (s : SavedOn V) (text : LifecycleTurn.MissionReading) (b : String) :=
  ¬ refusedOn s text.contentHash b

def asked (x : StartInput) (s : SavedOn V) (v : ViewOn V) : Proposal → Option NamingAnswer
  | .propose a =>
    if available s x.text a.benefit then
      some (.judged a (Decidable.decide (accepts x (unname s) v a)) x.text.contentHash (reviewed x (unname s) v a))
    else none
  | .noneStated text proposer receipt =>
    if text = x.text ∧ v.textHash = x.text.contentHash ∧
        !(proposer.toList.all Char.isWhitespace) ∧ !(receipt.toList.all Char.isWhitespace) then
      some (.noneStated text proposer receipt)
    else none

/-- A naming has its own verdict. Replay the recorded move without a
second choice or an attempt. A negative judgment still leaves its entry. -/
def replay (s : SavedOn V) (a : NamingAnswer) : SavedOn V :=
  let t := unname s
  let u := match a with
    | .judged answer true _ true => {t with mission := {t.mission with entry := {t.mission.entry with
        link := some (.inl answer.benefit)}}}
    | _ => t
  LifecycleClick.appendPassive u (.naming a)

theorem replayJudgment (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer) :
    replay s (.judged a (Decidable.decide (accepts x (unname s) v a)) x.text.contentHash (reviewed x (unname s) v a)) = judged x (unname s) v a := by
  by_cases h : accepts x (unname s) v a
  · simp [judged,record,act,replay,h,acceptedReview _ _ _ _ h,LifecycleClick.appendPassive,
      SelectionMissionReading.key]
  · simp [judged,record,act,replay,h,LifecycleClick.appendPassive]

theorem oneNaming (s : SavedOn V) (a : NamingAnswer) :
    (replay s a).trail = s.trail ++ [.naming a] := by
  cases a with
  | judged a b _ valid => cases b <;> cases valid <;> rfl
  | noneStated => rfl

theorem noRepeat (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (h : a.verdict = .notStated) :
    asked x (replay s (.judged a false x.text.contentHash)) v (.propose a) = none := by
  have seen : refusedOn (replay s (.judged a false x.text.contentHash)) x.text.contentHash a.benefit :=
    ⟨a,by rw [oneNaming]; simp,h,rfl⟩
  simp [asked,available,seen]

theorem mechanical (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (fresh : available s x.text a.benefit) (bad : reviewed x (unname s) v a = false) :
    available (replay s (.judged a false x.text.contentHash false)) x.text a.benefit ∧
    asked x s v a = some (.judged a false x.text.contentHash false) := by
  refine ⟨?_,?_⟩
  · intro banned
    obtain ⟨b,mem,verdict,name⟩ := banned
    rw [oneNaming,List.mem_append,List.mem_singleton] at mem
    rcases mem with mem|eq
    · exact fresh ⟨b,mem,verdict,name⟩
    · cases eq
  · have no : ¬ accepts x (unname s) v a := fun ok =>
      Bool.false_ne_true (bad.symm.trans (acceptedReview _ _ _ _ ok))
    simp [asked,fresh,no,bad]

/-- A finite list of barred names always leaves another string.
Whether a further question is selected is decided by the score. -/
theorem anotherRefusal (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer) :
    ∃ b : Answer, asked x s v b = some (.judged b false x.text.contentHash (reviewed x (unname s) v b)) ∧
      b.passage.reading.contentHash = a.passage.reading.contentHash := by
  let size : EntryOn V → ℕ := fun e => match e with
    | .naming (.judged y false _ _) => y.benefit.toList.length
    | _ => 0
  let n := (s.trail.map size).sum + 1
  let b := {a with benefit := String.ofList (List.replicate n 'x'), verdict := .notStated}
  have fresh : available s x.text b.benefit := by
    rintro ⟨y,mem,_,eq⟩
    have bound : ∀ es : List (EntryOn V), ∀ e ∈ es, size e ≤ (es.map size).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e es ih =>
        intro z h
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp h with rfl | rest
        · exact Nat.le_add_right _ _
        · exact (ih _ rest).trans (Nat.le_add_left _ _)
    have le := bound _ _ mem
    change y.benefit.toList.length ≤ _ at le
    rw [eq] at le
    simp [b,n] at le
  have no : ¬ accepts x (unname s) v b := by simp [accepts,b]
  exact ⟨b,by simp [asked,fresh,no],rfl⟩

/-- The caller can distinguish a barred repeat from an unusable reply
using the proposal and the starting save. Neither creates a judgment. -/
def repeated (s : SavedOn V) (x : StartInput) : Proposal → Bool
  | .propose a => Decidable.decide (refusedOn s x.text.contentHash a.benefit)
  | .noneStated .. => false

theorem repeatedNone (s : SavedOn V) (x : StartInput) (v : ViewOn V) (p : Proposal)
    (h : repeated s x p = true) : asked x s v p = none := by
  cases p with
  | noneStated => contradiction
  | propose a =>
    simp only [repeated,decide_eq_true_eq] at h
    simp [asked,available,h]

/-- A single naming move has its own checkpoint. There is no cost
measurement for it. A purpose return is part of the closing store. -/
structure Turn where
  id : WholeClick.MissionId
  start : StartInput
  before : LifecycleClick.Saved
  view : LifecycleClick.View
  base : Store
  proposal : Proposal
  answer : Option NamingAnswer

def Turn.last (t : Turn) := t.answer.elim (unname t.before) (replay t.before)

/-- A failed naming has no work left over. Read the previous bare
ending in the same way as for a fit. -/
def Turn.lengthEntry (t : Turn) (n : ℕ) :=
  EntryOn.lengthReached (V := Unit) n false false
    (t.answer.toList.flatMap fun a => WholeClick.remaining t.last t.view (.naming a))
    (WholeClick.previousBare t.last.trail.reverse)

/-- The naming branch has one move. Silence or a duplicate adds
only its ending. A finding of no stated benefit ends by return. -/
def Turn.closed (t : Turn) :=
  match t.answer with
  | some (.noneStated ..) => LifecycleClick.appendReturn t.last purpose false
  | some (.judged _ true _ true) => t.last
  | _ => LifecycleClick.appendPassive t.last (t.lengthEntry 1)

/-- The proposal belongs to the turn alone. A judgment carries its
review bit. Without a judgment, check the proposed name against the
starting trail to distinguish a repeat from a reply the click cannot use. -/
inductive NoGain where
  | notStated | fault | repeatName
  deriving DecidableEq

def Turn.why (t : Turn) : Option NoGain :=
  match t.answer with
  | some (.noneStated ..) | some (.judged _ true _ true) => none
  | some (.judged a false _ true) =>
    if a.verdict = .notStated then some .notStated else some .fault
  | some (.judged ..) => some .fault
  | none => if repeated t.before t.start t.proposal then some .repeatName else some .fault

theorem oneReason (t : Turn) :
    t.closed.trail = t.last.trail ++ [t.lengthEntry 1] ↔
      ∃! why, t.why = some why := by
  have unique (x : Option NoGain) : (∃! why, x = some why) ↔ x.isSome = true := by
    cases x <;> simp [ExistsUnique]
  rw [unique]
  cases h : t.answer with
  | none =>
    by_cases hr : repeated t.before t.start t.proposal = true <;> simp [Turn.closed,Turn.why,h,LifecycleClick.appendPassive,hr]
  | some a =>
    cases a with
    | noneStated =>
      simp [Turn.closed,Turn.why,h,LifecycleClick.appendReturn,Turn.lengthEntry]
    | judged a accepted hash checked =>
      cases accepted <;> cases checked <;>
        by_cases hv : a.verdict = .notStated <;> simp [Turn.closed,Turn.why,h,LifecycleClick.appendPassive,hv]

def Turn.storeAt (t : Turn) (k : ℕ) : Store :=
  if k = 0 then t.base
  else Function.update t.base t.id (some (WholeClick.persisted t.closed))

def Turn.store (t : Turn) := t.storeAt WholeClick.plannedLength

theorem checkpoint (t : Turn) (a : NamingAnswer) (h : t.answer = some a) :
    t.storeAt 0 = t.base ∧ ∀ k, 0 < k →
      t.storeAt k t.id = some (WholeClick.persisted t.closed) ∧
      (t.last).trail = t.before.trail ++ [.naming a] := by
  refine ⟨by simp [Turn.storeAt],fun k hk => ?_⟩
  simp [Turn.storeAt,h,hk.ne',Turn.last,oneNaming]

theorem otherStore (t : Turn) (k : ℕ) (id : String) (ne : id ≠ t.id) :
    t.storeAt k id = t.base id := by
  unfold Turn.storeAt
  split
  · rfl
  · exact Function.update_of_ne ne _ _

theorem replayAfter (t : Turn) (a : NamingAnswer) (h : t.answer = some a) :
    t.last = replay t.before a ∧ t.store t.id = some (WholeClick.persisted t.closed) :=
  ⟨by simp [Turn.last,h],((checkpoint t a h).2 WholeClick.plannedLength (by decide)).1⟩

theorem lengthReading (t : Turn) (a : Answer) (h : t.answer = some (.judged a true))
    (hash : a.passage.reading.contentHash = t.view.textHash) (n : ℕ) :
    SelectionFeasibility.readings (LifecycleClick.appendPassive t.last (t.lengthEntry n)) =
      SelectionFeasibility.readings t.last ++
        if WholeClick.previousBare t.last.trail.reverse then [.recordedMismatch] else [] := by
  have link : t.last.mission.entry.link = some (.inl a.benefit) := by
    rw [Turn.last,h]; rfl
  rw [Turn.lengthEntry,SelectionFeasibility.lengthReading _ _ _ _ _ _]
  simp [h,WholeClick.remaining,hash,link,LifecycleClick.oneLengthGrace]
  cases WholeClick.previousBare t.last.trail.reverse <;> rfl

theorem bareReturn (s : SavedOn V) (a : NamingAnswer) (ds : LifecycleClick.ReturnReasons) :
    SelectionFeasibility.readings (LifecycleClick.appendReturn (replay s a) ds false) =
      SelectionFeasibility.readings s ++ [.recordedMismatch] := by
  have eq : SelectionFeasibility.readings (replay s a) = SelectionFeasibility.readings s := by
    unfold SelectionFeasibility.readings
    rw [oneNaming,SelectionFeasibility.scanNaming]
  rw [SelectionFeasibility.returned,eq]
  rfl

theorem refusedSave (s : SavedOn V) (a : Answer) (h : s.mission.entry.link = none) :
    replay s (.judged a false) = LifecycleClick.appendPassive s (.naming (.judged a false)) := by
  have e : unname s = s := by
    rcases s with ⟨⟨⟨id,link,needs,del,sc⟩,rows,stated,goals⟩,trail,splits,current⟩
    change link = none at h
    subst link
    rfl
  simp [replay,e]

theorem passive (s : SavedOn V) (a : NamingAnswer) (v : ViewOn V) (ps : WholeClick.Supply V) :
    let t := LifecycleClick.appendPassive s (.naming a)
    LifecycleClick.judgments t.trail = LifecycleClick.judgments s.trail ∧
    (∀ i, LifecycleClick.typingBelief t i = LifecycleClick.typingBelief s i) ∧
    LifecycleClick.finish t = LifecycleClick.finish s ∧ LifecycleClick.delivered t = LifecycleClick.delivered s ∧
    SelectionFeasibility.fromSave (some t) = SelectionFeasibility.fromSave (some s) ∧
    t.current = s.current ∧
    (∀ row, LifecyclePlanBoundary.credited t.mission row ↔ LifecyclePlanBoundary.credited s.mission row) ∧
    LifecycleClick.actions v t = LifecycleClick.actions v s ∧
    WholeClick.plan t v ps = WholeClick.plan s v ps := by
  have quiet := LifecycleClick.namingPassive (V := V) a
  refine ⟨LifecycleClick.passiveJudgments _ _ quiet,fun i => LifecycleClick.passiveBelief _ _ quiet i,
    rfl,rfl,?_,rfl,fun _ => Iff.rfl,LifecycleClick.passiveActions v s _ quiet,
    WholeClick.passivePlan s v _ quiet ps⟩
  simp only [SelectionFeasibility.fromSave,Option.elim_some,SelectionFeasibility.namingReadings]

/-- Choose before executing the plan. The naming branch never runs
WholeClick.complete, even if a repeated proposal left no move. -/
def naming (i : ClickInput) (a : Proposal) : Option Turn :=
  match decide i with
  | .work _ _ r x s v _ _ =>
    if r.kind = .none then some ⟨r.id,x,s,v,i.saved,a,asked x s v a⟩ else none
  | _ => none

/-- The selected save is persisted on either verdict. No working counts
survive the move. -/
theorem namingSaved (i : ClickInput) (a : Proposal) (t : Turn)
    (h : naming i a = some t) :
    (∃ s, t.store t.id = some s ∧ s.current = none) ∧
      ∀ j, j ≠ t.id → t.store j = i.saved j := by
  unfold naming at h
  cases d : decide i with
  | noMission | error => simp [d] at h
  | work _ _ r x s v _ _ =>
    simp only [d] at h
    split at h
    · cases h
      refine ⟨⟨WholeClick.persisted (Turn.closed ⟨r.id,x,s,v,i.saved,a,asked x s v a⟩),?_,rfl⟩,fun j ne => otherStore _ _ _ ne⟩
      simp [Turn.store,Turn.storeAt,show WholeClick.plannedLength ≠ 0 by decide]
    · contradiction

theorem namingClean (i : ClickInput) (a : Proposal) (t : Turn)
    (h : naming i a = some t)
    (clean : ∀ id s, i.saved id = some s → s.current = none) :
    ∀ id s, t.store id = some s → s.current = none := by
  obtain ⟨⟨u,here,empty⟩,other⟩ := namingSaved i a t h
  intro j s saved
  by_cases eq : j = t.id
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

def awaiting (i : ClickInput) :=
  (i.raw.roster.filter fun r => r.mission.inScope && !r.mission.delivered &&
    (i.saved r.id).any fun s => !LifecycleClick.delivered s && waiting r s).length

/-- Only the purpose question can stay open across later naming turns.
A later purpose return replaces the earlier one. An ordinary return,
ordinary work, an accepted name or a positive answer closes it. -/
def stillOpen (hash : String) : EntryOn V → Bool
  | .naming (.judged _ false asked _) => asked == hash
  | .lengthReached 1 false false [] _ | .skim _ | .operatorAnswer _ _ _ false _ => true
  | _ => false

def canName (r : Row String) (s : SavedOn V) (index : ℕ) (words receipt : String) : Prop :=
  r.kind = .none ∧ s.mission.entry.id = r.id ∧ s.mission.entry.link = none ∧
  (purposeAt s index).any (fun text => r.pin.any (fun p => p.sha256 == text.contentHash) &&
    (s.trail.drop (index+1)).all (stillOpen text.contentHash)) ∧
  !(words.toList.all Char.isWhitespace) ∧ !(receipt.toList.all Char.isWhitespace)

/-- The purpose answer supplies a link. Its reason never resets a belief. -/
theorem purposeNoRestore (s : SavedOn V) :
    LifecycleClick.restore s purpose = s ∧ LifecycleClick.restoredIds s purpose = [] := by
  have blocked (i : String) : LifecycleClick.putsBack purpose i = false := by
    simp [LifecycleClick.putsBack,LifecycleClick.purpose]
  have keep (r : LifecycleHoleRows.Row) : LifecycleClick.resetRow s purpose r = r :=
    LifecycleClick.keptRow _ _ _ (by simp [LifecycleClick.purpose]) (.inr (blocked _))
  constructor
  · have mapped : s.mission.rows.map (LifecycleClick.resetRow s purpose) = s.mission.rows := by
      rw [show LifecycleClick.resetRow s purpose = id from funext keep,List.map_id]
    simp [LifecycleClick.restore,mapped]
    cases s with
    | mk m trail splits current => cases m; rfl
  · simp [LifecycleClick.restoredIds,blocked]

/-- Keep the existing answer entry and restoration. Only the test for an
open purpose question differs from the ordinary answer to an ending. -/
def supplyName (s : SavedOn V) (index : ℕ) (words receipt : String) :=
  let t := LifecycleClick.appendPassive (LifecycleClick.restore s purpose)
    (.operatorAnswer index words receipt true (LifecycleClick.restoredIds s purpose))
  {t with mission := {t.mission with entry := {t.mission.entry with link := some (.inl words)}}}

def answerPurpose (st : Store) (r : Row String) (index : ℕ) (words receipt : String) : Store :=
  match st r.id with
  | some s =>
    if canName r s index words receipt then
      Function.update st r.id (some (supplyName s index words receipt))
    else st
  | none => st

theorem purposeAnswer (st : Store) (r : Row String) (index : ℕ) (words receipt : String)
    (s : LifecycleClick.Saved) (saved : st r.id = some s)
    (ok : canName r s index words receipt) :
    let t := supplyName s index words receipt
    answerPurpose st r index words receipt r.id = some t ∧
    t.mission.entry.link = some (.inl words) ∧
    t.trail = s.trail ++ [.operatorAnswer index words receipt true (LifecycleClick.restoredIds s purpose)] := by
  simp only [answerPurpose,saved,if_pos ok,Function.update_self]
  exact ⟨trivial,rfl,rfl⟩

theorem afterNaming (r : Row String) (s : SavedOn V) (index : ℕ) (words receipt : String)
    (text : LifecycleTurn.MissionReading) (h : purposeAt s index = some text)
    (same : r.pin.any (fun p => p.sha256 == text.contentHash) = true)
    (row : r.kind = .none) (id : s.mission.entry.id = r.id)
    (empty : s.mission.entry.link = none)
    (suffix : (s.trail.drop (index+1)).all (stillOpen text.contentHash) = true)
    (name : words.toList.all Char.isWhitespace = false)
    (ticket : receipt.toList.all Char.isWhitespace = false) :
    canName r s index words receipt := by
  simp [canName,h,same,row,id,empty,suffix,name,ticket]

theorem openAfter (hash : String) (es : List (EntryOn V)) (h : es.all (stillOpen hash) = true)
    (a : Answer) (checked previous : Bool) :
    (es ++ [EntryOn.naming (V := V) (.judged a false hash checked), .lengthReached 1 false false [] previous]).all
      (stillOpen hash) = true ∧
    (es ++ [EntryOn.lengthReached (V := V) 1 false false [] previous]).all (stillOpen hash) = true := by
  simp [List.all_append,h,stillOpen]

theorem closedPurpose (r : Row String) (s : SavedOn V) (index : ℕ) (words receipt : String)
    (h : s.mission.entry.link ≠ none ∨ r.kind ≠ .none ∨
      ∀ text, purposeAt s index = some text →
        r.pin.any (fun p => p.sha256 == text.contentHash) = false ∨
        (s.trail.drop (index+1)).all (stillOpen text.contentHash) = false) :
    ¬ canName r s index words receipt := by
  rintro ⟨row,_,link,opened,_⟩
  rcases h with bad|bad|bad
  · exact bad link
  · exact bad row
  · cases e : purposeAt s index with
    | none => simp [e] at opened
    | some text =>
      rcases bad text e with stale|closed
      · simp [e,stale] at opened
      · simp [e,closed] at opened

/-- The file supplies its own link. A link on an unnamed row must have
a matching trail place. An older save with no such place is unverified. -/
inductive Origin where
  | file
  | naming (index : ℕ)
  | operator (index : ℕ)
  deriving DecidableEq

def origin (r : Row String) (s : SavedOn V) : Option Origin :=
  if s.mission.entry.id ≠ r.id then none
  else if r.kind ≠ .none then
    if SelectionMissionReading.key r.kind = s.mission.entry.link then some .file else none
  else match s.mission.entry.link with
    | some (.inl b) => s.trail.zipIdx.reverse.findSome? fun (e,i) =>
        if backs s r b e then
          match e with
          | .naming _ => some (.naming i)
          | .operatorAnswer .. => some (.operator i)
          | _ => none
        else none
    | _ => none

/-- With no remaining work there is no grace, even for the first
length ending. The name itself contributes no reading. -/
theorem refusedReading (t : Turn)
    (h : t.answer = none ∨ ∃ a hash checked, t.answer = some (.judged a false hash checked)) :
    SelectionFeasibility.readings t.closed =
      SelectionFeasibility.readings t.before ++ [.recordedMismatch] := by
  have quiet : SelectionFeasibility.readings t.last = SelectionFeasibility.readings t.before := by
    rcases h with none | ⟨a,hash,checked,refused⟩
    · rw [Turn.last,none]; rfl
    · rw [Turn.last,refused]
      change SelectionFeasibility.readings (replay t.before (.judged a false hash checked)) = _
      unfold SelectionFeasibility.readings
      rw [oneNaming,SelectionFeasibility.scanNaming]
  have finish : t.closed = LifecycleClick.appendPassive t.last (t.lengthEntry 1) ∧
      t.lengthEntry 1 = .lengthReached 1 false false [] (WholeClick.previousBare t.last.trail.reverse) := by
    rcases h with none | ⟨a,hash,checked,refused⟩
    · rw [Turn.closed,Turn.lengthEntry,none]; exact ⟨rfl,rfl⟩
    · rw [Turn.closed,Turn.lengthEntry,refused]; exact ⟨rfl,rfl⟩
  rw [finish.1,finish.2,SelectionFeasibility.lengthReading _ _ _ _ _ _,quiet]
  rfl

theorem noGain (t : Turn) (h : t.answer = none) :
    t.store t.id = some (WholeClick.persisted t.closed) ∧
    t.closed.trail = t.before.trail ++ [.lengthReached 1 false false []
      (WholeClick.previousBare t.before.trail.reverse)] := by
  simp only [Turn.store,Turn.storeAt,if_neg (show WholeClick.plannedLength ≠ 0 by decide),
    Function.update_self,Turn.closed,Turn.lengthEntry,Turn.last,h]
  exact ⟨trivial,rfl⟩

theorem acceptedReading (t : Turn) (a : Answer) (hash : String)
    (h : t.answer = some (.judged a true hash true)) :
    SelectionFeasibility.readings t.closed = SelectionFeasibility.readings t.before := by
  rw [Turn.closed,Turn.last,h]
  change SelectionFeasibility.readings (replay t.before (.judged a true hash true)) = _
  unfold SelectionFeasibility.readings
  rw [oneNaming,SelectionFeasibility.scanNaming]

theorem missingReading (t : Turn) (text : LifecycleTurn.MissionReading) (seat ticket : String)
    (h : t.answer = some (.noneStated text seat ticket)) :
    SelectionFeasibility.readings t.closed = SelectionFeasibility.readings t.before ++ [.recordedMismatch] := by
  rw [Turn.closed,Turn.last,h]
  exact bareReturn t.before (.noneStated text seat ticket) purpose

/-- The actual two-outcome risk of the blocked, one-step policy.
Even the less severe of these two failure counts puts its G above stop. -/
theorem failedScore (p : ℝ) (pos : 0 < p) (low : p ≤ 2/11) :
    let g := SelectionFeasibility.stop + p * Real.log p +
      (1-p) * Real.log ((1-p)*10) - 1/4
    SelectionFeasibility.score SelectionFeasibility.preference p (3/5) .focused false 1 =
      some (.ok g) ∧ SelectionFeasibility.stop < g := by
  have hi : p < 1 := by linarith
  dsimp only
  rw [SelectionFeasibility.blockedScore pos hi]
  norm_num
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at a
  have b := mul_le_mul_of_nonneg_left a pos.le
  rw [mul_sub,mul_inv_cancel₀ pos.ne',mul_one] at b
  have c := Real.log_lt_log (by norm_num : (0:ℝ) < 2^3) (show (2:ℝ)^3 < (1-p)*10 by linarith)
  rw [Real.log_pow] at c
  have d : (1-p) * (3 * (0.69:ℝ)) < (1-p) * Real.log ((1-p)*10) := by
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    norm_num at c
    linarith [Real.log_two_gt_d9]
  linarith

theorem namingScores :
    let a := SelectionFeasibility.chance (SelectionFeasibility.belief [])
    let b := SelectionFeasibility.chance (SelectionFeasibility.belief [.recordedMismatch])
    let c := SelectionFeasibility.chance (SelectionFeasibility.belief [.recordedMismatch,.recordedMismatch])
    a = 2/3 ∧ b = 2/11 ∧ c = 2/83 ∧
    ∃ (g h j : ℝ),
      SelectionFeasibility.score SelectionFeasibility.preference a (3/5) .focused false 1 = some (.ok g) ∧
      SelectionFeasibility.score SelectionFeasibility.preference b (3/5) .focused false 1 = some (.ok h) ∧
      SelectionFeasibility.score SelectionFeasibility.preference c (3/5) .focused false 1 = some (.ok j) ∧
      g < SelectionFeasibility.stop ∧ SelectionFeasibility.stop < h ∧ SelectionFeasibility.stop < j := by
  dsimp only
  rw [SelectionFeasibility.initial,SelectionFeasibility.mismatch,SelectionFeasibility.twice]
  obtain ⟨g,good,win⟩ := SelectionFeasibility.freshBlocked (3/5) .focused 1 le_rfl
  rw [SelectionFeasibility.initial] at good
  have once := failedScore (2/11) (by norm_num) le_rfl
  have twice := failedScore (2/83) (by norm_num) (by norm_num)
  exact ⟨rfl,rfl,rfl,g,_,_,good,once.1,twice.1,win,once.2,twice.2⟩

theorem blank (x : StartInput) (s : SavedOn V) (v : ViewOn V) (a : Answer)
    (h : a.benefit.toList.all Char.isWhitespace = true ∨ a.receipt.toList.all Char.isWhitespace = true) :
    ¬ accepts x s v a := by
  intro ok
  rcases h with b|r
  · exact Bool.false_ne_true (ok.2.2.2.2.2.2.2.2.2.1.symm.trans b)
  · exact Bool.false_ne_true (ok.2.2.2.2.2.2.2.2.2.2.symm.trans r)

theorem noTarget (s : SavedOn V) (a : NamingAnswer) :
    LifecycleClick.answerTarget (replay s a) s.trail.length = none := by
  unfold LifecycleClick.answerTarget
  rw [oneNaming]
  simp

/-- A work move cannot leave a trail made solely of passive entries.
A split may use a saved draft without adding an entry; the draft itself
is already work. A fit batch, a supply and even a refusal leave work. -/
theorem ordinaryWork (c : ViewOn V) (s : SavedOn V) (a : LifecycleClick.Action)
    (v : LifecycleClick.VerdictOn V) (live : a ≠ .done) (active : a ≠ .stop) :
    ∃ e ∈ (LifecycleClick.apply c s a v).trail, ¬ LifecycleClick.Passive e := by
  by_cases old : ∃ e ∈ s.trail, ¬ LifecycleClick.Passive e
  · obtain ⟨e,h,work⟩ := old
    exact ⟨e,(LifecycleClick.applyPrefix c s a v).subset h,work⟩
  have empty (id : String) : LifecycleSplit.pending c s id = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p mem
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp mem
    cases e <;> try contradiction
    exact old ⟨_,he,by simp [LifecycleClick.Passive]⟩
  have batch (id : String) (x : LifecyclePatternInput.FittedPattern V × String × LifecycleClick.FitReply)
      (xs : List (LifecyclePatternInput.FittedPattern V × String × LifecycleClick.FitReply)) :
      ∃ e ∈ ((x::xs).foldl (LifecycleClick.recordFit c id) s).trail, ¬ LifecycleClick.Passive e := by
    have grow (t : SavedOn V) (entries : List (LifecyclePatternInput.FittedPattern V × String × LifecycleClick.FitReply)) :
        t.trail <+: (entries.foldl (LifecycleClick.recordFit c id) t).trail := by
      induction entries generalizing t with
      | nil => exact List.prefix_rfl
      | cons x xs ih =>
        rw [List.foldl_cons]
        exact (List.prefix_append _ _).trans (ih (LifecycleClick.recordFit c id t x))
    rw [List.foldl_cons]
    suffices ∃ e ∈ (LifecycleClick.recordFit c id s x).trail, ¬ LifecycleClick.Passive e by
      obtain ⟨e,h,work⟩ := this
      exact ⟨e,(grow _ _).subset h,work⟩
    rcases x with ⟨p,q,d⟩
    simp only [LifecycleClick.recordFit]
    split_ifs <;> simp [LifecycleClick.Passive]
  have added (es : List (EntryOn V)) (e : EntryOn V) (work : ¬ LifecycleClick.Passive e) :
      ∃ f ∈ es ++ [e], ¬ LifecycleClick.Passive f :=
    ⟨e,List.mem_append_right _ (List.mem_singleton_self _),work⟩
  have wrong (a : LifecycleClick.Action) (reason : LifecycleClick.Rejection) (reply : LifecycleClick.Answer V) :
      ∃ f ∈ s.trail ++ [.rejected a reason reply], ¬ LifecycleClick.Passive f :=
    added _ _ (by simp [LifecycleClick.Passive])
  cases a <;> induction v <;> dsimp only [LifecycleClick.apply] <;> try contradiction
  all_goals try exact wrong _ _ _
  case attemptFill.withReading reply i o ih =>
    cases reply <;> dsimp only <;> try exact wrong _ _ _
    all_goals split
    all_goals first
      | exact ih
      | obtain ⟨e,h,w⟩ := ih
        exact ⟨e,(LifecycleSplit.Refuted.recordedPrefix _ _ _ _).subset h,w⟩
  case splitBy.review => simp [LifecycleSplit.reviewReply,empty,LifecycleClick.Passive]
  case writePattern.supply =>
    unfold LifecycleClick.supplyTrail
    dsimp only
    split_ifs <;> try exact wrong _ _ _
    all_goals
      rw [← List.append_assoc]
      exact added _ _ (by simp [LifecycleClick.Passive])
  case fitRow.fit id xs =>
    cases xs with
    | nil => exact wrong _ _ _
    | cons x xs => exact batch id x xs
  case askSplit.proposals =>
    unfold LifecycleSplit.askReply
    split
    · exact added _ _ (by simp [LifecycleClick.Passive])
    · exact wrong _ _ _
  all_goals
    repeat' first
      | exact wrong _ _ _
      | exact added _ _ (by simp [LifecycleClick.Passive])
      | rw [LifecycleSplit.restoreTrail]
      | split

/-- Only the one-move naming branch can leave a bare length ending in
the preamble. The ordinary driver has a work entry before any such end. -/
theorem ordinaryEnd (reply : WholeClick.ReplyOn V) (n : ℕ) (s : SavedOn V) (v : ViewOn V)
    (ps : WholeClick.Supply V) (frame : Option (WholeClick.Frame V)) (tab : LifecycleCostLearning.Table) (book : LifecyclePreferenceTable.Book)
    (m : ℕ) (h : (WholeClick.drive reply n s v ps frame tab book).ending = .lengthReached m) :
    m = n ∧ s.trail <+: (WholeClick.drive reply n s v ps frame tab book).last.trail := by
  induction n generalizing m s v ps tab book with
  | zero =>
    rw [WholeClick.drive] at h
    split at h <;> cases h
    exact ⟨rfl,List.prefix_rfl⟩
  | succ n ih =>
    rw [WholeClick.driveStepDefault] at h ⊢
    cases p : WholeClick.plan s v ps <;> simp only [p] at h ⊢ <;> try contradiction
    cases frame <;> try dsimp only at h ⊢
    case' some =>
      split at h <;> try contradiction
      rw [if_neg (by assumption)]
    all_goals generalize he : (WholeClick.drive reply n _ _ _ _ _ _).ending = e at h
    all_goals cases e <;> simp [WholeClick.Ending.advance] at h
    all_goals obtain ⟨eq,pre⟩ := ih _ _ _ _ _ _ he
    all_goals exact ⟨h.symm.trans (congrArg Nat.succ eq), (LifecycleClick.applyPrefix _ _ _ _).trans pre⟩

theorem ordinaryLength (reply : WholeClick.ReplyOn V) (s : SavedOn V) (v : ViewOn V)
    (ps : WholeClick.Supply V) (frame : Option (WholeClick.Frame V)) (tab : LifecycleCostLearning.Table) (book : LifecyclePreferenceTable.Book)
    (m : ℕ) (h : (WholeClick.drive reply WholeClick.plannedLength s v ps frame tab book).ending = .lengthReached m) :
    m = WholeClick.plannedLength ∧
    ∃ e ∈ (WholeClick.drive reply WholeClick.plannedLength s v ps frame tab book).saved.trail,
      ¬ LifecycleClick.Passive e := by
  refine ⟨(ordinaryEnd _ _ _ _ _ _ _ _ _ h).1,?_⟩
  rw [WholeClick.TraceOn.saved,h]
  rw [show WholeClick.plannedLength = 3+1 from rfl,WholeClick.driveStepDefault] at h ⊢
  cases p : WholeClick.plan s v ps <;> simp only [p] at h ⊢ <;> try contradiction
  rename_i a t b
  have ne := (WholeClick.plannedOffered _ _ _ _ _ _ p).1
  have live : a ≠ .done := by
    intro eq
    have mem := (WholeClick.plannedOffered _ _ _ _ _ _ p).2
    rw [eq,SituatedNextMove.planMenu,Finset.mem_union] at mem
    rcases mem with ordinary | extra
    · simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,
        List.mem_toFinset,List.mem_flatMap] at ordinary
      rcases ordinary with bad | ⟨r,_,row⟩
      · contradiction
      split_ifs at row <;> simp [LifecycleClick.offer] at row
      all_goals split_ifs at row <;> simp at row
    · obtain ⟨x,_,bad⟩ := List.mem_map.mp (List.mem_toFinset.mp extra)
      cases x <;> contradiction
  obtain ⟨e,mem,work⟩ := ordinaryWork v s a (reply s v a) live ne
  cases frame <;> try dsimp only at h ⊢
  case' some =>
    split at h <;> try contradiction
    rw [if_neg (by assumption)]
  all_goals generalize he : (WholeClick.drive reply 3 _ _ _ _ _ _).ending = k at h
  all_goals cases k <;> simp [WholeClick.Ending.advance] at h
  all_goals have pre := (ordinaryEnd _ _ _ _ _ _ _ _ _ he).2
  all_goals exact ⟨e,List.mem_append_left _ (pre.subset mem),work⟩

theorem ordinaryStarted (reply : WholeClick.ReplyOn V) (s : SavedOn V) (v : ViewOn V)
    (ps : WholeClick.Supply V) (frame : Option (WholeClick.Frame V)) (tab : LifecycleCostLearning.Table) (book : LifecyclePreferenceTable.Book)
    (m : ℕ) (h : (WholeClick.drive reply WholeClick.plannedLength s v ps frame tab book).ending = .lengthReached m) :
    LifecycleClick.begun (some (WholeClick.persisted
      (WholeClick.drive reply WholeClick.plannedLength s v ps frame tab book).saved)) = true := by
  obtain ⟨_,e,mem,work⟩ := ordinaryLength _ _ _ _ _ _ _ _ h
  have quiet : LifecycleClick.skimOnly (WholeClick.drive reply WholeClick.plannedLength s v ps frame tab book).saved ≠ true := by
    intro yes
    exact work (LifecycleClick.preamblePassive _ _ (List.isEmpty_iff.mp
      (Bool.and_eq_true_iff.mp yes).2) e mem)
  change (!LifecycleClick.skimOnly (WholeClick.drive reply WholeClick.plannedLength s v ps frame tab book).saved) = true
  simp [quiet]

theorem started (x : StartInput) (f : V) (s : SavedOn V) (l : LifecycleClick.JudgedList V)
    (h : LifecycleClick.skimOnly s = true) (ok : l.issue x.text.contentHash = none) :
    let t := LifecycleClick.resumeOn x f (some s) (some l)
    LifecycleClick.begun (some s) = false ∧ t.trail = s.trail ++ [EntryOn.conditions l] ∧
    t.mission = (LifecycleClick.freshFor x l.goals).mission ∧
    LifecycleSplit.parentStatement t (LifecycleStart.row x) = some l := by
  have all : LifecycleClick.preamble s.trail false = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).2
  have drop : LifecycleClick.preamble (s.trail ++ [EntryOn.conditions l]) false = [.conditions l] :=
    LifecycleClick.preambleList _ _ _ [] all
  have hash : l.textHash = x.text.contentHash := by
    by_contra bad
    simp [LifecycleClick.JudgedList.issue,bad] at ok
  simp only [LifecycleClick.resumeOn,h,ok,decide_true,Bool.and_self,if_true,
    LifecycleClick.begun,Option.any_some,Bool.not_true]
  refine ⟨trivial,trivial,trivial,?_⟩
  simp [LifecycleSplit.parentStatement,drop,LifecycleStart.row,hash]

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

theorem beforeFixed : ready before = before := (noChange before (by
    intro r hr
    simp [before,i3,WholeClickUnnamed.Example.i1,mixed,WholeClick.Example.raw] at hr
    rcases hr with rfl | rfl | rfl
    · rw [show e.id = "e" from rfl, absent "e" (by decide)]; rfl
    · exact fileName _ _ (by decide)
    · rw [show b.id = "b" from rfl,absent "b" (by decide)]; rfl)).1

theorem beforeField : (WholeClickDelivered.ready before).raw = after := by
    change WholeClickDelivered.feed before.saved mixed = _
    rw [savedA]
    exact congrArg (fun r : Raw => {r with budget := 120}) WholeClickDelivered.Example.feed3

/-- Costs affect the working copy, not this selection. -/
theorem firstWith (costs : LifecycleCostLearning.Table) :
    let i := {before with costs}
    let s := WholeClick.working i (LifecycleClick.resume xb none)
    decide i = .work (run after) 1 b xb s view (WholeClick.plan s view (i.patterns "b") i.fuel) (i.patterns "b") := by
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

def savedB := judged xb (LifecycleClick.resume xb none) view answer
def next : ClickInput := {before with saved := Function.update before.saved "b" (some savedB)}

theorem positive : accepts xb (LifecycleClick.resume xb none) view answer := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel,le_rfl,by decide +kernel,rfl,by decide +kernel,by decide +kernel⟩

theorem savedBClean : savedB.current = none := by
  simp [savedB,judged,record,act,positive]
  rfl

theorem namedClick :
    (naming before answer).map Turn.store = some next.saved ∧ next.saved "a" = before.saved "a" ∧
    next.saved "b" = some savedB ∧ savedB.mission.entry.link = some (.inl answer.benefit) := by
  rw [naming,first]
  have ok : available (LifecycleClick.resume xb none) xb.text answer.benefit := by
    simp [available,refusedOn,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor]
  simp only [show b.kind = .none from rfl,if_true,asked,if_pos ok,Option.map_some,Turn.store,
    Turn.storeAt,if_neg (show WholeClick.plannedLength ≠ 0 by decide),
    Turn.closed,Turn.last,Option.elim_some,replayJudgment]
  have fresh : unname (LifecycleClick.resume xb none) = LifecycleClick.resume xb none := rfl
  rw [fresh]
  refine ⟨?_,by simp [next],by simp [next],(accepted _ _ _ _ positive).1⟩
  unfold next savedB judged act
  rw [if_pos positive,decide_eq_true positive,acceptedReview _ _ _ _ positive]
  rfl

def charged := LifecycleCostLearning.update LifecycleCostLearning.initial
  (LifecycleCostLearning.Example.high "old")

/-- The high receipt is visible on the working copy. A refusal keeps
its own entry and the accepted answer still gives next.saved. -/
theorem chargedNaming :
    let i := {before with costs := charged}
    let s := WholeClick.working i (LifecycleClick.resume xb none)
    s.current = some (LifecyclePreferenceTable.project charged.counts i.preferences) ∧
    (naming i answer).map Turn.store = some next.saved ∧
    (naming i (.propose {answer with verdict := .notStated})).map Turn.store =
      some (Function.update before.saved "b" (some
        (LifecycleClick.appendPassive (replay (LifecycleClick.resume xb none)
          (.judged {answer with verdict := .notStated} false)) (.lengthReached 1 false false)))) ∧
    next.saved "b" = some savedB ∧ savedB.current = none := by
  dsimp only
  rw [naming,firstWith,naming,firstWith]
  refine ⟨rfl,?_,?_,namedClick.2.2.1,?_⟩
  · have ok : available (WholeClick.working {before with costs := charged}
        (LifecycleClick.resume xb none)) xb.text answer.benefit := by
      simp [available,refusedOn,WholeClick.working,show charged.seen ≠ ∅ by decide,LifecycleClick.resume,LifecycleClick.resumeOn,
        LifecycleClick.fresh,LifecycleClick.freshFor]
    have yes : accepts xb (unname (WholeClick.working {before with costs := charged}
        (LifecycleClick.resume xb none))) view answer := positive
    simp only [show b.kind = .none from rfl,if_true,asked,if_pos ok,decide_eq_true yes,acceptedReview _ _ _ _ yes,
      Option.map_some,Turn.store,Turn.storeAt,if_neg (show WholeClick.plannedLength ≠ 0 by decide),
      Turn.closed,Turn.last,Option.elim_some]
    unfold next savedB judged act
    rw [if_pos positive,decide_eq_true positive,acceptedReview _ _ _ _ positive]
    rfl
  · let a := {answer with verdict := .notStated}
    let s := WholeClick.working {before with costs := charged} (LifecycleClick.resume xb none)
    have ok : available s xb.text a.benefit := by
      simp [s,available,refusedOn,WholeClick.working,show charged.seen ≠ ∅ by decide,LifecycleClick.resume,
        LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor]
    have no : ¬ accepts xb (unname s) view a := by simp [accepts,a]
    have valid : reviewed xb (unname s) view a = true := decide_eq_true positive
    have denied : asked xb s view a = some (.judged a false) := by
      rw [asked,if_pos ok,decide_eq_false no,valid]
      rfl
    simp only [show b.kind = .none from rfl,if_true,Option.map_some,Turn.store,Turn.storeAt,
      if_neg (show WholeClick.plannedLength ≠ 0 by decide)]
    unfold a s at denied
    rw [denied]
    rfl
  · unfold savedB judged act
    rw [if_pos positive]
    rfl

def namedB : Row String :=
  {b with kind := .single answer.benefit, mission := {b.mission with link := some answer.benefit}}
def field : Raw := {after with roster := [e,finishedA,namedB]}
def account : Account :=
  [⟨finishedA,.old (.old .delivered),["x"]⟩,⟨namedB,.old (.old .candidate),[answer.benefit]⟩,
    ⟨e,.old (.old .delivered),[]⟩]

def withB (s : LifecycleClick.Saved) : ClickInput :=
  {before with saved := Function.update before.saved "b" (some s)}

theorem fieldAfter (savedB : LifecycleClick.Saved) (row : readRow b (some savedB) = namedB)
    (quiet : WholeClickDelivered.pending savedB = false ∧
      SelectionFeasibility.fromSave (some savedB) = SelectionFeasibility.fromSave (V := Unit) none ∧
      LifecycleClick.delivered savedB = false) :
    (WholeClickDelivered.ready (ready (withB savedB))).raw = field := by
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

theorem secondField : (WholeClickDelivered.ready (ready next)).raw = field := by
  apply fieldAfter
  ·
    have read := readAccepted b xb.text (by decide) view (LifecycleClick.resume xb none) answer positive rfl rfl
    change (readRow b (some savedB)).kind = .single answer.benefit ∧ _ at read
    have link : savedB.mission.entry.link = some (.inl answer.benefit) := namedClick.2.2.2
    have id : savedB.mission.entry.id = b.id := (accepted _ _ _ _ positive).2.1
    simp only [readRow,if_pos (And.intro (show b.kind = .none from rfl) id),link]
    split
    · rfl
    · rename_i h
      simp only [readRow,if_pos (And.intro (show b.kind = .none from rfl) id),link,if_neg h] at read
      contradiction
  ·
    unfold savedB judged
    rw [act,if_pos positive]
    exact ⟨rfl,rfl,LifecycleClick.freshOpen xb ()⟩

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
      (WholeClick.plan s view (next.patterns "b") next.fuel) (next.patterns "b") := by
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
    (by decide) rfl rfl rfl (by
      rw [show (ready next).saved namedB.id = some savedB from namedClick.2.2.1]
      change WholeClick.clearChances (LifecycleClick.resume start (some savedB)) = _
      exact WholeClick.clearChancesClean _ (by change savedB.current.bind (·.chances) = none; rw [savedBClean]; rfl))
    id]
  simp [show namedB.id = "b" from rfl,ready,next,before,start]


def otherText : Row String := {b with pin := some {SelectionMissionField.Example.pin with sha256 := "changed"}}
def startB := fromRow namedB (next.text "b") (by decide)
def typedB := { LifecycleClick.first startB "Check" with
  trail := savedB.trail ++ (LifecycleClick.first startB "Check").trail }

theorem savedTrail : savedB.trail = [.naming (.judged answer true)] := by
  unfold savedB
  rw [judged,oneEntry,decide_eq_true positive,acceptedReview _ _ _ _ positive]
  rfl

theorem changed :
    (readRow otherText (next.saved "b")).kind = .none ∧
    (readRow otherText (some typedB)).kind = .single answer.benefit ∧
    EntryOn.naming (.judged answer true) ∈ typedB.trail := by
  rw [namedClick.2.2.1]
  have first := (LifecycleClick.run_two startB "Check").2.1
  unfold typedB
  rw [first]
  have entry := savedTrail
  refine ⟨?_,?_,List.mem_append_left _ (entry.symm ▸ List.mem_singleton_self _)⟩
  · have link : savedB.mission.entry.link = some (.inl answer.benefit) := namedClick.2.2.2
    have id : savedB.mission.entry.id = otherText.id := (accepted _ _ _ _ positive).2.1
    have no : retained savedB xb.text.contentHash = false := by
      unfold savedB judged
      rw [act,if_pos positive]
      simp [retained,record,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,
        LifecycleClick.freshFor,LifecycleStart.start,LifecycleStart.row]
    simp only [readRow,if_pos (And.intro (show otherText.kind = .none from rfl) id),link,entry]
    simp [backs,holdsFor,otherText,show answer.passage.reading = xb.text from rfl,
      show xb.text.contentHash = SelectionMissionField.Example.pin.sha256 from rfl,
      show retained savedB "hash" = false from no,SelectionMissionField.Example.pin]
    rfl
  · simp [readRow,otherText,entry,backs,holdsFor,retained,LifecycleClick.state,
      LifecycleStart.start,LifecycleStart.row,startB,namedB,next,before,xb,fromRow,answer,
      SelectionMissionReading.key,SelectionMissionField.Example.b,SelectionMissionField.Example.row,
      SelectionMissionField.Row.id,WholeClickUnnamed.Example.i3]

def conditions : LifecycleClick.JudgedList Unit :=
  ⟨startB.text.contentHash, "lister", "reviewer", "list receipt",
    [⟨view.text,⟨0,view.text.utf8ByteSize⟩,false,()⟩]⟩

theorem afterName :
    let t := LifecycleClick.resumeOn startB () (next.saved "b") (some conditions)
    LifecycleClick.begun (next.saved "b") = false ∧
    t.trail = [.naming (.judged answer true),.conditions conditions] ∧
    LifecycleSplit.parentStatement t (LifecycleStart.row startB) = some conditions := by
  rw [namedClick.2.2.1]
  have h := started startB () savedB conditions (by simp [LifecycleClick.skimOnly,savedTrail]) (by decide +kernel)
  exact ⟨h.1,by rw [h.2.1,savedTrail];rfl,h.2.2.2⟩

end Example
end
end DarkTower.WarMachine.WholeClickNaming
