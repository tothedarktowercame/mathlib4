import DarkTower.WarMachine.WholeClickExamples

namespace DarkTower.WarMachine.WholeClick
open LifecycleClick (SavedOn EntryOn ViewOn JudgedList SkimNote SkimReply SkimRefusal independentSeats appendPassive Passive fresh freshFor begun skimOnly resumeOn beforeFailures closesFailures failurePrior actions passiveActions refresh reanchor)
open SelectionRunRecord
open SelectionFeasibility (observation readings)
open SelectionMissionField (atTarget rankKey)
open SelectionBenefitUnrealised (intake)
open R20Step (Target)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A skim records the actual entry the reader saw, by its place in
the trail. Use work failures, including counted returns and length
endings, even if an operator later offsets their effect on the chance.
A negative skim is not a work failure. -/
def workFailure : EntryOn V → Bool
  | .skim _ | .naming _ => false
  | e => match observation e with
    | some (_, .recordedMismatch) => true
    | _ => false

def lastFailure (s : SavedOn V) :=
  (s.trail.zipIdx.reverse.find? (fun p => workFailure p.1)).map Prod.snd

def consumed (s : SavedOn V) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String)
    (afterFailure : Bool) :=
  ∃ n, EntryOn.skim n ∈ s.trail ∧ n.used k afterFailure

def canRead (s : SavedOn V) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String) :=
  ¬ consumed s k (lastFailure s).isSome

theorem lastFailureSkim (s : SavedOn V) (n : SkimNote) :
    lastFailure (appendPassive s (.skim n)) = lastFailure s := by
  simp [lastFailure,appendPassive,List.zipIdx_append,workFailure]

def skimRefusal (s : SavedOn V) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String)
    (text : String) (a : SkimReply) : Option SkimRefusal :=
  if a.textHash ≠ k.2.2 then some .wrongHash
  else if ¬ (a.passage.startByte < a.passage.endByte ∧ a.passage.endByte ≤ text.utf8ByteSize) then
    some .outsideText
  else if !independentSeats a.reader a.judge then some .notIndependent
  else if a.receipt == "" then some .missingReceipt
  else if canRead s k then none else some .alreadyRead

/-- A row that failed may have a different failure from the mission's
latest work failure. Locate its own latest failure, after its last
pass or restoration. The location is in the original trail. -/
def rowFailure (s : SavedOn V) (id : String) :=
  ((s.trail.zipIdx.reverse.takeWhile fun e => !closesFailures id e.1).find?
    fun e => (failurePrior id e.1).isSome).map Prod.snd

def advanceRow (s : SavedOn V) (a : SkimReply) : Option (ℕ × ℚ × ℚ) := do
  guard (a.answer = .yes)
  let id ← a.row
  let i ← rowFailure s id
  let r ← s.mission.rows.find? (fun r => r.hole.id == id)
  guard (r.scope = .inScope ∧ ¬ LifecycleHoleContext.Filled r ∧ r.hole.resolver ≠ .operator)
  let b := LifecycleClick.storedPrior s id
  return (i,b,LifecycleClick.update b .passingWitness)

/-- A yes naming an active row failure needs an explanation even when
the row cannot be raised. A prior refusal retains its own reason. -/
def skimChecked (s : SavedOn V) (n : SkimNote) :=
  if n.refusal.isSome then {n with raised := none}
  else if n.reply.words.toList.all Char.isWhitespace then
    if n.reply.answer = .yes ∧ ∃ id, n.reply.row = some id ∧ (rowFailure s id).isSome then
      {n with refusal := some .missingExplanation, raised := none}
    else {n with raised := none}
  else {n with raised := advanceRow s n.reply}

def saveReading (s : SavedOn V) (n : SkimNote) : SavedOn V :=
  let t := appendPassive s (.skim n)
  match n.raised with
  | none => t
  | some (_,_,b) =>
    let rows := t.mission.rows.map fun r =>
      if n.reply.row = some r.hole.id then {r with belief := some b} else r
    {t with mission := {t.mission with rows := rows}}


/-- Return to the ordinary instrument, not to the start value. -/
theorem retryBelief :
    LifecycleClick.update (1/10) .passingWitness = 1/2 ∧
    LifecycleClick.update (1/2) .recordedMismatch = 1/10 := by
  norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument,show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]

theorem changedRow (s : SavedOn V) (n : SkimNote) (p : ℕ) (b d : ℚ)
    (yes : n.raised = some (p,b,d)) :
    (saveReading s n).mission.rows = s.mission.rows.map fun r =>
      if n.reply.row = some r.hole.id then {r with belief := some d} else r := by
  simp only [saveReading,yes,appendPassive]

theorem failureExplanation (s : SavedOn V) (n : SkimNote) (id : String)
    (ok : n.refusal = none) (yes : n.reply.answer = .yes) (row : n.reply.row = some id)
    (failed : (rowFailure s id).isSome)
    (empty : n.reply.words.toList.all Char.isWhitespace = true) :
    (skimChecked s n).refusal = some .missingExplanation ∧
    (saveReading s (skimChecked s n)).mission = s.mission ∧ readings (saveReading s (skimChecked s n)) = readings s := by
  simp [saveReading,skimChecked,ok,yes,row,failed,empty,SkimNote.observed,
    appendPassive,readings,SelectionFeasibility.scanSkim]

theorem noExplanation (s : SavedOn V) (n : SkimNote) (p : ℕ) (b d : ℚ)
    (ok : n.refusal = none) (yes : advanceRow s n.reply = some (p,b,d))
    (empty : n.reply.words.toList.all Char.isWhitespace = true) :
    (skimChecked s n).refusal = some .missingExplanation ∧
    (saveReading s (skimChecked s n)).mission = s.mission ∧ readings (saveReading s (skimChecked s n)) = readings s := by
  by_cases a : n.reply.answer = .yes
  · cases row : n.reply.row with
    | none => simp [advanceRow,a,row] at yes
    | some id =>
      apply failureExplanation s n id ok a row _ empty
      cases failed : rowFailure s id with
      | none => simp [advanceRow,a,row,failed] at yes
      | some _ => rfl
  · simp [advanceRow,a] at yes

theorem noRow (s : SavedOn V) (n : SkimNote) (h : advanceRow s n.reply = none) :
    (saveReading s (skimChecked s n)).mission = s.mission := by
  unfold skimChecked
  split_ifs <;> simp [saveReading,h,appendPassive]

theorem oneReading (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none) :
    consumed (saveReading s n) n.key n.failure.isSome :=
  ⟨n,by unfold saveReading; split <;> exact List.mem_append_right _ (List.mem_singleton_self _),by simp [SkimNote.used,ok]⟩

theorem spent (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none)
    (period : n.failure = lastFailure s) :
    ¬ canRead (saveReading s n) n.key := by
  unfold canRead
  have eq : lastFailure (saveReading s n) = lastFailure s := by
    unfold saveReading
    split <;> exact lastFailureSkim s n
  rw [eq,← period]
  exact not_not.mpr (oneReading s n ok)

/-- A row update requires a failure position. It spends the one
post-failure reading of the mission for these bytes, even if a different
row fails later. No later judgement reopens that question on this version. -/
theorem oneRaise (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none)
    (period : n.failure = lastFailure s) (_h : n.raised.isSome) :
    ¬ canRead (saveReading s n) n.key := spent s n ok period

theorem failureOfRow (s : SavedOn V) (id : String) (h : (rowFailure s id).isSome) :
    (lastFailure s).isSome := by
  unfold rowFailure at h
  cases eq : ((s.trail.zipIdx.reverse.takeWhile fun e => !closesFailures id e.1).find?
    fun e => (failurePrior id e.1).isSome) with
  | none => simp [eq] at h
  | some e =>
    have mem := (List.takeWhile_prefix _).subset (List.mem_of_find?_eq_some eq)
    have failed : workFailure e.1 = true := by
      have yes := List.find?_some eq
      cases he : e.1 <;> simp [he,failurePrior] at yes
      · simp [workFailure,observation,yes.2]
      · simp [workFailure,observation]
    unfold lastFailure
    cases last : s.trail.zipIdx.reverse.find? (fun p => workFailure p.1) with
    | none => exact (List.find?_eq_none.mp last e mem failed).elim
    | some _ => rfl

theorem rowReadAfter (s : SavedOn V) (a : SkimReply) (raised : (advanceRow s a).isSome) :
    (lastFailure s).isSome := by
  cases id : a.row with
  | none => simp [advanceRow,id] at raised
  | some i =>
    apply failureOfRow s i
    cases pos : rowFailure s i with
    | none => simp [advanceRow,id,pos] at raised
    | some _ => rfl

/-- An accepted row update spends this version's post-failure question.
A longer trail, even one containing further failures, cannot reopen it. -/
theorem barredAfterFailure (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none)
    (post : n.failure.isSome) (prior : EntryOn.skim n ∈ s.trail) (after : (lastFailure s).isSome) :
    ¬ canRead s n.key := by
  intro allowed
  exact allowed ⟨n,prior,by simp [SkimNote.used,ok,post,after]⟩


theorem noThird (s : SavedOn V) (k) (first : consumed s k false) (second : consumed s k true) :
    ¬ canRead s k := by
  unfold canRead
  cases (lastFailure s).isSome
  · exact not_not.mpr first
  · exact not_not.mpr second

theorem silentRefusal (s : SavedOn V) (n : SkimNote) (bad : n.refusal ≠ none) :
    readings (saveReading s n) = readings s := by
  have tr : (saveReading s n).trail = s.trail ++ [.skim n] := by
    unfold saveReading
    split <;> rfl
  rw [readings,tr,SelectionFeasibility.scanSkim]
  simp [SkimNote.observed,bad,readings]

theorem skimChance (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none) :
    (SelectionFeasibility.fromSave (some (saveReading s n))).val =
      SelectionSkim.after (SelectionFeasibility.fromSave (some s)).val n.reply.answer := by
  have tr : (saveReading s n).trail = s.trail ++ [.skim n] := by
    unfold saveReading
    split <;> rfl
  change SelectionFeasibility.chance (SelectionFeasibility.belief (readings (saveReading s n))) = _
  rw [readings,tr,SelectionFeasibility.scanSkim,SelectionFeasibility.order List.perm_append_comm]
  simpa [SkimNote.observed,ok,SelectionFeasibility.fromSave,readings] using
    SelectionSkim.readChance (readings s) n.reply.answer

/-- A mission yet to start has a place to keep the skim. Its first
judged list is still available. Keep the list at the next trail position. -/
def readBase (i : ClickInputOn V) (row : SelectionMissionField.Row String)
    (h : row.kind ≠ .set []) :=
  (i.saved row.id).getD (fresh (LifecycleStart.fromRow row (i.text row.id) h) (i.fact row.id))

def skimAvailable (i : ClickInputOn V) (a : Account) :=
  let m := menu i.fed a
  (SelectionSkim.available m a ∅).filter fun t =>
    ∃ row pin, ∃ h : row.kind ≠ .set [], atTarget (intake a) t = some row ∧
      row.pin = some pin ∧ canRead (readBase i row h) (SelectionSkim.key row pin)

def skimNote (i : ClickInputOn V) (a : Account) (t : Target)
    (row : SelectionMissionField.Row String) (pin : LiveField.SourcePin)
    (h : row.kind ≠ .set []) (reply : SkimReply) : SkimNote :=
  let m := menu i.fed a
  let p := m.feasible
  let k := SelectionSkim.key row pin
  let s := readBase i row h
  let rank := rankKey (intake a)
  let tied := SelectionSkim.leaders m p (skimAvailable i a)
  skimChecked s ⟨k,lastFailure s,reply,skimRefusal s k (i.view row.id).text reply,(p t).val,
    SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .yes)) (SelectionSkim.stopAt m),
    SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .no)) (SelectionSkim.stopAt m),
    SelectionSkim.price m p t,
    tied.toList.filterMap (fun u => (atTarget (intake a) u).map fun x => (x.id,rank u)),
    rank t,none⟩

/-- The present best is the comparison for asking. The price itself is
the expectation of the two conditional best scores, even on a refused reply. -/
theorem skimNumbers (i : ClickInputOn V) (a : Account) (t : Target)
    (row : SelectionMissionField.Row String) (pin : LiveField.SourcePin)
    (h : row.kind ≠ .set []) (reply : SkimReply) :
    let m := menu i.fed a
    let p := m.feasible
    let n := skimNote i a t row pin h reply
    n.before = (p t).val ∧
    n.ifYes = SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .yes)) (SelectionSkim.stopAt m) ∧
    n.ifNo = SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .no)) (SelectionSkim.stopAt m) ∧
    n.price = SelectionSkim.price m p t ∧
    n.price = SelectionSkim.r n.before * n.ifYes + (1 - SelectionSkim.r n.before) * n.ifNo ∧
    (n.price < SelectionSkim.best (SelectionSkim.cost m p) (SelectionSkim.stopAt m) ↔
      SelectionSkim.price m p t < SelectionSkim.best (SelectionSkim.cost m p) (SelectionSkim.stopAt m)) := by
  dsimp only [skimNote,skimChecked]
  split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩

/-- At the starting preference even the old default gives the same whole note. -/
theorem skimAtStart (i : ClickInputOn V) (a : Account) (t : Target)
    (row : SelectionMissionField.Row String) (pin : LiveField.SourcePin)
    (h : row.kind ≠ .set []) (reply : SkimReply) (start : i.preferences = LifecyclePreferenceTable.initial) :
    let m := menu i.fed a
    let p := m.feasible
    let n := skimNote i a t row pin h reply
    n = { n with
      ifYes := SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .yes))
      ifNo := SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .no)) } := by
  have hc : (menu i.fed a).C = SelectionFeasibility.preference := by
    change LifecyclePreferenceTable.selectionC i.preferences = _
    rw [start,startingPreference]
  dsimp only [skimNote,skimChecked]
  rw [SelectionSkim.stopInitial _ hc]
  split_ifs <;> rfl

/-- Save one supplied answer between clicks. This is the write, not the
decision to ask. The loop must first check admission and strict gain. -/
def skimStore (i : ClickInputOn V) (t : Target) (reply : SkimReply) : StoreOn V :=
  match dispose i.fed with
  | .error _ => i.saved
  | .ok a =>
    match atTarget (intake a) t with
    | none => i.saved
    | some row =>
      if h : row.kind = .set [] then i.saved
      else match row.pin with
      | none => i.saved
      | some pin =>
        if (i.text row.id).source ≠ pin ∨ (i.text row.id).contentHash ≠ pin.sha256 ∨
            (i.view row.id).textHash ≠ pin.sha256 then i.saved
        else Function.update i.saved row.id
          (some (saveReading (readBase i row h) (skimNote i a t row pin h reply)))

theorem otherSkim (i : ClickInputOn V) (t : Target) (r : SkimReply) (id : String)
    (elsewhere : ∀ row, lookup i t = some row → id ≠ row.id) :
    skimStore i t r id = i.saved id := by
  unfold skimStore
  cases h : dispose i.fed with
  | error _ => rfl
  | ok a =>
    dsimp only
    cases j : atTarget (intake a) t with
    | none => rfl
    | some row =>
      have different := elsewhere row (by rw [lookup,h]; exact j)
      dsimp only
      split <;> try rfl
      cases row.pin with
      | none => rfl
      | some pin =>
        dsimp only
        split <;> simp [different]

theorem quietSkim (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (n : SkimNote) (h : n.raised = none) :
    let t := saveReading s n
    t.mission.rows = s.mission.rows ∧ t.mission.wantOf = s.mission.wantOf ∧
    LifecycleClick.delivered t = LifecycleClick.delivered s ∧
    actions c t = actions c s ∧ plan t c ps = plan s c ps ∧
    (∀ id, beforeFailures id t.trail = beforeFailures id s.trail) ∧
    previousBare t.trail.reverse = previousBare s.trail.reverse := by
  dsimp only [saveReading]
  rw [h]
  have quiet : Passive (EntryOn.skim (V := V) n) := .inr (.inr (.inr (.inl ⟨_,rfl⟩)))
  exact ⟨rfl,rfl,rfl,passiveActions c s _ quiet,passivePlan s c _ quiet ps,by
    intro id
    simp [appendPassive,beforeFailures,closesFailures,failurePrior,List.findSome?_append],
    by simp [appendPassive,previousBare]⟩

theorem beforeStart (x : LifecycleStart.StartInput) (v : V) (n : SkimNote) (h : n.raised = none) :
    let s := saveReading (fresh x v) n
    begun (some s) = false ∧
    resumeOn x v (some s) none = saveReading (resumeOn x v none) n ∧
    ∀ l : JudgedList V, l.issue x.text.contentHash = none →
      (resumeOn x v (some s) (some l)).mission = (resumeOn x v none (some l)).mission := by
  dsimp only [saveReading]
  rw [h]
  refine ⟨rfl,?_,?_⟩
  · simp [resumeOn,appendPassive,fresh,freshFor,refresh,
      reanchor,LifecycleStart.start,LifecycleStart.row]
  · intro l ok
    simp [resumeOn,appendPassive,skimOnly,fresh,freshFor,ok]

theorem changedQuestion (s : SavedOn V) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String) (new : ∀ n, EntryOn.skim n ∈ s.trail →
    n.key.2.2 ≠ k.2.2) : canRead s k := by
  rintro ⟨n,h,_,eq,_⟩
  exact new n h (congrArg (fun x => x.2.2) eq)

theorem likelihoods :
    SelectionSkim.r (2/3) = 19/30 ∧ SelectionSkim.after (2/3) .yes = 18/19 ∧
    SelectionSkim.r (18/19) = 163/190 ∧ SelectionSkim.after (18/19) .no = 2/3 ∧
    SelectionSkim.after (2/3) .no = 2/11 := by
  norm_num [SelectionSkim.after,SelectionSkim.r]

end
end DarkTower.WarMachine.WholeClick

namespace DarkTower.WarMachine.WholeClick.SkimExample
open WholeClick.Example
open LifecycleClick (SkimReply SkimNote begun appendPassive seen passage fresh freshFor resumeOn)
open SelectionMissionField.Example (a pin)
open SelectionFeasibility (readings)
noncomputable section

def reply : SkimReply := ⟨.yes,pin.sha256,⟨0,4⟩,"reader","judge","receipt",none,""⟩

def freshNote := skimNote i₁ account 1 a pin (by decide) reply
def saved := saveReading (LifecycleClick.resume x none) freshNote

theorem savedFirst :
    skimStore i₁ 1 reply "a" = some saved ∧
    begun (some saved) = false ∧ freshNote.refusal = none ∧
    readings saved = [.passingWitness] ∧
    ((input3 (skimStore i₁ 1 reply)).fed.feasible "a").val = 18/19 := by
  have ok : freshNote.refusal = none := by
    simp [freshNote,skimNote,skimChecked,skimRefusal,reply,SelectionSkim.key,canRead,consumed,readBase,
      i₁,input3,fixtureView,seen,passage,fresh,freshFor]
    decide +kernel
  have same : skimStore i₁ 1 reply "a" = some saved := by
    unfold skimStore
    rw [show i₁.fed = raw from rfl,disposed3]
    change Function.update i₁.saved "a" (some saved) "a" = _
    simp
  have clear : freshNote.raised = none := by
    simp [freshNote,skimNote,skimChecked,reply]
  have answer : freshNote.reply.answer = .yes := by
    simp [freshNote,skimNote,skimChecked,reply]
  have t : saved = appendPassive (LifecycleClick.resume x none) (.skim freshNote) := by
    simp [saved,saveReading,clear]
  refine ⟨same,by rw [t]; rfl,ok,?_,?_⟩
  · rw [t,SelectionFeasibility.skimReadings]
    simp only [SkimNote.observed,ok,Option.isNone_none,if_true,answer,SelectionSkim.observe]
    rfl
  · change (SelectionFeasibility.fromSave (skimStore i₁ 1 reply "a")).val = _
    rw [same,show saved = saveReading (LifecycleClick.resume x none) freshNote from rfl,skimChance _ _ ok]
    rw [show (SelectionFeasibility.fromSave (some (LifecycleClick.resume x none))).val = 2/3 from SelectionFeasibility.initial]
    rw [answer]
    exact SelectionSkim.readings.2.1

end
end DarkTower.WarMachine.WholeClick.SkimExample

namespace DarkTower.WarMachine.SituatedNextMove
open LifecycleClick (Action ViewOn SavedOn actions delivered finish)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry InHand requests)
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V)
variable {T : ℕ} (ht : 2 ≤ T)
theorem startingTies (base : s.current = none) :
    holeTies c s = (Finset.univ.filter fun a : ↥(holeMenu c s) =>
      ∀ b : ↥(holeMenu c s), LifecycleClick.scoreOn s (holeMenu c s) a ≤
        LifecycleClick.scoreOn s (holeMenu c s) b).image Subtype.val := by
  unfold holeTies
  simp only [startingOrder c s _ _ base, fixedScore]

/-- The two comparisons here use the same menu and plan winners. The
only replacement is the cost likelihood in the attempt and stop menu. -/
theorem startingChoice (hand : InHand c fits s) (base : s.current = none) :
    let fixed := (Finset.univ.filter fun a : ↥(holeMenu c s) =>
      ∀ b : ↥(holeMenu c s), LifecycleClick.scoreOn s (holeMenu c s) a ≤
        LifecycleClick.scoreOn s (holeMenu c s) b).image Subtype.val
    let a := (first (ordered c s) fixed).getD .stop
    choose c fits s ht hand = if delivered s then .done else
      (first (ordered c s) (additions c fits s ht hand)).getD
        (if a = .stop then (first (ordered c s) (writes c s)).getD .stop else a) := by
  dsimp only [choose,handOver]
  rw [startingTies c s base]

end DarkTower.WarMachine.SituatedNextMove
