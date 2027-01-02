import DarkTower.WarMachine.SituatedPlanFuel
import DarkTower.WarMachine.LifecycleRetype
import DarkTower.WarMachine.SituatedReachableOutcomes

/-! The three trials of SituatedPlanFuel are unchanged on an ordinary
menu. A fault can add a fit request or a named typing, and remove an
old statement from the catalogue. The combined menu uses the same
split trial; only eligibility and the set of old attempts it displaces
need to know about a replacement. A choice, never the fit reply, is the
authority to withdraw. Items 72(e), 89 and 90. -/
namespace DarkTower.WarMachine.SituatedRetyping
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open LifecycleClick (Action ViewOn SavedOn EntryOn VerdictOn key finish delivered)
open LifecycleFirstFit (Catalogue)
open LifecyclePatternInput (FittedPattern)
open LifecycleHoleRows (Row)
open LifecycleRetype (Withdrawal)
open SituatedNextMove (ordered first holeTies extra typing translate extendedAction)
open SituatedPlanFuel (Decision)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {T : ℕ}
  (ht : 2 ≤ T) (c : ViewOn V) (s : SavedOn V) (ps : List (FittedPattern V))

def fault (id hash q : String) : EntryOn V → Prop
  | .fill old o _ _ _ (some a) =>
      o.holeId = id ∧ a.textHash = hash ∧ old = q ∧ o.value = .recordedMismatch ∧
      ∃ d, a.review.diagnosis = some d ∧ d.fault = .statement
  | _ => False

/-- The finite path filters both new and ordinary typings. The unbounded
  WholeClick.plan and a direct LifecycleClick.apply can still use the old key. -/
def barred (id q : String) := ∃ e ∈ s.trail, fault id c.textHash q e

def openFault (r : Row) := ∃ old i, LifecycleRetype.openFor c s r old i

def usable (r : Row) (p : FittedPattern V) (q : String) :=
  LifecycleRetype.candidate c s r p q ∧ ¬barred c s r.hole.id q

def replacement (r : Row) (p : FittedPattern V) (q : String) : Option Withdrawal :=
  if h : usable c s r p q then
    let x := h.1.1.1
    some (LifecycleRetype.record r x.choose x.choose_spec.choose p q)
  else none

def withdrawals := s.mission.rows.flatMap fun r =>
  (LifecycleRetype.candidates c s r ps).filterMap fun (p,q) => replacement c s r p q

def withdrawal (a : Action) :=
  (withdrawals c s ps).find? fun w => a == .typeHole w.row w.fit

theorem excluded (r : Row) (p : FittedPattern V) (q : String)
    (h : barred c s r.hole.id q) : replacement c s r p q = none :=
  dif_neg (fun ok => ok.2 h)

theorem present (r : Row) (p : FittedPattern V) (q : String)
    (h : usable c s r p q) (mem : p ∈ ps) :
    ∃ w ∈ withdrawals c s ps, w.row = r.hole.id ∧ w.fit = key p ∧ w.statement = q := by
  apply Exists.intro (LifecycleRetype.record r h.1.1.1.choose h.1.1.1.choose_spec.choose p q)
  refine ⟨List.mem_flatMap.mpr ⟨r,h.1.1.1.choose_spec.choose_spec.1.1.1,
    List.mem_filterMap.mpr ⟨(p,q),(LifecycleRetype.listed _ _ _ _ _ _).mpr ⟨mem,h.1⟩,?_⟩⟩,rfl,rfl,rfl⟩
  exact dif_pos h

/-- A note with a barred statement cannot authorize a typing, even if a
different pattern now cites it. An alternative note must pass all the
ordinary tests, including coverage, on the withdrawn row. -/
def ordinaryName (k : SituatedMove.Name) :=
  ∃ f comp, EntryOn.fitted f .fits comp ∈ s.trail ∧
    f.cited.row = k.1 ∧ f.cited.textHash = c.textHash ∧
    (f.cited.name,f.cited.hash) = k.2 ∧ f.positive ∧ ¬barred c s k.1 f.statement

/-- The fault applies to the statement, not just the key that
presented it. A new pattern for that same statement does not help. -/
theorem barredName (k : SituatedMove.Name) (q : String) (bad : barred c s k.1 q)
    (same : ∀ f comp, EntryOn.fitted f .fits comp ∈ s.trail →
      f.cited.row = k.1 → f.cited.textHash = c.textHash →
      (f.cited.name,f.cited.hash) = k.2 → f.statement = q) :
    ¬ ordinaryName c s k := by
  rintro ⟨f,comp,mem,id,pin,key,_,ok⟩
  exact ok (by rw [same f comp mem id pin key]; exact bad)

theorem newBytes (id q : String)
    (fresh : ∀ e ∈ s.trail, ¬ fault id c.textHash q e) :
    ¬ barred c s id q := by
  rintro ⟨e,he,bad⟩
  exact fresh e he bad

def qualifies (k : SituatedMove.Name) (p : FittedPattern V) :=
  SituatedMove.name p = k ∧
    ((SituatedMove.matchesFit c s k p ∧
      ∃ q, LifecycleClick.heldFit c s k.1 p q ∧ ¬barred c s k.1 q) ∨
    ∃ r ∈ s.mission.rows, ∃ q, usable c s r p q)

/-- The caller must bring back a full pattern. A missing replacement
must be detected by name even when the caller supplied no patterns. -/
def alternatives (r : Row) :=
  if openFault c s r then
    (LifecycleClick.typingKeys c (LifecycleRetype.withdraw s r.hole.id)
      (LifecycleRetype.clear r.hole.id r)).filter fun k =>
        decide (ordinaryName c s (r.hole.id,k))
  else []

def names :=
  ((SituatedMove.names c s).filter fun k => decide (ordinaryName c s k)) ++
    (s.mission.rows.flatMap fun r => (alternatives c s r).map fun k => (r.hole.id,k)).reverse.dedup.reverse

def catalogue :=
  SituatedMove.scan (fun k p => decide (qualifies c s k p)) ps (names c s)

theorem missingName (k : SituatedMove.Name) (ks : List SituatedMove.Name)
    (no : ∀ p ∈ ps, ¬qualifies c s k p) :
    SituatedMove.scan (fun a p => decide (qualifies c s a p)) ps (k::ks) = .inl k := by
  have none : ps.find? (fun p => decide (qualifies c s k p)) = none :=
    List.find?_eq_none.mpr (fun p hp => by simp [no p hp])
  rw [SituatedMove.scan,none]

def question (id : String) :=
  c.library.toFinset.filter fun k => k.2 ∉ LifecycleClick.answered id c.textHash s

def currentFault (id : String) :=
  s.mission.rows.any fun r => decide (r.hole.id = id ∧ openFault c s r)

/-- A closed question is compared with the current unjudged keys, not
the entire library or the last fit in the trail. -/
def faultEpoch (id : String) : Option ℕ :=
  (s.trail.zipIdx.reverse.find? fun e => decide (∃ q, fault id c.textHash q e.1)).map Prod.snd

def asked (id : String) : LifecycleClick.FitQuestion :=
  (question c s id,faultEpoch c s id)

def sameQuestion (id hash : String) (q : LifecycleClick.FitQuestion) : EntryOn V → Prop
  | .noneFits i h _ _ mark => i = id ∧ h = hash ∧ mark = some q
  | .rejected (.fitRow i) .refusedBefore (.unjudged cited _ mark) =>
      i = id ∧ cited.textHash = hash ∧ mark = some q
  | _ => False

def exhausted (id : String) :=
  question c s id = ∅ ∧ LifecycleClick.answered id c.textHash s ≠ [] ∧ currentFault c s id = false

def closedQuestion (id : String) :=
  exhausted c s id ∨ ∃ e ∈ s.trail, sameQuestion id c.textHash (asked c s id) e

def stamp (q : LifecycleClick.FitQuestion) : EntryOn V → EntryOn V
  | .fitted f .doesNot matchInfo => .fitted {f with asked := some q} .doesNot matchInfo
  | .noneFits i h f t _ => .noneFits i h f t (some q)
  | .rejected (.fitRow i) .refusedBefore (.unjudged cited who _) =>
      .rejected (.fitRow i) .refusedBefore (.unjudged cited who (some q))
  | e => e

def mechanical (id : String) (p : FittedPattern V) :=
  LifecycleClick.listedPattern c id p ∧ LifecycleClick.independentSeats p.fitter p.judge = true ∧
    LifecycleClick.mayJudge c s p.patternHash p.judge = true

/-- Only finite fit moves stamp the unjudged keys and latest fault position.
  A mechanical refusal or a batch with a positive fit leaves the suffix
  unstamped. A negative judgment consumes its hash, leaving other keys
  open. Its stamp alone does not close the question. A stamped repeat or
  noneFits closes the identical question, even with other keys left.
  Changes to answered keys alone need not change it. An absent stamp
  supplies no evidence. On a typed fault row noneFits can block a split
  through needsWrite while CanWork still disallows writing. -/
def remember (a : Action) (v : VerdictOn V) (after : SavedOn V) :=
  match a with
  | .fitRow id =>
    let added := after.trail.drop s.trail.length
    if (match v with
        | .fit xs => ∃ x ∈ xs, ¬ mechanical c s id x.1
        | _ => False) ∨ added.any (fun e => match e with | .fitted _ .fits _ => true | _ => false)
    then after
    else {after with trail := s.trail ++ added.map (stamp (asked c s id))}
  | _ => after

theorem repeated (id : String) (p : LifecycleClick.Citation) (who : String)
    (hash : p.textHash = c.textHash) :
    sameQuestion id c.textHash (asked c s id)
      (stamp (asked c s id) (.rejected (.fitRow id) .refusedBefore (.unjudged p who) : EntryOn V)) :=
  ⟨rfl,hash,rfl⟩

theorem noGuess (id who words : String) :
    ¬sameQuestion id c.textHash (asked c s id)
      (.noneFits id c.textHash who words : EntryOn V) := by simp [sameQuestion]

theorem onNoneFits (id who words : String) :
    sameQuestion id c.textHash (asked c s id)
      (stamp (asked c s id) (.noneFits id c.textHash who words : EntryOn V)) :=
  ⟨rfl,rfl,rfl⟩

theorem onMechanical (id : String) (xs : List (FittedPattern V × String × LifecycleClick.FitReply))
    (after : SavedOn V) (wrong : ∃ x ∈ xs, ¬mechanical c s id x.1) :
    remember c s (.fitRow id) (.fit xs) after = after := by
  rw [remember,if_pos (Or.inl wrong)]

theorem unjudgedKeys (id : String) (key : String × String) :
    key ∈ question c s id ↔ key ∈ c.library ∧ key.2 ∉ LifecycleClick.answered id c.textHash s := by
  simp [question]

theorem notFinished (id : String) (h : (question c s id).Nonempty)
    (none : ∀ e ∈ s.trail, ¬sameQuestion id c.textHash (asked c s id) e) :
    ¬closedQuestion c s id := by
  rintro (done|⟨e,he,hq⟩)
  · exact h.ne_empty done.1
  · exact none e he hq

theorem changedQuestion (id : String) (q : LifecycleClick.FitQuestion) (e : EntryOn V)
    (different : q ≠ asked c s id) (h : sameQuestion id c.textHash q e) :
    ¬sameQuestion id c.textHash (asked c s id) e := by
  cases e <;> try contradiction
  · intro same
    exact different (Option.some.inj (h.2.2.symm.trans same.2.2))
  · rename_i a reason answer
    cases a <;> try contradiction
    cases reason <;> try contradiction
    cases answer <;> try contradiction
    intro same
    exact different (Option.some.inj (h.2.2.symm.trans same.2.2))

/-- Use the ordinary priority of a complete fit over asking again.
The faulted statement itself cannot satisfy that test. -/
def canRequest (r : Row) :=
  openFault c s r ∧ ¬∃ k ∈ LifecycleClick.typingKeys c (LifecycleRetype.withdraw s r.hole.id)
    (LifecycleRetype.clear r.hole.id r), ordinaryName c s (r.hole.id,k)

def requests :=
  ((SituatedFitRow.requests c s ∪ (s.mission.rows.filter fun r => decide (canRequest c s r)).toFinset.image
    (fun r => r.hole.id)).filter fun i => ¬closedQuestion c s i)

theorem exhaustedOnly (id : String) (h : exhausted c s id) :
    id ∉ requests c s := by
  exact fun hit => (Finset.mem_filter.mp hit).2 (.inl h)

def order :=
  let keys := names c s
  let old := (ordered c s).filter fun a => match a with
    | .typeHole id k => decide ((id,k) ∈ keys)
    | .fitRow id => decide (id ∈ requests c s)
    | _ => true
  let fresh := withdrawals c s ps
  let row := fun a => match a with
    | Action.askSplit id | .attemptFill id | .fitRow id | .splitBy id _ | .writePattern id | .typeHole id _ => some id
    | _ => none
  let replacements := fun id => (fresh.filter (fun w => w.row == id)).map fun w => Action.typeHole w.row w.fit
  let prefixed := old.flatMap fun a => match row a with
    | none => [a]
    | some id => replacements id ++ [a]
  let waiting : List Action := fresh.filterMap fun w =>
    if some w.row ∈ old.map row then none else some (.typeHole w.row w.fit)
  (prefixed ++ waiting ++ (s.mission.rows.filterMap fun r =>
    if canRequest c s r ∧ r.hole.id ∈ requests c s then some (Action.fitRow r.hole.id) else none)).reverse.dedup.reverse

def menu := (order c s ps).toFinset

def special :=
  (∃ r ∈ s.mission.rows, openFault c s r) ∨
  (∃ k ∈ SituatedMove.names c s, ¬ordinaryName c s k) ∨
  ∃ id ∈ SituatedFitRow.requests c s, closedQuestion c s id

variable (l : Catalogue V)
abbrev Entries := SituatedSplitRow.Entry l (requests c s) (extra c s).toFinset

def entries : List (Entries c s l) :=
  let rs := requests c s
  let fits : List (Entries c s l) := (List.finRange l.length).map fun i => .inl (.inl i)
  let ask := (order c s ps).filterMap fun a => match a with
    | .fitRow id => if h : id ∈ rs then some (Sum.inl (Sum.inr ⟨id,h⟩)) else none
    | _ => none
  let splits := (extra c s).attach.map fun x => Sum.inr ⟨x.val,List.mem_toFinset.mpr x.property⟩
  (fits ++ ask ++ splits).reverse.dedup.reverse

def action : Entries c s l → Action := extendedAction l (requests c s) (extra c s).toFinset

def admissible (i : SituatedMissionTrial.I l) :=
  (∃ r, SituatedMissionTrial.eligible c l s i r) ∨
    ∃ r ∈ s.mission.rows, ∃ q, usable c s r (l.get i).1 q

def allowed (sq : Finset (Entries c s l)) (_ : Finset Empty) :=
  (∀ i, Sum.inl (Sum.inl i) ∈ sq → admissible c s l i) ∧
  (∀ i : ↥(extra c s).toFinset, Sum.inr i ∈ sq → SituatedSplitRow.readyEntry s i.val) ∧
  ∀ i ∈ sq, ∀ j ∈ sq, SituatedSplitRow.owner l (requests c s) (extra c s).toFinset i =
      SituatedSplitRow.owner l (requests c s) (extra c s).toFinset j ∨
    SituatedSplitRow.yields s l (requests c s) (extra c s).toFinset i =
      SituatedSplitRow.yields s l (requests c s) (extra c s).toFinset j ∨
    (¬ Disjoint (SituatedSplitRow.namedIds l (requests c s) (extra c s).toFinset i)
      (SituatedSplitRow.namedIds l (requests c s) (extra c s).toFinset j) ∨ SituatedSplitRow.related l (requests c s) (extra c s).toFinset i j) → i = j

def displaced (sq : Finset (SituatedFitRow.Entry l (requests c s))) :=
  sq.image (SituatedFitRow.owner l (requests c s))

def prediction (chances : Option (SituatedChancesChoice.Chances l) := none) :=
  match chances with
  | none => SituatedSplitRow.prediction c s l (requests c s) (extra c s).toFinset
      (some (displaced c s l))
  | some ch => SituatedChancesChoice.splitPrediction c l s
      (SituatedChancesChoice.onSave l s ch) (requests c s) (extra c s).toFinset
      (some (displaced c s l))

def trial (chances : Option (SituatedChancesChoice.Chances l) := none) :=
  SituatedChancesChoice.readTrial (chances.bind SituatedChancesChoice.Chances.review)
    (SituatedFitRow.buildTrial s (prediction c s l chances) (allowed c s l) ht)

def scan (fuel : ℕ) (chances : Option (SituatedChancesChoice.Chances l) := none) :=
  SituatedPlanFuel.compare ht s (trial ht c s l chances) (action c s l)
    (entries c s ps l) (allowed c s l) fuel

/-- The fault route keeps the old displacement and the entire comparison
record at the ruled readings, with any allowance. -/
theorem scanAtToday (fuel : ℕ) :
    scan ht c s ps l fuel (some (SituatedChancesChoice.today l s)) =
      scan ht c s ps l fuel := by
  simp only [scan, trial, prediction, SituatedChancesChoice.onSave_today,
    SituatedChancesChoice.splitPredictionTodayWith]
  rfl

def count (T : ℕ) := (SituatedPlanFuel.plans (allowed c s l) T (entries c s ps l)).length

theorem noDouble (sq : Finset (SituatedFitRow.Entry l (requests c s))) (i) (h : i ∈ sq) :
    SituatedFitRow.owner l (requests c s) i ∉ SituatedHandOver.attempts c s \ displaced c s l sq :=
  fun bad => (Finset.mem_sdiff.mp bad).2 (Finset.mem_image_of_mem _ h)

theorem freshRequest (r : Row) (hr : r ∈ s.mission.rows) (h : canRequest c s r)
    (openQ : ¬closedQuestion c s r.hole.id) : r.hole.id ∈ requests c s :=
  Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hr,decide_eq_true h⟩))),openQ⟩

theorem entriesOnce : (entries c s ps l).Nodup :=
  List.nodup_reverse.mpr (List.nodup_dedup _)

theorem covers (i : Entries c s l) : i ∈ entries c s ps l := by
  simp only [entries,List.mem_reverse,List.mem_dedup,List.mem_append]
  rcases i with (i|i)|i
  · exact .inl (.inl (List.mem_map.mpr ⟨_,List.mem_finRange i,rfl⟩))
  · apply Or.inl
    apply Or.inr
    apply List.mem_filterMap.mpr
    refine ⟨.fitRow i.val,?_,by simp [i.property]⟩
    rw [order,List.mem_reverse,List.mem_dedup,List.mem_reverse]
    rcases Finset.mem_union.mp (Finset.mem_filter.mp i.property).1 with old|new
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨.fitRow i.val,?_,?_⟩))
      · exact List.mem_filter.mpr
          ⟨SituatedNextMove.covers c s ((SituatedFitRow.offered c s _).mp old) (by simp),decide_eq_true i.property⟩
      · exact List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp new
      obtain ⟨hr,ok⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨r,hr,by
        simp [eq,i.property,of_decide_eq_true ok]⟩)
  · exact .inr (List.mem_map.mpr ⟨⟨i.val,List.mem_toFinset.mp i.property⟩,List.mem_attach _ _,rfl⟩)

theorem supported (p : Policy (Move (Entries c s l) Empty) T) :
    0 < SituatedFitRow.weights (trial ht c s l) p ↔ Allowable (allowed c s l) p := by
  unfold SituatedFitRow.weights trial SituatedFitRow.buildTrial
  simp only [Option.bind_none, SituatedChancesChoice.readTrial]
  by_cases ok : Allowable (allowed c s l) p <;> simp [buildHabit,Habit.uniform,ok]

theorem hand : allowed c s l ∅ ∅ := by simp [allowed]

theorem full (fuel : ℕ) (done : (scan ht c s ps l fuel).result.scan.left = []) :
    (scan ht c s ps l fuel).winners =
      (SituatedNextMove.tied s ht (trial ht c s l)).image (translate (action c s l)) := by
  have live := SituatedReachableStates.handLive _ (hand c s l) ht
  exact SituatedPlanFuel.full ht s _ _ _ _ (entriesOnce c s ps l) (covers c s ps l)
    (supported ht c s l) (SituatedPlanFuel.total s _ (prediction c s l) rfl rfl rfl live) fuel done

theorem learnedFull (ch : SituatedChancesChoice.Chances l) (fuel : ℕ)
    (done : (scan ht c s ps l fuel (some ch)).result.scan.left = []) :
    (scan ht c s ps l fuel (some ch)).winners =
      (SituatedNextMove.tied s ht (trial ht c s l (some ch))).image (translate (action c s l)) := by
  let q := prediction c s l (some ch)
  let x := SituatedFitRow.buildTrial s q (allowed c s l) ht
  obtain ⟨p,h⟩ := SituatedReachableStates.handLive _ (hand c s l) ht
  exact SituatedPlanFuel.fullWithReview ht s x (action c s l) (entries c s ps l)
    (allowed c s l) ch.review q rfl rfl rfl (entriesOnce c s ps l) (covers c s ps l)
    (supported ht c s l) ⟨p,(supported ht c s l p).mp h⟩ fuel done

theorem once (fuel : ℕ) :
    let r := scan ht c s ps l fuel
    let list := r.result.scan.looked ++ r.result.scan.left
    list.Nodup ∧ ∀ p, p ∈ list ↔ 0 < SituatedFitRow.weights (trial ht c s l) p :=
  SituatedPlanFuel.listedOnce ht s _ _ _ _ (entriesOnce c s ps l) (covers c s ps l)
    (supported ht c s l) fuel

theorem enough (fuel : ℕ) :
    (scan ht c s ps l fuel).result.scan.left = [] ↔ count c s ps l T ≤ fuel := by
  unfold scan count
  have cmp := (SituatedPlanFuel.compared ht s (trial ht c s l) (action c s l)
    (entries c s ps l) (allowed c s l) fuel).2.1
  exact (iff_of_eq (congrArg (· = []) cmp)).trans List.drop_eq_nil_iff

theorem reduced (fuel : ℕ) (done : (scan ht c s ps l fuel).result.scan.left = []) :
    (scan ht c s ps l fuel).winners =
      (SituatedReachableOutcomes.ties s (prediction c s l) (trial ht c s l)
        (SituatedReachableStates.handLive _ (hand c s l) ht)).image (translate (action c s l)) := by
  rw [full ht c s ps l fuel done,SituatedReachableOutcomes.tiedEq _ _ _ _ rfl,
    SituatedReachableStates.tiedEq,SituatedAllowedRecord.bothTiesEq]
  exact congrArg (Finset.image (translate (action c s l)))
    (SituatedSmallState.sameTies (prediction c s l) (trial ht c s l) s ht
      (SituatedSmallState.build (prediction c s l) s ht (allowed c s l))).symm

/-- Item 90(c) identifies a tie, not a new order of preference.
Record the convention only when the replacement actually won it. -/
def byConvention (w : Option Withdrawal) (ties : List (Option Action)) : Option String :=
  w.bind fun r => if some (.askSplit r.row) ∈ ties then some "by convention" else none

def pick (best : Finset (Option Action))
    (fallback : Action := SituatedNextMove.handOver c s)
    (bestHoles : Finset Action := holeTies c s)
    (openRows : LifecycleClick.ReturnReasons := SituatedMove.reasons s) : SituatedMove.Result :=
  let add := best.biUnion fun u => match u with | none => ∅ | some a => {a}
  let onOffer := order c s ps
  let a := (first onOffer add).getD fallback
  if a = .stop then .returned openRows else
  .act a (SituatedMove.ties (onOffer.map some ++ [none]) best)
    (if first onOffer add = none then SituatedMove.ties (ordered c s ++ [.stop]) bestHoles else [])

def decide (fuel : ℕ) (chances : Option (SituatedChancesChoice.Chances l) := none) : Decision T :=
  let r := scan ht c s ps l fuel chances
  let holes := SituatedPlanFuel.holesFor c l s chances
  let openRows := SituatedMove.reasonsFor s chances
  if done : r.result.scan.left = [] then
    .complete r done (pick c s ps r.winners (SituatedPlanFuel.handOverFor c l s chances) holes openRows)
  else .exhausted r done (SituatedPlanFuel.exit c s (SituatedPlanFuel.attemptsFor c l s chances) holes openRows)

theorem decideAtToday (fuel : ℕ) :
    decide ht c s ps l fuel (some (SituatedChancesChoice.today l s)) =
      decide ht c s ps l fuel := by
  unfold decide
  generalize e : scan ht c s ps l fuel (some (SituatedChancesChoice.today l s)) = r
  rw [scanAtToday] at e
  subst r
  simp only [SituatedPlanFuel.attemptsForToday, SituatedPlanFuel.holesForToday,
    SituatedPlanFuel.handOverForToday, SituatedMove.reasonsForToday]
  rfl

def write (w : Option Withdrawal) (a : Action) (v : VerdictOn V)
    (attempt : Option (String → ℚ) := none) :=
  match w with
  | none => (SituatedMove.step c s a v attempt).1
  | some d =>
    match v with
    | .typing _ q .. =>
        if q = d.statement then LifecycleRetype.retype c s d v
        else {(LifecycleRetype.withdraw s d.row) with
          trail := s.trail ++ [EntryOn.rejected a .noFitInHand (LifecycleClick.describe v)]}
    | _ => LifecycleRetype.retype c s d v

theorem onChoice (w : Withdrawal) (p : FittedPattern V) (receipt : String)
    (d : LifecycleHole.TypingVerdict) (omitted : Finset V) (words : String) :
    write c s (some w) (.typeHole w.row w.fit) (.typing p w.statement receipt d omitted words) =
      LifecycleRetype.retype c s w (.typing p w.statement receipt d omitted words) := by
  simp [write]

def resolve (fuel : ℕ) (chances : Option (SituatedChancesChoice.Source V) := none) : Decision T :=
  if delivered s then .heldAlready else
  match catalogue c s ps with
  | .inl k => .missingPattern k.1 k.2
  | .inr l => decide ht c s ps l fuel (chances.map fun read => read l)

theorem resolveAtToday (fuel : ℕ) :
    resolve ht c s ps fuel (some (fun l => SituatedChancesChoice.today l s)) =
      resolve ht c s ps fuel := by
  unfold resolve
  split
  · rfl
  split
  · rfl
  exact decideAtToday ht c s ps _ fuel

theorem freshWhenNeeded (r : Row) (hr : r ∈ s.mission.rows)
    (openR : openFault c s r)
    (noFit : ∀ k ∈ LifecycleClick.typingKeys c (LifecycleRetype.withdraw s r.hole.id)
        (LifecycleRetype.clear r.hole.id r), ¬ordinaryName c s (r.hole.id,k))
    (openQ : ¬closedQuestion c s r.hole.id) :
    r.hole.id ∈ requests c s ∧ Action.fitRow r.hole.id ∈ menu c s ps := by
  have work : canRequest c s r := ⟨openR,fun ⟨k,h,a⟩ => noFit k h a⟩
  have mem := freshRequest c s r hr work openQ
  refine ⟨mem,List.mem_toFinset.mpr ?_⟩
  rw [order,List.mem_reverse,List.mem_dedup,List.mem_reverse]
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨r,hr,?_⟩)
  simp [work,mem]

theorem sameChoice (fuel : ℕ) (done : count c s ps l T ≤ fuel) :
    let best := (SituatedReachableOutcomes.ties s (prediction c s l) (trial ht c s l)
      (SituatedReachableStates.handLive _ (hand c s l) ht)).image (translate (action c s l))
    (decide ht c s ps l fuel).move = pick c s ps best := by
  dsimp only
  have ok := (enough ht c s ps l fuel).mpr done
  simp only [decide,dif_pos ok,Decision.move,reduced ht c s ps l fuel ok]
  rfl

theorem heldOnly (fuel : ℕ) (h : (resolve ht c s ps fuel).move = .heldAlready) :
    delivered s = true := by
  unfold resolve at h
  split at h
  · assumption
  split at h
  · contradiction
  unfold decide at h
  simp only [Option.map_none,SituatedPlanFuel.exitForNone] at h
  split at h
  · simp only [Decision.move,pick] at h
    split_ifs at h
  · cases e : SituatedPlanFuel.exit c s <;> simp [e,Decision.move,SituatedPlanFuel.Exit.move] at h

theorem offered (fuel : ℕ) (a : Action) (p : List (Option Action)) (b : List Action)
    (h : (resolve ht c s ps fuel).move = .act a p b) :
    a ≠ .stop ∧ (a ∈ menu c s ps ∨ a ∈ SituatedNextMove.planMenu c s) := by
  unfold resolve at h
  split at h
  · contradiction
  split at h
  · contradiction
  unfold decide at h
  simp only [Option.map_none,SituatedPlanFuel.exitForNone] at h
  split at h
  · simp only [Decision.move,pick] at h
    split at h
    · contradiction
    · rename_i ne
      cases h
      refine ⟨ne,?_⟩
      generalize e : first (order c s ps) _ = selected at ne ⊢
      cases selected with
      | none =>
        exact .inr (Finset.mem_union_left _ (SituatedNextMove.handOffered c s))
      | some a =>
        exact .inl (List.mem_toFinset.mpr (List.mem_of_find?_eq_some e))
  · cases e : SituatedPlanFuel.exit c s with
    | returned => rw [e] at h; contradiction
    | attempt id ties =>
      rw [e] at h
      cases h
      have work : (SituatedHandOver.attempts c s).Nonempty := by
        by_contra empty
        rw [(SituatedPlanFuel.exitReturn _ _).mpr (Finset.not_nonempty_iff_eq_empty.mp empty)] at e
        contradiction
      obtain ⟨j,eq,_,mem⟩ := SituatedPlanFuel.exitAttempt c s work
      rw [e] at eq
      cases eq
      exact ⟨by simp,.inr (Finset.mem_union_left _ mem)⟩

theorem short (fuel : ℕ) (h : fuel < count c s ps l T) :
    (decide ht c s ps l fuel).move = (SituatedPlanFuel.exit c s).move ∧
    (decide ht c s ps l fuel).record = some (scan ht c s ps l fuel) := by
  have left := mt (enough ht c s ps l fuel).mp h.not_ge
  simp [decide,left,Decision.move,Decision.record]
  rfl

theorem complete (fuel : ℕ) (h : count c s ps l T ≤ fuel) :
    (decide ht c s ps l fuel).move = pick c s ps
      ((SituatedNextMove.tied s ht (trial ht c s l)).image (translate (action c s l))) := by
  have done := (enough ht c s ps l fuel).mpr h
  simp only [decide,dif_pos done,Decision.move,full ht c s ps l fuel done]
  rfl

end
end DarkTower.WarMachine.SituatedRetyping
