import DarkTower.WarMachine.LifecycleClick

/-! Before selection, the learned click checks beliefs read by a choice,
score, lesson or restored row. A refused reply's payload is evidence,
even when it contains a number outside the unit interval. -/
namespace DarkTower.WarMachine.WholeClickBeliefCheck
open LifecycleClick (SavedOn EntryOn SplitEntry)
open LifecycleHoleRows (Row)
open scoped Classical
noncomputable section

def probability (p : ℚ) : Bool := decide (0 ≤ p ∧ p ≤ 1)

def row (r : Row) : Bool := r.belief.all probability

variable {V : Type} [Fintype V] [DecidableEq V]

def splitProposal (p : LifecycleSplit.Proposal V) : Bool :=
  row p.parent && p.parts.all (fun a => probability a.share)

/-- Check the beliefs that readers can use. Rejected answer payloads are
retained as evidence and do not supply beliefs to these readers. -/
def entry : EntryOn V → Bool
  | .typing b .. => probability b.priorAdequate && probability b.posteriorAdequate
  | .fill _ _ prior posterior _ audit =>
      probability prior && probability posterior &&
        audit.all (fun a => a.typingAfter.all probability)
  | .notDone _ _ _ _ _ prior posterior .. => probability prior && probability posterior
  | .proposals _ _ ds => ds.all splitProposal
  | .partRefuted n => n.withdrawn.all (fun p => row p.1) &&
      n.discharged.all (fun p => row p.1)
  | .skim n => n.raised.all (fun p => probability p.2.1 && probability p.2.2)
  | _ => true

/-- Check every belief a choice, score, lesson or restored row can read,
including split originals, saved posteriors and proposed parents.
Numbers inside a refused reply are evidence and are outside this check. -/
def saved (s : SavedOn V) : Bool :=
  s.mission.rows.all row && s.trail.all entry &&
    s.splits.attach.all (fun e =>
      splitProposal e.val.proposal && e.val.posteriors.all probability && saved e.val.original)
termination_by sizeOf s
decreasing_by
  rcases s with ⟨mission,trail,splits,current⟩
  rcases e with ⟨⟨original,proposal,accepted,posteriors,ended⟩,mem⟩
  have inside := List.sizeOf_lt_of_mem mem
  simp at inside ⊢
  omega

theorem rowInRange (s : SavedOn V) (valid : saved s = true)
    (r : Row) (listed : r ∈ s.mission.rows) (b : ℚ) (stored : r.belief = some b) :
    0 ≤ b ∧ b ≤ 1 := by
  rw [saved] at valid
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1 r listed
  simpa [row,stored,probability] using good

theorem storedPriorInRange (s : SavedOn V) (valid : saved s = true) (id : String) :
    0 ≤ LifecycleClick.storedPrior s id ∧ LifecycleClick.storedPrior s id ≤ 1 := by
  unfold LifecycleClick.storedPrior
  cases found : s.mission.rows.find? (fun r => r.hole.id == id) with
  | none => norm_num [LifecycleFirstStep.Defaults.provisional]
  | some r =>
    cases b : r.belief with
    | none => norm_num [b,LifecycleFirstStep.Defaults.provisional]
    | some p => simpa [b] using rowInRange s valid r (List.mem_of_find?_eq_some found) p b

theorem typingBeliefInRange (s : SavedOn V) (clean : saved s = true) (id : String) :
    0 ≤ LifecycleClick.typingBelief s id ∧ LifecycleClick.typingBelief s id ≤ 1 := by
  rw [saved] at clean
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp clean).1).2
  unfold LifecycleClick.typingBelief
  generalize found : s.trail.reverse.findSome? _ = result
  cases result with
  | none => norm_num [LifecycleFirstStep.Defaults.provisional]
  | some p =>
    obtain ⟨e,mem,hit⟩ := List.exists_of_findSome?_eq_some found
    have checked := good e (List.mem_reverse.mp mem)
    cases e <;> try contradiction
    case typing b omitted said found covered words _ =>
      dsimp only at hit
      split at hit
      · have equal := Option.some.inj hit
        rw [← equal]
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
      · contradiction
    case fill q o prior posterior assumptions audit =>
      cases audit with
      | none => contradiction
      | some a =>
        dsimp only at hit
        split at hit
        · have valid := (Bool.and_eq_true_iff.mp checked).2
          change a.typingAfter.all probability = true at valid
          simpa [hit,probability] using valid
        · contradiction

theorem updateInRange (b : ℚ) (v : LifecycleTurn.ObservationValue)
    (bounds : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ LifecycleClick.update b v ∧ LifecycleClick.update b v ≤ 1 := by
  rcases bounds with ⟨lo,hi⟩
  have rest : 0 ≤ 1 - b := sub_nonneg.mpr hi
  cases v <;> simp only [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument,reduceCtorEq,if_true,if_false] <;>
    constructor <;> first | positivity | (apply (div_le_iff₀ (by linarith)).mpr; linarith)


/-- The shared fill/report writer preserves the saved range once its new
row and entry have been checked. The split history is unchanged. -/
theorem writeFillInRange (s : SavedOn V) (r : Row) (e : EntryOn V)
    (clean : saved s = true) (nextRow : row r = true) (nextEntry : entry e = true) :
    saved (LifecycleClick.writeFill s r e) = true := by
  rw [saved] at clean ⊢
  obtain ⟨checks, history⟩ := Bool.and_eq_true_iff.mp clean
  obtain ⟨rows, trail⟩ := Bool.and_eq_true_iff.mp checks
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,history⟩
  · apply List.all_eq_true.mpr
    intro u hu
    obtain ⟨old,listed,rfl⟩ := List.mem_map.mp hu
    split
    · exact nextRow
    · exact List.all_eq_true.mp rows _ listed
  · simp [LifecycleClick.writeFill,trail,nextEntry]


theorem auditInRange (s : SavedOn V) (r : Row) (o : LifecycleTurn.HoleObservation)
    (review : Option LifecycleClick.FillReview) (clean : saved s = true) :
    (LifecycleClick.auditOf s r o review).all (fun a => a.typingAfter.all probability) = true := by
  cases review with
  | none => rfl
  | some review =>
    simp only [LifecycleClick.auditOf,Option.map_some,Option.all_some]
    cases found : (LifecycleClick.effectiveReview o review).diagnosis with
    | none => rfl
    | some diagnosis =>
      simp only [Option.bind_some]
      split
      · exact decide_eq_true (updateInRange _ _ (typingBeliefInRange s clean r.hole.id))
      · rfl

theorem acceptedFillInRange (s : SavedOn V) (r : Row) (q : String)
    (o : LifecycleTurn.HoleObservation) (ids : List String) (review : Option LifecycleClick.FillReview)
    (b : ℚ) (bounds : 0 ≤ b ∧ b ≤ 1) (clean : saved s = true) :
    let final := LifecycleClick.finalVerdict o review
    let next := LifecycleClick.update b final.value
    let hole := if final.value = .passingWitness then {r.hole with typing := .filled q} else r.hole
    saved (LifecycleClick.writeFill s {r with hole, belief := some next}
      (.fill q final b next ids (LifecycleClick.auditOf s r o review))) = true := by
  dsimp only
  apply writeFillInRange s _ _ clean
  · exact decide_eq_true (updateInRange _ _ bounds)
  · simp [entry,probability,bounds,updateInRange _ _ bounds,auditInRange s r o review clean]

theorem acceptedReportInRange (s : SavedOn V) (r : Row) (id q worker reason receipt : String)
    (ids : List String) (b : ℚ) (bounds : 0 ≤ b ∧ b ≤ 1) (clean : saved s = true) :
    let next := LifecycleClick.update b .recordedMismatch
    saved (LifecycleClick.writeFill s {r with belief := some next}
      (.notDone id q worker reason receipt b next ids r.hole.place.reading.contentHash)) = true := by
  dsimp only
  apply writeFillInRange s _ _ clean
  · exact decide_eq_true (updateInRange _ _ bounds)
  · simp [entry,probability,bounds,updateInRange _ _ bounds]

private theorem productInRange (xs : List ℚ) (bounds : ∀ b ∈ xs, 0 ≤ b ∧ b ≤ 1) :
    0 ≤ xs.prod ∧ xs.prod ≤ 1 := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have left := bounds b List.mem_cons_self
    have right := ih (fun q h => bounds q (List.mem_cons_of_mem _ h))
    exact ⟨mul_nonneg left.1 right.1, mul_le_one₀ left.2 right.1 right.2⟩

theorem restoreRowsInRange (s : SavedOn V) (p : LifecycleSplit.Proposal V) (clean : saved s = true) :
    saved (LifecycleSplit.restoreRows s p) = true := by
  unfold LifecycleSplit.restoreRows
  split
  · rename_i ready
    have complete := ready.1
    have parent : row (LifecycleSplit.parentNow s p) = true := by
      have h := productInRange (p.parts.map fun a => LifecycleClick.storedPrior s a.id) (by
        intro q h
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact storedPriorInRange s clean a.id)
      simpa [row,probability,LifecycleSplit.parentNow,complete,LifecycleSplit.belief] using h
    rw [saved] at clean ⊢
    obtain ⟨all,history⟩ := Bool.and_eq_true_iff.mp clean
    obtain ⟨rows,trail⟩ := Bool.and_eq_true_iff.mp all
    have joined : (s.mission.rows.map (LifecycleSplit.joined s p)).all row = true := by
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      simpa only [row,(LifecycleSplit.joinedFields s p u).2.2] using List.all_eq_true.mp rows u hu
    simp only [List.all_cons,parent,joined,trail,history,Bool.and_self]
  · exact clean

theorem restoreCompletedInRange (s : SavedOn V) (clean : saved s = true) :
    saved (LifecycleSplit.restoreCompleted s) = true := by
  unfold LifecycleSplit.restoreCompleted
  induction s.splits with
  | nil => exact clean
  | cons e es ih =>
    rw [List.foldr_cons]
    split
    · exact restoreRowsInRange _ _ ih
    · exact ih


theorem passiveInRange (s : SavedOn V) (entries : List (EntryOn V)) (clean : saved s = true)
    (checks : entries.all entry = true) :
    saved {s with trail := s.trail ++ entries} = true := by
  rw [saved] at clean ⊢
  simpa only [List.all_append,checks,Bool.and_true] using clean

theorem attemptedFillInRange (s : SavedOn V) (c : LifecycleClick.ViewOn V) (id q : String)
    (o : LifecycleTurn.HoleObservation) (ids : List String) (review : Option LifecycleClick.FillReview)
    (a : Option (String → ℚ)) (clean : saved s = true)
    (bounds : 0 ≤ a.elim (LifecycleClick.prior s (.attemptFill id)) (fun read => read id) ∧
      a.elim (LifecycleClick.prior s (.attemptFill id)) (fun read => read id) ≤ 1) :
    saved (LifecycleClick.apply c s (.attemptFill id) (.fill q o ids review) a) = true := by
  simp only [LifecycleClick.apply]
  split
  · exact passiveInRange _ _ clean rfl
  · split
    · exact passiveInRange _ _ clean rfl
    · rename_i r _
      split
      · split
        · rename_i passed
          apply restoreCompletedInRange
          simpa only [if_pos passed] using (acceptedFillInRange _ r q o ids review _ bounds clean)
        · rename_i failed
          simpa only [if_neg failed] using (acceptedFillInRange _ r q o ids review _ bounds clean)
      · exact passiveInRange _ _ clean rfl

theorem attemptedReportInRange (s : SavedOn V) (c : LifecycleClick.ViewOn V) (id rowId q worker reason receipt : String)
    (ids : List String) (a : Option (String → ℚ)) (clean : saved s = true)
    (bounds : 0 ≤ a.elim (LifecycleClick.prior s (.attemptFill id)) (fun read => read id) ∧
      a.elim (LifecycleClick.prior s (.attemptFill id)) (fun read => read id) ≤ 1) :
    saved (LifecycleClick.apply c s (.attemptFill id) (.notDone rowId q worker reason receipt ids) a) = true := by
  simp only [LifecycleClick.apply]
  split
  · exact passiveInRange _ _ clean rfl
  · split
    · exact passiveInRange _ _ clean rfl
    · rename_i r _
      split
      · exact acceptedReportInRange _ r rowId q worker reason receipt ids _ bounds clean
      · exact passiveInRange _ _ clean rfl


theorem setCurrentInRange (s : SavedOn V) (current : Option LifecyclePreferenceTable.Readout) :
    saved {s with current} = saved s := by
  rw [saved,saved]

theorem childInRange (p : LifecycleSplit.Proposal V) (a : LifecycleSplit.Part V)
    (bounds : 0 ≤ a.share ∧ a.share ≤ 1) :
    row (LifecycleSplit.child p a) = true := by
  have posterior : 0 ≤ a.posterior ∧ a.posterior ≤ 1 := by
    unfold LifecycleSplit.Part.posterior
    split
    · exact bounds
    · exact updateInRange _ _ bounds
  unfold row LifecycleSplit.child
  cases a.built with
  | none => exact decide_eq_true posterior
  | some observed => exact decide_eq_true (updateInRange _ _ posterior)

theorem installInRange (s : SavedOn V) (p : LifecycleSplit.Proposal V) (clean : saved s = true)
    (shares : ∀ a ∈ p.parts, 0 ≤ a.share ∧ a.share ≤ 1) :
    saved (LifecycleSplit.install s p) = true := by
  rw [saved] at clean ⊢
  obtain ⟨aggregate,history⟩ := Bool.and_eq_true_iff.mp clean
  obtain ⟨rows,trail⟩ := Bool.and_eq_true_iff.mp aggregate
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,trail⟩,history⟩
  apply List.all_eq_true.mpr
  intro u mem
  obtain ⟨r,old,listed⟩ := List.mem_flatMap.mp mem
  unfold LifecycleSplit.replace at listed
  split at listed
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp listed
    exact childInRange _ a (shares a ha)
  · obtain rfl := List.mem_singleton.mp listed
    simpa only [row,LifecycleSplit.route] using List.all_eq_true.mp rows _ old


theorem availableParentInRange (s : SavedOn V) (p : Row) (clean : saved s = true)
    (available : LifecycleSplit.availableParent s p) : row p = true := by
  obtain ⟨⟨r,⟨listed,_⟩,matching⟩,_⟩ := available
  cases matching with
  | inl same =>
    subst p
    rw [saved] at clean
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp clean).1).1 _ listed
  | inr list =>
    obtain ⟨_,l,_,_,_,old,_,rfl⟩ := list
    cases b : r.belief with
    | none => norm_num [row,LifecycleSplit.fromList,b,probability,LifecycleFirstStep.Defaults.provisional]
    | some q =>
      exact decide_eq_true (rowInRange s clean r listed q b)

theorem splitInRange (s : SavedOn V) (p : LifecycleSplit.Proposal V) (n : ℕ)
    (clean : saved s = true) (parent : row p.parent = true)
    (shares : ∀ a ∈ p.parts, 0 ≤ a.share ∧ a.share ≤ 1) :
    saved (LifecycleSplit.split ⟨s⟩ p n).saved = true := by
  let e : SplitEntry V := ⟨{s with current := none}, p, decide (LifecycleSplit.accepts ⟨s⟩ p n),
    if p.review.isSome then p.parts.map LifecycleSplit.Part.posterior else p.parts.map LifecycleSplit.Part.share,
    false⟩
  have post : e.posteriors.all probability = true := by
    change (if p.review.isSome then p.parts.map LifecycleSplit.Part.posterior else p.parts.map LifecycleSplit.Part.share).all probability = true
    split <;> apply List.all_eq_true.mpr <;> intro b hb
    · obtain ⟨part,listed,rfl⟩ := List.mem_map.mp hb
      unfold LifecycleSplit.Part.posterior
      split
      · exact decide_eq_true (shares part listed)
      · exact decide_eq_true (updateInRange _ _ (shares part listed))
    · obtain ⟨part,listed,rfl⟩ := List.mem_map.mp hb
      exact decide_eq_true (shares part listed)
  have extend (u : SavedOn V) (base : saved u = true) (old : u.splits = s.splits) :
      saved {u with splits := s.splits ++ [e]} = true := by
    rw [saved] at base ⊢
    obtain ⟨kept,entries⟩ := Bool.and_eq_true_iff.mp base
    refine Bool.and_eq_true_iff.mpr ⟨kept,List.all_eq_true.mpr ?_⟩
    intro part _
    have located := part.property
    rcases List.mem_append.mp located with previous | added
    · have h : part.val ∈ u.splits := old.symm ▸ previous
      exact List.all_eq_true.mp entries ⟨part.val,h⟩ (List.mem_attach _ _)
    · have eq := List.mem_singleton.mp added
      change (splitProposal part.val.proposal && part.val.posteriors.all probability && saved part.val.original) = true
      rw [eq]
      have proposal : splitProposal p = true :=
        Bool.and_eq_true_iff.mpr ⟨parent,List.all_eq_true.mpr fun a ha => decide_eq_true (shares a ha)⟩
      simp only [e,proposal,post,setCurrentInRange,clean,Bool.and_self]
  by_cases ok : LifecycleSplit.accepts ⟨s⟩ p n
  · simp only [LifecycleSplit.split,if_pos ok]
    exact restoreCompletedInRange _ (extend _ (installInRange s p clean shares) rfl)
  · simp only [LifecycleSplit.split,if_neg ok]
    exact extend _ clean rfl


theorem askSplitInRange (c : LifecycleClick.ViewOn V) (s : SavedOn V)
    (id : String) (ps : List (LifecycleSplit.Proposal V)) (clean : saved s = true) :
    saved (LifecycleClick.apply c s (.askSplit id) (.proposals ps)) = true := by
  simp only [LifecycleClick.apply]
  apply passiveInRange _ _ clean
  unfold LifecycleSplit.askReply
  split
  · rename_i good
    obtain ⟨r,_,valid⟩ := good
    simp only [List.all_cons,List.all_nil,Bool.and_true,entry]
    apply List.all_eq_true.mpr
    intro p hp
    have allowed := (valid.2.2.2.2 p hp).2.2.2.2.2
    exact Bool.and_eq_true_iff.mpr ⟨availableParentInRange s p.parent clean allowed.available,
      List.all_eq_true.mpr fun a ha =>
        decide_eq_true ⟨(allowed.parts a ha).2.2.2.1,(allowed.parts a ha).2.2.2.2.1⟩⟩
  · rfl

private theorem pendingBounds (c : LifecycleClick.ViewOn V) (s : SavedOn V)
    (id : String) (p : LifecycleSplit.Proposal V) (waiting : p ∈ LifecycleSplit.pending c s id) :
    LifecycleSplit.availableParent s p.parent ∧ ∀ a ∈ p.parts, 0 ≤ a.share ∧ a.share ≤ 1 := by
  unfold LifecycleSplit.pending at waiting
  obtain ⟨e,_,h⟩ := List.mem_flatMap.mp waiting
  cases e <;> try contradiction
  case proposals =>
    simp at h
    exact ⟨h.2.2.2.2.2,h.2.2.2.1.2.2⟩

theorem reviewSplitInRange (c : LifecycleClick.ViewOn V) (s : SavedOn V) (id name : String)
    (p : LifecycleSplit.Proposal V) (clean : saved s = true) :
    saved (LifecycleClick.apply c s (.splitBy id name) (.review p)) = true := by
  simp only [LifecycleClick.apply,LifecycleSplit.reviewReply]
  split
  · exact passiveInRange _ _ clean rfl
  · split
    · exact passiveInRange _ _ clean rfl
    · rename_i same
      split
      · exact passiveInRange _ _ clean rfl
      · obtain ⟨d,hd,_,eq⟩ := not_not.mp same
        have bounds := pendingBounds c s id p.draft (eq.symm ▸ hd)
        have parent := availableParentInRange s p.parent clean bounds.1
        have shares : ∀ a ∈ p.parts, 0 ≤ a.share ∧ a.share ≤ 1 := by
          intro a ha
          let bare : LifecycleSplit.Part V := {a with vote := none, feasibility := none}
          have listed : bare ∈ p.draft.parts := List.mem_map.mpr ⟨a,ha,rfl⟩
          exact bounds.2 bare listed
        have stable := splitInRange s p LifecycleSplit.spareNames clean parent shares
        split
        · exact stable
        · exact passiveInRange _ _ stable rfl


theorem attemptedTypingInRange (c : LifecycleClick.ViewOn V) (s : SavedOn V)
    (id : String) (key : String × String) (p : LifecyclePatternInput.FittedPattern V) (q receipt words : String)
    (d : LifecycleHole.TypingVerdict) (omitted : Finset V) (judge : Option String)
    (a : Option (String → ℚ)) (clean : saved s = true) :
    saved (LifecycleClick.apply c s (.typeHole id key) (.typing p q receipt d omitted words judge) a) = true := by
  simp only [LifecycleClick.apply]
  split
  · rename_i eligible
    split
    · let r := eligible.choose
      let v := (LifecycleClick.typingRead d (omitted ∪ LifecycleClick.missing s id p)).1
      have writing := eligible.choose_spec.1
      rw [saved] at clean ⊢
      obtain ⟨aggregate,history⟩ := Bool.and_eq_true_iff.mp clean
      obtain ⟨rows,trail⟩ := Bool.and_eq_true_iff.mp aggregate
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,history⟩
      · change (LifecycleFirstFit.write writing (fun _ => q) receipt v judge).1.rows.all row = true
        unfold LifecycleFirstFit.write
        split
        · apply List.all_eq_true.mpr
          intro t ht
          obtain ⟨u,listed,rfl⟩ := List.mem_map.mp ht
          unfold LifecycleFirstFit.replaceRow
          split
          · simpa only [row] using List.all_eq_true.mp rows _ writing.listed
          · exact List.all_eq_true.mp rows _ listed
        · exact rows
      · change (s.trail ++ (LifecycleFirstFit.write writing (fun _ => q) receipt v judge).2.map _).all entry = true
        rw [List.all_append,trail,Bool.true_and]
        simp only [LifecycleFirstFit.write,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
          Bool.and_true,entry,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
        change (probability (1/2) && probability
          (if v = .adequate then 9/10 else 1 - 9/10)) = true
        generalize v = e
        cases e <;> norm_num [probability,
          show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide]
    · exact passiveInRange _ _ clean rfl
  · split <;> exact passiveInRange _ _ clean rfl


private theorem splitChecks (s : SavedOn V) (clean : saved s = true) (e : SplitEntry V)
    (listed : e ∈ s.splits) :
    (splitProposal e.proposal && e.posteriors.all probability && saved e.original) = true := by
  rw [saved] at clean
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp clean).2 ⟨e,listed⟩ (List.mem_attach _ _)

private theorem checkedRow (s : SavedOn V) (clean : saved s = true) (r : Row)
    (listed : r ∈ s.mission.rows) : row r = true := by
  rw [saved] at clean
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp clean).1).1 _ listed

theorem rollInRange (e : SplitEntry V) (s : SavedOn V) (clean : saved s = true) :
    saved (LifecycleSplit.roll e s) = true := by
  unfold LifecycleSplit.roll
  split
  · split
    · exact restoreRowsInRange _ _ clean
    · have h := productInRange (e.proposal.parts.map fun a => LifecycleClick.storedPrior s a.id) (by
        intro q h
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact storedPriorInRange s clean a.id)
      have good : probability (LifecycleSplit.belief s e.proposal) = true := decide_eq_true h
      rw [saved] at clean ⊢
      simpa only [List.all_cons,row,Option.all_some,good,Bool.true_and] using clean
  · exact clean

theorem basisInRange (s : SavedOn V) (r : Row) (clean : saved s = true)
    (listed : r ∈ s.mission.rows) :
    (LifecycleSplit.Refuted.basis s r).1.all probability = true := by
  unfold LifecycleSplit.Refuted.basis
  cases h : LifecycleSplit.Refuted.lastPass s r with
  | none =>
    generalize seen : s.splits.reverse.findSome? _ = built
    cases built with
    | none => exact checkedRow s clean r listed
    | some b =>
      obtain ⟨e,mem,hit⟩ := List.exists_of_findSome?_eq_some seen
      split at hit
      · obtain ⟨part,member,found⟩ := List.exists_of_findSome?_eq_some hit
        split at found
        · have eq := Option.some.inj found
          change probability b = true
          rw [← eq]
          have all := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (splitChecks s clean e (List.mem_reverse.mp mem))).1
          have share : 0 ≤ part.share ∧ part.share ≤ 1 :=
            of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp all.1).2 part member)
          unfold LifecycleSplit.Part.posterior
          split
          · exact decide_eq_true share
          · exact decide_eq_true (updateInRange _ _ share)
        · contradiction
      · contradiction
  | some value =>
    unfold LifecycleSplit.Refuted.lastPass at h
    obtain ⟨e,mem,hit⟩ := List.exists_of_findSome?_eq_some h
    have trail := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (saved.eq_def s ▸ clean)).1).2
    cases e <;> try contradiction
    case fill q o prior posterior ids audit =>
      dsimp only at hit
      split at hit
      · cases hit
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (trail _ (List.mem_reverse.mp mem))).1).1
      · contradiction


private theorem parentBackInRange (s : SavedOn V) (p : LifecycleSplit.Proposal V) (clean : saved s = true) :
    row (LifecycleSplit.Refuted.parentBack s p) = true := by
  let rolled := (LifecycleSplit.Refuted.lower s p).foldr LifecycleSplit.roll s
  have good : saved rolled = true := by
    unfold rolled
    generalize LifecycleSplit.Refuted.lower s p = es
    induction es with
    | nil => exact clean
    | cons e es ih => exact rollInRange e _ ih
  have h := productInRange (p.parts.map fun a => LifecycleClick.storedPrior rolled a.id) (by
    intro q h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact storedPriorInRange rolled good a.id)
  simp only [row,LifecycleSplit.Refuted.parentBack,LifecycleSplit.returnBelief,Option.all_some]
  change probability (LifecycleSplit.belief rolled p) = true
  exact decide_eq_true h

private theorem redirectBelief (s : SavedOn V) (p : LifecycleSplit.Proposal V) (r : Row) :
    (LifecycleSplit.Refuted.redirect s p r).belief = r.belief := by
  unfold LifecycleSplit.Refuted.redirect LifecycleSplit.redirectNames
  split <;> rfl

private theorem reviseInRange (s : SavedOn V) (p : LifecycleSplit.Proposal V) (r : Row)
    (clean : saved s = true) (mem : r ∈ s.mission.rows) :
    row (LifecycleSplit.Refuted.revise s p r) = true := by
  unfold LifecycleSplit.Refuted.revise
  split
  · exact basisInRange s r clean mem
  · split
    · simpa only [row,redirectBelief] using checkedRow s clean r mem
    · split
      · simpa only [row,redirectBelief] using checkedRow s clean r mem
      · exact checkedRow s clean r mem

private theorem refutedReturnInRange (s : SavedOn V) (p : LifecycleSplit.Proposal V)
    (clean : saved s = true) : saved (LifecycleSplit.Refuted.returned s p) = true := by
  have rows : ((s.mission.rows.filter fun r => decide (LifecycleSplit.Refuted.retained s p r)).map
      (LifecycleSplit.Refuted.revise s p)).all row = true := by
    apply List.all_eq_true.mpr
    intro u hu
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hu
    exact reviseInRange s p r clean (List.mem_filter.mp mem).1
  have head := parentBackInRange s p clean
  rw [saved] at clean ⊢
  obtain ⟨checks,earlier⟩ := Bool.and_eq_true_iff.mp clean
  have trail := (Bool.and_eq_true_iff.mp checks).2
  simp only [LifecycleSplit.Refuted.returned,List.all_cons,head,rows,trail,earlier,Bool.and_self]

private theorem markedInRange (s : SavedOn V) (r : LifecycleSplit.Refuted.Record V)
    (clean : saved s = true) : saved (LifecycleSplit.Refuted.mark s r) = true := by
  have all := clean
  rw [saved] at all ⊢
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp all).1,List.all_eq_true.mpr ?_⟩
  intro e _
  have mem := e.property
  obtain ⟨old,listed,eq⟩ := List.mem_map.mp mem
  have bounds := splitChecks s clean old listed
  change (splitProposal e.val.proposal && e.val.posteriors.all probability && saved e.val.original) = true
  rw [← eq]
  split <;> exact bounds


theorem recordedRefutationInRange (s : SavedOn V) (id : String) (index : ℕ)
    (o : LifecycleTurn.HoleObservation) (clean : saved s = true) :
    saved (LifecycleSplit.Refuted.recorded s id index o) = true := by
  unfold LifecycleSplit.Refuted.recorded
  split
  · exact passiveInRange _ _ clean rfl
  · split
    · exact passiveInRange _ _ clean rfl
    · rename_i e _
      cases refusal : LifecycleSplit.Refuted.refusal s e o with
      | some why =>
        simp only [LifecycleSplit.Refuted.retire,LifecycleSplit.Refuted.write,refusal]
        exact passiveInRange _ _ (markedInRange _ _ clean) rfl
      | none =>
        simp only [LifecycleSplit.Refuted.retire,LifecycleSplit.Refuted.write,refusal]
        apply passiveInRange _ _ (markedInRange _ _ (refutedReturnInRange _ _ clean))
        simp only [List.all_cons,List.all_nil,Bool.and_true,entry]
        apply Bool.and_eq_true_iff.mpr
        constructor
        · apply List.all_eq_true.mpr
          intro r hr
          obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hr
          exact checkedRow s clean u (List.mem_filter.mp mem).1
        · apply List.all_eq_true.mpr
          intro r hr
          obtain ⟨u,mem,found⟩ := List.mem_flatMap.mp hr
          split at found
          · obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp found
            split at hit
            · cases hit
              exact checkedRow s clean u mem
            · contradiction
          · contradiction


/-- The writer preserves the range of beliefs that the machine can use.
A rejected reply can still retain out-of-range numbers as evidence. -/
theorem applyInRange (c : LifecycleClick.ViewOn V) (s : SavedOn V) (action : LifecycleClick.Action)
    (verdict : LifecycleClick.VerdictOn V) (attempt : Option (String → ℚ)) (clean : saved s = true)
    (bounds : ∀ id, 0 ≤ attempt.elim (LifecycleClick.prior s (.attemptFill id)) (fun read => read id) ∧
      attempt.elim (LifecycleClick.prior s (.attemptFill id)) (fun read => read id) ≤ 1) :
    saved (LifecycleClick.apply c s action verdict attempt) = true := by
  have batch (id : String) (fs : List (LifecyclePatternInput.FittedPattern V × String × LifecycleClick.FitReply))
      (s : SavedOn V) (valid : saved s = true) :
      saved (fs.foldl (LifecycleClick.recordFit c id) s) = true := by
    induction fs generalizing s with
    | nil => exact valid
    | cons f fs ih =>
      apply ih
      rcases f with ⟨p,q,d⟩
      unfold LifecycleClick.recordFit
      apply passiveInRange _ _ valid
      split_ifs <;> rfl
  cases action <;> induction verdict
  all_goals first
    | exact attemptedFillInRange _ _ _ _ _ _ _ _ clean (bounds _)
    | exact attemptedReportInRange _ _ _ _ _ _ _ _ _ _ clean (bounds _)
    | exact attemptedTypingInRange _ _ _ _ _ _ _ _ _ _ _ _ clean
    | exact askSplitInRange _ _ _ _ clean
    | exact reviewSplitInRange _ _ _ _ _ clean
    | (simp only [LifecycleClick.apply]; first | exact clean | exact passiveInRange _ _ clean rfl | skip)
  case attemptFill.withReading reply i o ih =>
    cases reply <;> dsimp only <;> try exact passiveInRange _ _ clean rfl
    all_goals split
    all_goals first | exact recordedRefutationInRange _ _ _ _ ih | exact ih
  case writePattern.supply =>
    apply passiveInRange _ _ clean
    unfold LifecycleClick.supplyTrail
    dsimp only
    split_ifs <;> rfl
  all_goals split <;> first | exact passiveInRange _ _ clean rfl | exact batch _ _ _ clean

end
end DarkTower.WarMachine.WholeClickBeliefCheck
