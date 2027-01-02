import DarkTower.WarMachine.WholeClickDelivered

/-!
The cost on a fill or typing observation is a label. Changing it on the
observation, a rebuttal or a failed attempt's separate reading leaves
work, beliefs and next offers alone. The receipt is what the cost table reads.
Split acceptance also ignores feasibility and built costs. A built cost
must still match the draft. The actual entries stay intact.
-/
namespace DarkTower.WarMachine.LifecycleFillCostLabel
open LifecycleClick LifecycleTurn LifecycleSplit LifecycleHole
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
def level (o : HoleObservation) (k : CostBucket) := {o with cost := k}
def reviewAt (r : Option FillReview) (k : CostBucket) :=
  r.map fun v => {v with rebuttal := v.rebuttal.map fun (x : String × Option HoleObservation) => (x.1,x.2.map (level · k))}
def cleanAnswer : Answer V → Answer V
  | .fill q o ids r => .fill q (level o .low) ids (reviewAt r .low)
  | a => a
def typingAt (b : TypingBreadcrumb) (k : CostBucket) :=
  {b with observation := {b.observation with evidence := level b.observation.evidence k}}
def clean : EntryOn V → EntryOn V
  | .typing b omitted said found covered words reviewer =>
    .typing (typingAt b .low) omitted said found covered words reviewer
  | .fill q o b n ids audit => .fill q (level o .low) b n ids
      (audit.map fun a => {a with first := level a.first .low, review := (reviewAt (some a.review) .low).getD a.review})
  | .rejected a why r => .rejected a why (cleanAnswer r)
  | .partRefuted n => .partRefuted {n with reading := level n.reading .low}
  | e => e
structure Same (s t : SavedOn V) : Prop where
  mission : s.mission = t.mission
  splits : s.splits = t.splits
  current : s.current = t.current
  trail : s.trail.map clean = t.trail.map clean
variable {s t : SavedOn V}
theorem Same.refl (s : SavedOn V) : Same s s := ⟨rfl,rfl,rfl,rfl⟩
theorem Same.append (h : Same s t) {a b : EntryOn V} (e : clean a = clean b) :
    Same {s with trail := s.trail ++ [a]} {t with trail := t.trail ++ [b]} :=
  ⟨h.mission,h.splits,h.current,by simp [h.trail,e]⟩
theorem Same.prior (h : Same s t) : prior s = prior t := by
  funext a
  cases a <;> simp only [LifecycleClick.prior,chanceReading,storedPrior,h.mission,h.current]
theorem Same.score (h : Same s t) (m : Finset Action) (a : ↥m) :
    holeScore s m a = holeScore t m a := by
  simp only [holeScore,h.current,h.prior]
theorem Same.needs (h : Same s t) (r : LifecycleHoleRows.Row) :
    LifecycleSplit.returnNeeds s r = LifecycleSplit.returnNeeds t r := by
  have back : turnBack s = turnBack t := by funext e y; simp only [turnBack,h.mission]
  simp only [LifecycleSplit.returnNeeds,back,h.mission,h.splits,absent]
  split_ifs
  · rfl
  · rfl
  · congr 1
    funext a b
    split_ifs <;> rfl
theorem Same.restored (h : Same s t) (p : Proposal V) : Same (restoreRows s p) (restoreRows t p) := by
  have j : joined s p = joined t p := by funext r; simp [joined,canRejoin,h.mission]
  simp only [restoreRows,complete,absent,settled,h.mission,parentNow,belief,storedPrior,h.needs,j]
  split_ifs <;> constructor <;> simp [h.mission,h.current,h.splits,h.trail]
theorem Same.restore (h : Same s t) : Same (restoreCompleted s) (restoreCompleted t) := by
  unfold restoreCompleted
  rw [h.splits]
  induction t.splits with
  | nil => exact h
  | cons e es ih =>
    rw [List.foldr_cons,List.foldr_cons]
    split
    · exact ih.restored _
    · exact ih
theorem reviewFacts (o : HoleObservation) (r : Option FillReview) (k l : CostBucket) :
    (validReview (level o k) (reviewAt r l) ↔ validReview o r) ∧
    level (finalVerdict (level o k) (reviewAt r l)) .low = level (finalVerdict o r) .low ∧
    reviewAt (reviewAt r l) .low = reviewAt r .low := by
  rcases r with _|⟨_|⟨w,_|u⟩,d⟩ <;> exact ⟨Iff.rfl,rfl,rfl⟩
theorem fill (c : ViewOn V) (s : SavedOn V) (i q : String) (o : HoleObservation)
    (ids : List String) (r : Option FillReview) (k l : CostBucket) :
    Same (apply c s (.attemptFill i) (.fill q (level o k) ids (reviewAt r l)))
      (apply c s (.attemptFill i) (.fill q o ids r)) := by
  rw [apply.eq_7,apply.eq_7]
  have facts := reviewFacts o r k l
  simp only [facts.1]
  simp only [repeatedRevision,JudgeIndependent,level]
  have same (why : Rejection) : Same
      {s with trail := s.trail ++ [.rejected (.attemptFill i) why (.fill q (level o k) ids (reviewAt r l))]}
      {s with trail := s.trail ++ [.rejected (.attemptFill i) why (.fill q o ids r)]} :=
    (Same.refl s).append (by simp only [clean,cleanAnswer,facts.2.2]; rfl)
  split
  · exact same _
  split
  · exact same _
  · rename_i row _
    split
    · let f := finalVerdict (level o k) (reviewAt r l)
      let g := finalVerdict o r
      have eq : level f .low = level g .low := facts.2.1
      have v : (level f .low).value = (level g .low).value := congrArg HoleObservation.value eq
      have a (b n : ℚ) : clean (EntryOn.fill (V := V) q f b n ids (auditOf s row (level o k) (reviewAt r l))) =
          clean (.fill q g b n ids (auditOf s row o r)) := by
        simp only [clean,eq,auditOf]
        rcases r with _|⟨_|⟨w,_|u⟩,_|d⟩ <;> try rfl
        all_goals
          simp only [reviewAt,Option.map_some,effectiveReview,omittedFault,Option.bind_some,level]
          by_cases hj : d.judge ≠ o.judge
          · simp only [if_pos hj]
            rfl
          · simp only [if_neg hj]
            by_cases hw : d.judge = o.author
            · simp only [if_pos hw]
              rfl
            · simp only [if_neg hw]
              by_cases hr : d.receipt = ""
              · simp only [if_pos hr]
                rfl
              · simp only [if_neg hr]
                rfl
      simp only [show (finalVerdict {o with cost := k} (reviewAt r l)).value = (finalVerdict o r).value from v]
      split <;> first | apply Same.restore | skip
      all_goals exact ⟨rfl,rfl,rfl,by simp only [writeFill,List.map_append,List.map_singleton]; exact congrArg (fun e => s.trail.map clean ++ [e]) (a _ _)⟩
    · exact same _
theorem Same.mem (h : Same s t) (e : EntryOn V) (fixed : clean e = e)
    (unique : ∀ a, clean a = e → a = e) : e ∈ s.trail ↔ e ∈ t.trail := by
  have eq (xs : List (EntryOn V)) : e ∈ xs.map clean ↔ e ∈ xs :=
    List.mem_map.trans ⟨fun ⟨a,ha,eq⟩ => unique a eq ▸ ha, fun he => ⟨e,he,fixed⟩⟩
  rw [← eq s.trail,← eq t.trail,h.trail]
theorem Same.read (h : Same s t) {A : Type} (f : EntryOn V → Option A)
    (ok : ∀ e, f (clean e) = f e) : s.trail.filterMap f = t.trail.filterMap f := by
  have eq (xs : List (EntryOn V)) : (xs.map clean).filterMap f = xs.filterMap f :=
    List.filterMap_map.trans (List.filterMap_congr fun e _ => ok e)
  rw [← eq s.trail,← eq t.trail,h.trail]
theorem Same.typingPrior (h : Same s t) (i : String) :
    typingBelief s i = typingBelief t i := by
  have read (u : SavedOn V) :
      typingBelief {u with trail := u.trail.map clean} i = typingBelief u i := by
    simp only [LifecycleClick.typingBelief,← List.map_reverse,List.findSome?_map]
    congr 2
    funext e
    cases e <;> try rfl
    case fill _ _ _ _ _ audit => cases audit <;> rfl
  rw [← read s,← read t]
  simp only [LifecycleClick.typingBelief,h.trail,h.mission]
theorem Same.question (h : Same s t) (p : LifecyclePatternInput.FittedPattern V) :
    LifecycleFirstFit.openQuestion p (judgments s.trail) ↔ LifecycleFirstFit.openQuestion p (judgments t.trail) := by
  let relabel := fun b => typingAt b .low
  have j : (judgments s.trail).map relabel = (judgments t.trail).map relabel := by
    simp only [judgments,List.map_filterMap]
    exact h.read _ fun e => by cases e <;> rfl
  have read (xs : List TypingBreadcrumb) :
      LifecycleFirstFit.openQuestion p (xs.map relabel) ↔ LifecycleFirstFit.openQuestion p xs := by
    simp only [LifecycleFirstFit.openQuestion,← List.map_reverse,List.find?_map]
    let key := fun b => decide (LifecycleFirstFit.asked b = LifecycleFirstFit.question p)
    rw [show key ∘ relabel = key from rfl]
    cases xs.reverse.find? key <;> simp [relabel,typingAt]
  rw [← read (judgments s.trail), j, read]
theorem Same.fits (h : Same s t) (c : ViewOn V) (r : LifecycleHoleRows.Row) :
    fitsInHand c s r = fitsInHand c t r := by
  have j (p : LifecyclePatternInput.FittedPattern V) :
      LifecycleFirstFit.EligibleIndex c.text t.mission (judgments s.trail) (single p) (only p) r ↔
      LifecycleFirstFit.EligibleIndex c.text t.mission (judgments t.trail) (single p) (only p) r := by
    exact ⟨fun a => {a with fresh := (h.question _).mp a.fresh},
           fun a => {a with fresh := (h.question _).mpr a.fresh}⟩
  have no : refused r.hole.id c.textHash s = refused r.hole.id c.textHash t := h.read _ fun e => by cases e <;> rfl
  have byWriter (key who : String) : writtenBy key who s.trail = writtenBy key who t.trail := by
    have read (xs : List (EntryOn V)) : writtenBy key who (xs.map clean) = writtenBy key who xs := by
      unfold writtenBy
      rw [List.any_map]
      congr 1; funext e; cases e <;> rfl
    rw [← read s.trail,← read t.trail,h.trail]
  simp only [fitsInHand,h.mission,no,j,mayJudge,byWriter]
  exact h.read _ fun e => by cases e <;> rfl
theorem Same.offers (h : Same s t) (c : ViewOn V) (r : LifecycleHoleRows.Row) :
    offer c s r = offer c t r := by
  have fit (f : FitNote V) (d : Option (Finset V)) :
      EntryOn.fitted f .fits d ∈ s.trail ↔ EntryOn.fitted f .fits d ∈ t.trail :=
    h.mem _ rfl fun e a => by cases e <;> simp [clean] at a; simp [a]
  have shut : LifecycleClick.closed s r.hole.id c.textHash .write ↔ LifecycleClick.closed t r.hole.id c.textHash .write := by
    unfold LifecycleClick.closed
    refine exists_congr fun w => exists_congr fun p => ?_
    exact h.mem _ rfl fun e a => by cases e <;> simp [clean] at a; simp [a]
  have needs (xs : List (EntryOn V)) :
      needsWrite r.hole.id c.textHash (xs.map clean) = needsWrite r.hole.id c.textHash xs := by
    induction xs with
    | nil => rfl
    | cons e xs ih => cases e <;> simp [clean,needsWrite,ih]
  have write : needsWrite r.hole.id c.textHash s.trail.reverse =
      needsWrite r.hole.id c.textHash t.trail.reverse := by
    rw [← needs s.trail.reverse,← needs t.trail.reverse,List.map_reverse,List.map_reverse,h.trail]
  simp only [offer,typingKeys,fullInHand,coversKey,owed,finish,h.fits,fit,h.mission,shut,write]
  congr 1
/-- Rewriting only the saved typing labels preserves the whole mission.
The same comparison applies to one entry or to every typing in the trail. -/
theorem typing (s : SavedOn V) (k : CostBucket) :
    Same {s with trail := s.trail.map fun e => match e with
      | .typing b omitted said found covered words reviewer =>
        .typing (typingAt b k) omitted said found covered words reviewer
      | e => e} s := by
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  cases e <;> rfl
theorem typingEntry (s : SavedOn V) (b : TypingBreadcrumb) (omitted : Finset V)
    (said : TypingVerdict) (found covered : Finset V) (words : String) (k : CostBucket) :
    Same {s with trail := s.trail ++ [.typing (typingAt b k) omitted said found covered words]}
         {s with trail := s.trail ++ [.typing b omitted said found covered words]} :=
  (Same.refl s).append rfl
theorem Same.actions (h : Same s t) (c : ViewOn V) : actions c s = actions c t := by
  simp [LifecycleClick.actions,menu,h.offers,settled,canFill,waitingNeed,assumed,met,
    beats,h.prior,h.current,h.mission]
theorem Same.choose (h : Same s t) (c : ViewOn V) : choose c s = choose c t := by
  have score (m : Finset Action) : scoreOn s m = scoreOn t m := by
    funext a
    unfold scoreOn trialOn LifecycleClick.forecast
    simp only [h.prior]
  have d : delivered s = delivered t := by simp [delivered,settled,h.mission]
  have same (m n : Finset Action) (e : m = n) (a : ∃ x, ∀ y, scoreOn s m x ≤ scoreOn s m y)
      (b : ∃ x, ∀ y, scoreOn t n x ≤ scoreOn t n y) :
      decision (delivered s) m (scoreOn s m) a = decision (delivered t) n (scoreOn t n) b := by
    subst n
    simp only [d,score]
  exact same _ _ (h.actions c) _ _
open LifecycleSplit.Refuted
theorem Same.failed (h : Same s t) (i : String) : failedAttempt s i = failedAttempt t i := by
  have eq (xs : List (EntryOn V)) : failedAttempt {s with trail := xs.map clean} i = failedAttempt {s with trail := xs} i := by
    simp only [failedAttempt,List.getLast?_map]
    cases xs.getLast? with
    | none => rfl
    | some e => cases e <;> rfl
  unfold failedAttempt
  have p := eq s.trail
  rw [h.trail] at p
  exact p.symm.trans (eq t.trail)
theorem Same.used (h : Same s t) (o : HoleObservation) : usedReading s o ↔ usedReading t o := by
  have eq (u : SavedOn V) : usedReading {u with trail := u.trail.map clean} o ↔ usedReading u o := by
    simp only [usedReading,List.mem_map]
    constructor
    · rintro (⟨n,⟨e,he,eq⟩,a,b⟩|r|r|⟨q,b,n,ids,a,f,⟨e,he,eq⟩,x,y⟩)
      · cases e <;> simp [clean] at eq
        subst n
        exact Or.inl ⟨_,he,a,b⟩
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inl r))
      · cases e <;> simp [clean] at eq
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
        exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,_,_,he,x,y⟩))
    · rintro (⟨n,he,a,b⟩|r|r|⟨q,b,n,ids,a,f,he,x,y⟩)
      · exact Or.inl ⟨_,⟨_,he,rfl⟩,a,b⟩
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inl r))
      · exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,_,_,⟨_,he,rfl⟩,x,y⟩))
  rw [← eq s,← eq t]
  simp only [usedReading,repeatedRevision,h.trail,h.splits]
theorem Same.history (h : Same s t) (r : LifecycleHoleRows.Row) :
    lastPass s r = lastPass t r ∧ previousNeeds s r = previousNeeds t r := by
  have read (u : SavedOn V) : lastPass {u with trail := u.trail.map clean} r = lastPass u r ∧
      previousNeeds {u with trail := u.trail.map clean} r = previousNeeds u r := by
    simp only [lastPass,previousNeeds,← List.map_reverse,List.findSome?_map,List.takeWhile_map,List.flatMap_map]
    constructor
    · congr 1; funext e; cases e <;> rfl
    · congr 1
      · funext e; cases e <;> rfl
      · congr 1; funext e; cases e <;> rfl
  have a := read s
  rw [h.trail] at a
  exact ⟨a.1.symm.trans (read t).1,a.2.symm.trans (read t).2⟩
set_option maxHeartbeats 1600000 in
theorem Same.recorded (h : Same s t) (i : String) (index : ℕ) (o : HoleObservation) (k : CostBucket) :
    Same (recorded s i index (level o k)) (recorded t i index o) := by
  have check (e : SplitEntry V) : refusal s e (level o k) = refusal t e o := by
    have used : usedReading s (level o k) ↔ usedReading t o := by
      rw [h.used]
      simp only [usedReading,repeatedRevision,level]
    simp only [refusal,used]
    simp only [standing,openPart,absent,settled,JudgeIndependent,level,h.splits,h.mission]
    split_ifs <;> rfl
  have old (r : LifecycleHoleRows.Row) : lastPass s r = lastPass t r := (h.history r).1
  have deps (r : LifecycleHoleRows.Row) : previousNeeds s r = previousNeeds t r := (h.history r).2
  have lowerEq (p : Proposal V) : lower s p = lower t p := by simp [lower,standing,below,absent,h.splits,h.mission]
  have goneEq (p : Proposal V) : gone s p = gone t p := by
    funext j
    simp only [gone,leaves,lostNeed,depends,relied,missingFrom,credit,supports,supplies,
      Refuted.current,redirect,division,lowerEq,basis,beforeSplit,old,deps,h.mission,h.splits]
  have change (p : Proposal V) : revise s p = revise t p := by
    funext r
    simp only [revise,removedName,goneEq,redirect,division,lowerEq,basis,beforeSplit,old,h.splits]
    split_ifs <;> simp
  have parentEq (p : Proposal V) : parentBack s p = parentBack t p := by
    have rollEq (es : List (SplitEntry V)) : Same (es.foldr roll s) (es.foldr roll t) := by
      induction es with
      | nil => exact h
      | cons e es ih =>
        rw [List.foldr_cons,List.foldr_cons]
        generalize es.foldr roll s = u at *
        generalize es.foldr roll t = v at *
        simp only [roll,absent,complete,settled,ih.mission,belief,storedPrior]
        split_ifs
        · exact ih.restored _
        · exact ⟨rfl,ih.splits,ih.current,ih.trail⟩
        · exact ih
    have b : belief ((lower s p).foldr roll s) p = belief ((lower t p).foldr roll t) p := by
      rw [lowerEq]; simp only [belief,storedPrior,(rollEq _).mission]
    simp only [parentBack,b,h.needs]
  have div (p : Proposal V) : division s p = division t p := by simp only [division,lowerEq]
  have keep (p : Proposal V) : retained s p = retained t p := by funext r; simp only [retained,div,goneEq]
  have before (p : Proposal V) : beforeSplit s p = beforeSplit t p := by funext r; simp only [beforeSplit,old]
  have drop (p : Proposal V) : removedName s p = removedName t p := by funext r; simp only [removedName,div,goneEq]
  have rem (p : Proposal V) : causes s p = causes t p := by
    funext r
    simp only [causes,missingFrom,credit,supports,supplies,Refuted.current,redirect,relied,
      division,lowerEq,basis,beforeSplit,old,deps,goneEq,h.mission,h.splits]
  unfold LifecycleSplit.Refuted.recorded
  simp only [level,h.splits]
  split
  · exact h.append rfl
  split
  · exact h.append rfl
  · rename_i e _
    cases hr : refusal t e o <;> simp only [retire,write,show refusal s e {o with cost := k} = refusal t e o from check e,hr]
    all_goals simp only [mark,returned,change,parentEq,keep,drop,rem,div,before,lowerEq,goneEq,h.mission,h.splits]
    all_goals constructor <;> simp [clean,level,h.current,h.trail]
theorem withReading (c : ViewOn V) (s : SavedOn V) (i q : String) (o reading : HoleObservation)
    (ids : List String) (r : Option FillReview) (index : ℕ) (k l m : CostBucket) :
    Same (apply c s (.attemptFill i) (.withReading (.fill q (level o k) ids (reviewAt r l)) index (level reading m)))
      (apply c s (.attemptFill i) (.withReading (.fill q o ids r) index reading)) := by
  rw [apply.eq_12,apply.eq_12]
  have h := fill c s i q o ids r k l
  rw [h.failed]
  split
  · exact h.recorded i index reading m
  · exact h
theorem reportReading (c : ViewOn V) (s : SavedOn V) (i row q w why receipt : String)
    (ids : List String) (index : ℕ) (o : HoleObservation) (k : CostBucket) :
    Same (apply c s (.attemptFill i) (.withReading (.notDone row q w why receipt ids) index (level o k)))
      (apply c s (.attemptFill i) (.withReading (.notDone row q w why receipt ids) index o)) := by
  rw [apply.eq_13,apply.eq_13]
  split
  · exact (Same.refl _).recorded i index o k
  · exact Same.refl _
theorem splitLabels (p : Proposal V) (a : LifecycleSplit.Part V) (i q : String) (o : HoleObservation) (k : CostBucket) :
    (observedBy p i (level o k) ↔ observedBy p i o) ∧
    ({a with feasibility := some (level o k)} : LifecycleSplit.Part V).posterior = ({a with feasibility := some o} : LifecycleSplit.Part V).posterior ∧
    child p {a with built := some (q,level o k)} = child p {a with built := some (q,o)} :=
  ⟨Iff.rfl,rfl,rfl⟩

section SplitCosts
variable (f b : LifecycleSplit.Part V → CostBucket)
def labelPart (a : LifecycleSplit.Part V) :=
  {a with
    feasibility := a.feasibility.map (level · (f a))
    built := a.built.map fun (x : HoleStatement × HoleObservation) => (x.1,level x.2 (b a))}
def labels (p : Proposal V) := {p with parts := p.parts.map (labelPart f b)}
omit [Fintype V] [DecidableEq V] in
theorem builtOK (a : LifecycleSplit.Part V) : BuiltOK (labelPart f b a) ↔ BuiltOK a := by
  obtain ⟨i,q,r,g,h,v,feas,built,ns⟩ := a
  cases feas <;> cases built <;> simp [BuiltOK,labelPart,level,JudgeIndependent] <;> grind
theorem products (p : Proposal V) :
    before (labels f b p) = before p ∧ after (labels f b p) = after p := by
  have post : LifecycleSplit.Part.posterior ∘ labelPart f b = LifecycleSplit.Part.posterior := by
    funext a
    cases h : a.feasibility <;> simp [labelPart,LifecycleSplit.Part.posterior,h,level]
  simp only [before,after,labels,List.map_map,post]
  exact ⟨rfl,rfl⟩
theorem approval (p : Proposal V) : approved (labels f b p) ↔ approved p := by
  simp [approved,labels,voteOK,observedBy,patternName,labelPart,Option.map_eq_some_iff,level,JudgeIndependent]
theorem valid (l : Ledger V) (p : Proposal V) (rule : Prop) :
    Valid l (labels f b p) rule ↔ Valid l p rule := by
  have fit : Fitted l (labels f b p) ↔ Fitted l p := by simp [Fitted,labels]; rfl
  have last (nodup : (p.parts.map LifecycleSplit.Part.id).Nodup) (a : LifecycleSplit.Part V)
      (h : a ∈ p.parts) :
      (p.parts.map (labelPart f b)).getLast? = some (labelPart f b a) ↔ p.parts.getLast? = some a := by
    simp only [List.getLast?_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨x,hx,e⟩
      have mem : x ∈ p.parts := by obtain ⟨ys,hy⟩ := List.getLast?_eq_some_iff.mp hx; simp [hy]
      have eq := congrArg LifecycleSplit.Part.id e
      exact (List.inj_on_of_nodup_map nodup mem h (show x.id = a.id from eq)) ▸ hx
    · exact fun e => ⟨a,e,rfl⟩
  constructor <;> intro h <;>
    refine ⟨h.available,h.typed,?_,h.assembly,h.proposer,h.unique,?_,?_,?_,?_,?_,?_,?_,?_,h.parentNotSelf,?_,h.names⟩
  all_goals first
    | exact h.prior.trans (congrArg some (products f b p).1)
    | exact h.prior.trans (congrArg some (products f b p).1.symm)
    | exact fit.mp h.fitted
    | exact fit.mpr h.fitted
    | simpa [labels] using! h.size
    | simpa [labels,List.map_map] using! h.ids
    | simpa [labels,List.map_map] using! h.distinct
    | simpa [labels] using! h.covers
    | simpa [labels,before,List.map_map] using! h.allocation
    | simpa [labels,List.map_map,labelPart] using! h.earlier
    | exact fun a ha => (builtOK f b a).mp (h.built _ (List.mem_map_of_mem ha))
    | simp only [labels,List.forall_mem_map]
      exact fun a ha => (builtOK f b a).mpr (h.built a ha)
    | intro a ha
      have ids : (p.parts.map LifecycleSplit.Part.id).Nodup := by simpa [labels,List.map_map] using! h.ids
      simpa only [labels,last ids a ha] using! h.parts _ (List.mem_map_of_mem (f := labelPart f b) ha)
    | simp only [labels,List.forall_mem_map]
      intro a ha
      simpa only [last h.ids a ha] using! h.parts a ha
theorem acceptance (l : Ledger V) (p : Proposal V) (n : ℕ) :
    accepts l (labels f b p) n ↔ accepts l p n := by
  have facts : partFactsOf (labels f b p) = partFactsOf p := by
    ext x; simp [partFactsOf,labels,Finset.mem_biUnion,labelPart]
  have names : namesOK l.saved (labels f b p) n ↔ namesOK l.saved p n := by
    simp only [namesOK,inheritedNames,newNames,facts]
    simp only [labels,List.forall_mem_map]; rfl
  simp only [accepts,valid f b,approval f b,(products f b p).1,(products f b p).2]
  exact and_congr (⟨fun h => {h with names := names.mp h.names},fun h => {h with names := names.mpr h.names}⟩) Iff.rfl
/-- A matching draft stays matched exactly when the two copies of each
built observation carry the same level. Feasibility is erased by draft. -/
theorem draftTest (p : Proposal V) (k : LifecycleSplit.Part V → CostBucket) :
    (labels f b p).draft = labels f k p.draft ↔
      ∀ a ∈ p.parts, a.built.isSome → b a = k {a with vote := none, feasibility := none} := by
  simp only [Proposal.draft,labels,List.map_map]
  simp only [Proposal.mk.injEq, true_and, and_true, List.map_inj_left]
  refine forall_congr' fun a => imp_congr_right fun _ => ?_
  cases h : a.built <;> simp [labelPart,h,level]
theorem wrongDraft (c : ViewOn V) (s : SavedOn V) (id name : String) (p : Proposal V)
    (ready : ∃ r, r.hole.id = id ∧ canAsk c s r)
    (only : ∀ d ∈ pending c s id, d.name = name → d = p.draft)
    (found : p.draft ∈ pending c s id) (named : p.name = name)
    (diff : ∃ a ∈ p.parts, ∃ q o, a.built = some (q,o) ∧ b a ≠ o.cost) :
    reviewReply c s id name (labels f b p) =
      {s with trail := s.trail ++ [.rejected (.splitBy id name) .wrongDraft (.review (labels f b p))]} := by
  have no : ¬ ∃ d ∈ pending c s id, d.name = name ∧ (labels f b p).draft = d := by
    rintro ⟨d,hd,hn,h⟩
    obtain ⟨a,ha,q,o,hb,ne⟩ := diff
    have parts := congrArg Proposal.parts (h.trans (only d hd hn))
    simp only [Proposal.draft,labels,List.map_map,List.map_inj_left] at parts
    have obs : level o (b a) = o := by simpa [labelPart,hb,level] using parts a ha
    exact ne (congrArg HoleObservation.cost obs)
  rw [reviewReply,if_neg (not_or.mpr ⟨not_not.mpr ready,not_not.mpr ⟨_,found,named⟩⟩),if_pos no]
theorem afterSplit (l : Ledger V) (p : Proposal V) (n : ℕ) (ok : accepts l p n) :
    let x := (split l (labels f b p) n).saved
    let y := (split l p n).saved
    x.mission = y.mission ∧ prior x = prior y ∧
      (∀ c, actions c x = actions c y) ∧ ∀ m a, holeScore x m a = holeScore y m a := by
  let q := labels f b p
  let new (d : Proposal V) : SplitEntry V := ⟨{l.saved with current := none},d,true,
    if d.review.isSome then d.parts.map LifecycleSplit.Part.posterior else d.parts.map LifecycleSplit.Part.share,false⟩
  have fresh (e : SplitEntry V) (he : e ∈ l.splits) (d : Proposal V)
      (ids : d.parts.map LifecycleSplit.Part.id = p.parts.map LifecycleSplit.Part.id) : new d ≠ e := by
    intro eq
    obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (show 0 < p.parts.length from by have := ok.1.size; omega)
    apply (ok.1.parts a ha).2.1
    have mem : a.id ∈ d.parts.map LifecycleSplit.Part.id := ids.symm ▸ List.mem_map_of_mem ha
    rw [← eq] at he
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,he,List.mem_cons_of_mem _ mem⟩)
  have routeEq : route q = route p := by funext r; simp only [route,q,labels,List.map_map]; rfl
  have start : (install l.saved q).mission = (install l.saved p).mission := by
    have repl : replace q = replace p := by
      funext r
      simp only [replace,routeEq]; simp only [q,labels,List.map_map]
      split
      · congr 1; funext a; cases h : a.built <;> cases g : a.feasibility <;>
          simp [child,labelPart,h,g,LifecycleSplit.Part.posterior,level]
      · rfl
    have gs : goals q l.saved = goals p l.saved := by
      funext i; simp only [goals,q,labels,List.find?_map,Option.map_map]; rfl
    simp only [install,repl,gs]
  have backEq (u v : SavedOn V) (m : u.mission = v.mission)
      (a : u.splits = l.splits ++ [new q]) (d : v.splits = l.splits ++ [new p]) (r : LifecycleHoleRows.Row) :
      LifecycleSplit.returnNeeds u r = LifecycleSplit.returnNeeds v r := by
    have back : turnBack u = turnBack v := by funext e y; simp only [turnBack,m]
    have skipNew (s : SavedOn V) (z : Proposal V) (y : LifecycleHoleRows.Row) :
        turnBack s (new z) y = y := by simp [turnBack,new]
    simp only [LifecycleSplit.returnNeeds,back,m,a,d,absent,List.foldr_append,List.foldr_cons,List.foldr_nil,skipNew,
      List.foldl_append,List.foldl_cons,List.foldl_nil,List.reverse_append,
      List.reverse_singleton,List.singleton_append,List.find?_cons]
    have fold {F G : LifecycleHoleRows.Row → SplitEntry V → LifecycleHoleRows.Row}
        (xs : List (SplitEntry V)) (h : ∀ e ∈ xs, ∀ z, F z e = G z e) (z : LifecycleHoleRows.Row) :
        xs.foldl F z = xs.foldl G z := by
      induction xs generalizing z with
      | nil => rfl
      | cons e xs ih => rw [List.foldl_cons,List.foldl_cons,h e (by simp)]; exact ih (fun i hi => h i (by simp [hi])) _
    have live (z : Proposal V) : (new z).active = true := rfl
    simp only [live,show ∀ z, (new z).proposal = z from fun _ => rfl,routeEq,beq_self_eq_true,Bool.true_and]
    simp only [show q.parent = p.parent from rfl]
    split_ifs <;> try rfl
    all_goals first | apply congrArg (route p) | skip
    all_goals apply fold; intro e he z; split <;> simp [fresh e he p rfl,fresh e he q List.map_map]
  let run (d : Proposal V) (es : List (SplitEntry V)) :=
    es.foldr (fun e t => if e.active then restoreRows t e.proposal else t)
      {install l.saved d with splits := l.splits ++ [new d]}
  have step (u v : SavedOn V) (m : u.mission = v.mission)
      (a : u.splits = l.splits ++ [new q]) (d : v.splits = l.splits ++ [new p]) (z : Proposal V) :
      (restoreRows u z).mission = (restoreRows v z).mission := by
    have j : joined u z = joined v z := by funext r; simp [joined,canRejoin,m]
    simp only [restoreRows,complete,absent,settled,m,parentNow,belief,storedPrior,backEq u v m a d,j]
    split <;> first | exact m | rfl
  have equal (es : List (SplitEntry V)) :
      let x := run q (es ++ [new q]); let y := run p (es ++ [new p])
      x.splits = l.splits ++ [new q] ∧ y.splits = l.splits ++ [new p] ∧ Same {x with splits := y.splits} y := by
    induction es with
    | nil =>
      simp only [run,List.nil_append,List.foldr_cons,List.foldr_nil,show ∀ z, (new z).active = true from fun _ => rfl,if_true]
      let u := {install l.saved q with splits := l.splits ++ [new q]}
      let v := {install l.saved p with splits := l.splits ++ [new p]}
      have same := step u v start rfl rfl p
      have m : (restoreRows u q).mission = (restoreRows u p).mission := by
        have j : joined u q = joined u p := by
          funext r; simp only [joined,canRejoin,back,q,labels,List.map_map]; rfl
        simp only [restoreRows,complete,absent,parentNow,belief,j]
        simp only [q,labels,List.map_map,List.forall_mem_map]
        rfl
      refine ⟨?_,?_,m.trans same,rfl,?_,?_⟩
      all_goals unfold restoreRows; split_ifs <;> rfl
    | cons e es ih =>
      simp only [run,List.cons_append,List.foldr_cons]
      split
      · refine ⟨?_,?_,step (run q (es ++ [new q])) _ ih.2.2.mission ih.1 ih.2.1 _,rfl,?_,?_⟩
        all_goals unfold restoreRows; split_ifs <;> first | exact ih.1 | exact ih.2.1 | exact ih.2.2.current | exact ih.2.2.trail
      · exact ih
  dsimp only
  rw [split,split,if_pos ((acceptance f b l p n).mpr ok),if_pos ok,decide_eq_true ((acceptance f b l p n).mpr ok),decide_eq_true ok]
  have h := (equal l.splits).2.2
  exact ⟨h.mission,h.prior,h.actions,h.score⟩
end SplitCosts

open WholeClick LifecycleCostLearning
/-- At the same step the frame sees the starting state, view and action.
Carry that receipt once, including a cut or an absent frame. -/
theorem stepCost (c : ViewOn V) (s : SavedOn V) (i : String) (v w : ReplyOn V)
    (f : Option (Frame V)) (tab : Table) (ps : Supply V) (p : List (Option Action)) (b : List Action)
    (pick : plan s c ps = .act (.attemptFill i) p b) :
    let x := drive v 1 s c ps f tab
    let y := drive w 1 s c ps f tab
    x.receipts = y.receipts ∧ x.costs tab = y.costs tab := by
  dsimp only
  rw [driveStepDefault,driveStepDefault,pick]
  cases f with
  | none => exact ⟨rfl,rfl⟩
  | some frame =>
    simp only [TraceOn.costs]
    split <;> exact ⟨rfl,rfl⟩
namespace Example
open WholeClick.Example (x q v₀ v₁ freshFit typeFitAtFor attemptFitAtFor)
open WholeClickDelivered.Example (first4 raw4 preChoice waiting freshAt)
open WholeClickDelivered.Example.Measured (label two beforeFit beforeAttempt)
def answerAt (k : CostBucket) : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => .fill q (level (evidence .passingWitness) k)
def trace (k : CostBucket) (m : Measurement) :=
  drive (answerAt k) 4 (resume x none) (seen x) [] (some (label "a" m)) initial
theorem realClick (k : CostBucket) (m : Measurement) :
    WholeClickDelivered.click {first4 with frame := some (label "a" m)} (answerAt k) =
      .work (SelectionRunRecord.run raw4) "a" (.act (.fitRow "initial") [] []) (trace k m) := by
  let i := {first4 with frame := some (label "a" m)}
  have rawEq : (WholeClickDelivered.ready i).raw = raw4 := by
    simp [WholeClickDelivered.ready,WholeClickDelivered.readyOn,WholeClick.ClickInputOn.fed,i,first4,WholeClick.Example.i₁,
      WholeClick.Example.input3,WholeClickDelivered.feed_noneOn,raw4,WholeClick.Example.raw]
  have atOne : WholeClick.lookup (WholeClickDelivered.ready i) 1 = some SelectionMissionField.Example.a := by
    simp [WholeClick.lookup,WholeClickDelivered.ready,WholeClickDelivered.readyFed,
      show (WholeClickDelivered.readyOn i).raw = raw4 from rawEq,waiting]
    rfl
  have h := freshAt i _ (answerAt k) rfl (by rw [rawEq]; exact preChoice) atOne (by decide) rfl rfl rfl rfl rfl
  rw [rawEq] at h
  exact h
set_option maxHeartbeats 800000 in
theorem sample (m : Measurement) :
    let a := trace .low m
    let b := trace .high m
    a.last.mission = b.last.mission ∧ a.receipts = b.receipts ∧
    a.costs initial = b.costs initial ∧
    (a.costs initial).counts = (LifecycleCostLearning.update (two initial "a") ⟨"a/attempt",.attemptFill,m⟩).counts := by
  dsimp only [trace]
  let b₁ := beforeFit LifecyclePreferenceTable.initial "a"
  let b₂ := beforeAttempt LifecyclePreferenceTable.initial "a"
  let t₁ := LifecycleCostLearning.update initial ⟨"a" ++ "/fit",.fitRow,.whole .low⟩
  let u := afterReceipt (fitted x q) t₁ b₁
  let s := afterReceipt (first x q) (two initial "a") b₂
  have eq := fill (seen x) s "initial" q (evidence .passingWitness) [] none .high .low
  have ready : plan s (seen x) [pattern x] = .act (.attemptFill "initial") [] [] :=
    attemptFitAtFor x _ _ (by simp [LifecyclePreferenceTable.project,b₂,beforeAttempt,beforeFit,
      LifecyclePreferenceTable.observe,LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,Receipt.level]) rfl
  let c := seen x
  let f := label "a" m
  let p := [pattern x]
  let r₁ : Receipt := ⟨"a" ++ "/fit",.fitRow,.whole .low⟩
  let r₂ : Receipt := ⟨"a" ++ "/type",.typeHole,.whole .low⟩
  let m₁ : Move := {step (resume x none) c (.fitRow "initial") v₀ with receipt := some r₁}
  let m₂ : Move := {step u c (.typeHole "initial" (key (pattern x))) v₁ with receipt := some r₂}
  let v := answerAt
  have fit (k : CostBucket) : drive (v k) 4 (resume x none) c [] (some f) initial =
      let w := drive (v k) 3 u c p (some f) t₁ b₁
      {w with moves := m₁ :: w.moves, ending := w.ending.advance} := by
    rw [WholeClickDelivered.Example.Measured.oneMeasured _ _ _ _ _ _ _ _ _ r₁ freshFit rfl rfl]
    dsimp only
    rw [show v k (resume x none) c (.fitRow "initial") = v₀ from rfl]
    let w := drive (v k) 3 (afterReceipt m₁.after t₁ (m₁.learn LifecyclePreferenceTable.initial))
      c p (some f) t₁ (m₁.learn LifecyclePreferenceTable.initial)
    change {w with moves := m₁ :: w.moves, ending := w.ending.advance} = _
    unfold w
    rw [show m₁.after = fitted x q from WholeClick.Example.firstSteps.1,show m₁.learn LifecyclePreferenceTable.initial = b₁ from rfl]
  have typed : m₂.after = {first x q with current := u.current} :=
    WholeClick.Example.Measured.typeStepFor x u.current
  have type (k : CostBucket) : drive (v k) 3 u c p (some f) t₁ b₁ =
      let w := drive (v k) 2 s c p (some f) (two initial "a") b₂
      {w with moves := m₂ :: w.moves, ending := w.ending.advance} := by
    rw [WholeClickDelivered.Example.Measured.oneMeasured _ _ _ _ _ _ _ _ _ r₂
      (show plan u c p = _ from typeFitAtFor x _) rfl rfl]
    dsimp only
    rw [show v k u c (.typeHole "initial" (key (pattern x))) = v₁ from rfl]
    let w := drive (v k) 2 (afterReceipt m₂.after (two initial "a") (m₂.learn b₁))
      c p (some f) (two initial "a") (m₂.learn b₁)
    change {w with moves := m₂ :: w.moves, ending := w.ending.advance} = _
    unfold w
    rw [typed,show m₂.learn b₁ = b₂ from rfl]
    rfl
  rw [fit .low,fit .high]
  dsimp only
  rw [type .low,type .high]
  dsimp only
  let a := Action.attemptFill "initial"
  let r : Receipt := ⟨"a" ++ "/attempt",.attemptFill,m⟩
  let m₃ (j : CostBucket) : Move := {step s c a (.fill q (level (evidence .passingWitness) j)) with receipt := some r}
  let final (j : CostBucket) := afterReceipt (m₃ j).after (LifecycleCostLearning.update (two initial "a") r) ((m₃ j).learn b₂)
  have last (j : CostBucket) : drive (v j) 2 s c p (some f) (two initial "a") b₂ =
      ⟨[m₃ j],if r.level.isNone then (m₃ j).after else final j,c,
        (match m with | .whole _ => .delivered | _ => .unmeasured m),some .noList,p,none,none,false⟩ := by
    rw [driveStepDefault,ready]
    dsimp only
    rw [show measure (some f) s c a = some r from rfl]
    cases m <;> simp only [r,Option.any_some,Option.elim_some,Receipt.level,Option.isNone_some,Option.isNone_none,
      Bool.false_eq_true,if_false,if_true]
    case whole k =>
      have done (j : CostBucket) (n : LifecyclePreferenceTable.Readout) :
          plan {(step s (seen x) (.attemptFill "initial")
            (.fill q (level (evidence .passingWitness) j))).after with current := some n} (seen x) [pattern x] = .heldAlready := by
        apply SituatedMove.held
        have h := fill (seen x) s "initial" q (evidence .passingWitness) [] none j .low
        have good := (run_two x q).2.2.2.2.2.2
        have pass : (apply (seen x) s (.attemptFill "initial") (.fill q (evidence .passingWitness))).mission =
            (second x q).mission := by
          unfold s afterReceipt
          rw [(run_two x q).2.1,(run_two x q).2.2.2.2.2.1]
          simp [apply,prior,state,LifecycleStart.row,canFill,LifecycleHoleRows.Available,
            writeFill,evidence,JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
            LifecycleClick.update,repeatedRevision,seenFill]
          norm_num [LifecycleTurn.Examples.instrument,LifecyclePreferenceTable.project]
        have same : (apply (seen x) s (.attemptFill "initial") (.fill q (level (evidence .passingWitness) j))).mission = (second x q).mission := h.mission.trans pass
        simp [step,SituatedMove.step,delivered,settled,show (apply (seen x) s (.attemptFill "initial") (.fill q (level (evidence .passingWitness) j))).mission = (second x q).mission from same] at good ⊢
        exact good
      let w := drive (v j) 1 (final j) c p (some f) (LifecycleCostLearning.update (two initial "a") r) ((m₃ j).learn b₂)
      change {w with moves := m₃ j :: w.moves, ending := w.ending.advance} = _
      unfold w
      rw [driveStepDefault,show plan (final j) c p = .heldAlready from done j _]
      rfl
    all_goals rfl
  rw [last .low,last .high]
  cases m <;> exact ⟨eq.mission.symm,rfl,rfl,rfl⟩

theorem high : ((trace .low (.whole .high)).costs initial).counts.conc .high .attemptFill =
    seed.conc .high .attemptFill + 1 := by
  rw [(sample _).2.2.2]
  simp [WholeClickDelivered.Example.Measured.two,carry,initial,LifecycleCostLearning.update,LifecycleCostLearning.add]
theorem unknown (jobs : List String) : ((trace .low (.unknown jobs)).costs initial).counts =
    (two initial "a").counts := (sample _).2.2.2

end Example
end
end DarkTower.WarMachine.LifecycleFillCostLabel
