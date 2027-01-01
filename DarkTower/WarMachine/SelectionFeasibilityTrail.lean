import DarkTower.WarMachine.SelectionFeasibilityCore
import DarkTower.WarMachine.LifecycleClick

/-!
The mission's own trail is read in order. A fill is keyed by row, statement and work
revision, a worker report by row, worker and receipt. The first occurrence
counts. A reused key loses later evidence, including a conflicting value.
There is no reset on retyping, no reading from the split ledger alone and
no reading for a rejected reply. A failed part confined to that ledger
has no effect here.

A return without a saved attempt result counts once, even after fits or
accepted or refused typings. A return after any fill or worker report
adds nothing. A length ending contributes one mismatch unless the same
click typed a row, accepted a split, saved an attempt result or left new usable work for the first time in a row. A missing pattern contributes
nothing.
-/
namespace DarkTower.WarMachine.SelectionFeasibility
open LifecycleClick (SavedOn EntryOn)
open LifecycleTurn (ObservationValue)
open DarkTower.AIF.SlowUpdate CascadeEFE SelectionLumped
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

inductive Attempt where
  | fill (row statement revision : String)
  | report (row worker receipt : String)
  deriving DecidableEq

def observation : EntryOn V → Option (Option Attempt × ObservationValue)
  | .naming _ => none
  | .skim n => n.observed.head?.map fun v => (none,v)
  | .fill q o .. => some (some (.fill o.holeId q o.artifactRevision),o.value)
  | .notDone id _ worker _ receipt .. => some (some (.report id worker receipt),.recordedMismatch)
  | .returned _ false => some (none,.recordedMismatch)
  | .lengthReached _ false false left prev =>
    if LifecycleClick.oneLengthGrace left prev then none else some (none,.recordedMismatch)
  | _ => none

/-- A positive answer resets earlier failures, including failed returns and
length endings. Keep passes and keep the original deduplication keys. -/
def reset : EntryOn V → Bool
  | .operatorAnswer _ _ _ true _ => true
  | _ => false

def keep (es : List (EntryOn V)) (v : ObservationValue) (rest : List ObservationValue) :=
  if es.any reset && v == .recordedMismatch then rest else v :: rest

def scan (seen : List Attempt) : List (EntryOn V) → List ObservationValue
  | [] => []
  | e :: es => match observation e with
    | none => scan seen es
    | some (none,v) => keep es v (scan seen es)
    | some (some k,v) => if k ∈ seen then scan seen es else keep es v (scan (k :: seen) es)

def readings (s : SavedOn V) := scan [] s.trail
def read (s : SavedOn V) := belief (readings s)

def fromSave (s : Option (SavedOn V)) : SelectionLumped.Chance :=
  let b := belief (s.elim [] readings)
  ⟨chance b,(bounds b).1,(bounds b).2⟩

theorem noSave : (fromSave (V := V) none).val = 2/3 := initial

theorem silent (es : List (EntryOn V)) (h : ∀ e ∈ es, observation e = none)
    (seen : List Attempt) : scan seen es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [scan,h e (by simp)]
    exact ih (fun x hx => h x (by simp [hx]))

theorem empty (s : SavedOn V) (h : ∀ e ∈ s.trail, observation e = none) :
    readings s = [] ∧ chance (read s) = 2/3 := by
  have eq := silent s.trail h []
  exact ⟨eq,by rw [read,readings,eq,initial]⟩

theorem lengthScan (es : List (EntryOn V)) (seen : List Attempt) (n : ℕ) (typed held : Bool)
    (left : List LifecycleClick.LengthWork := []) (prev : Bool := false) :
    scan seen (es ++ [EntryOn.lengthReached n typed held left prev]) =
      scan seen es ++ if typed || held || LifecycleClick.oneLengthGrace left prev then [] else [.recordedMismatch] := by
  induction es generalizing seen with
  | nil => cases typed <;> cases held <;> cases h : LifecycleClick.oneLengthGrace left prev <;>
    simp [scan,observation,keep,h]
  | cons e es ih =>
    rw [List.cons_append,scan,scan]
    have quiet : (es ++ [EntryOn.lengthReached n typed held left prev]).any reset = es.any reset := by simp [reset]
    split
    · exact ih _
    · simp only [keep,quiet,ih]; split <;> rfl
    · split
      · exact ih _
      · simp only [keep,quiet,ih]; split <;> rfl

theorem lengthReading (s : SavedOn V) (n : ℕ) (typed held : Bool)
    (left : List LifecycleClick.LengthWork := []) (prev : Bool := false) :
    readings (LifecycleClick.appendPassive s (.lengthReached n typed held left prev)) =
      readings s ++ if typed || held || LifecycleClick.oneLengthGrace left prev then [] else [.recordedMismatch] :=
  lengthScan s.trail [] n typed held left prev

theorem returnScan (es : List (EntryOn V)) (seen : List Attempt) (ds : LifecycleClick.ReturnReasons)
    (held : Bool) : scan seen (es ++ [EntryOn.returned ds held]) =
      scan seen es ++ if held then [] else [.recordedMismatch] := by
  induction es generalizing seen with
  | nil => cases held <;> rfl
  | cons e es ih =>
    rw [List.cons_append,scan,scan]
    have quiet : (es ++ [EntryOn.returned ds held]).any reset = es.any reset := by simp [reset]
    split
    · exact ih _
    · simp only [keep,quiet,ih]; split <;> rfl
    · split
      · exact ih _
      · simp only [keep,quiet,ih]; split <;> rfl

theorem returned (s : SavedOn V) (ds : LifecycleClick.ReturnReasons) (held : Bool) :
    readings (LifecycleClick.appendReturn s ds held) =
      readings s ++ if held then [] else [.recordedMismatch] :=
  returnScan s.trail [] ds held

theorem repeatScan (es : List (EntryOn V)) (seen : List Attempt) (e : EntryOn V) (k : Attempt)
    (v : ObservationValue) (h : observation e = some (some k,v)) (old : k ∈ seen) :
    scan seen (es ++ [e]) = scan seen es := by
  have quiet : reset e = false := by cases e <;> simp [observation,reset] at h ⊢
  induction es generalizing seen with
  | nil => simp [scan,h,old]
  | cons a es ih =>
    rw [List.cons_append,scan,scan]
    split
    · exact ih _ old
    · simp [keep,quiet,ih _ old]
    · split
      · exact ih _ old
      · simp [keep,quiet,ih _ (List.mem_cons_of_mem _ old)]

theorem duplicate (s : SavedOn V) (e f : EntryOn V) (es : List (EntryOn V))
    (k : Attempt) (v w : ObservationValue)
    (a : observation e = some (some k,v)) (b : observation f = some (some k,w)) :
    readings {s with trail := e :: (es ++ [f])} = readings {s with trail := e :: es} := by
  have quiet : reset f = false := by cases f <;> simp [observation,reset] at b ⊢
  simp [readings,scan,a,keep,quiet,repeatScan es [k] f k w b (by simp)]

theorem resetScan (es : List (EntryOn V)) (seen : List Attempt) (i : ℕ) (words receipt : String) (ids : List String) :
    scan seen (es ++ [EntryOn.operatorAnswer i words receipt true ids]) =
      (scan seen es).filter (· == .passingWitness) := by
  induction es generalizing seen with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append,scan,scan]
    have yes : (es ++ [EntryOn.operatorAnswer i words receipt true ids]).any reset = true := by simp [reset]
    have filter (v : ObservationValue) (xs : List ObservationValue) :
        keep (es ++ [EntryOn.operatorAnswer i words receipt true ids]) v (xs.filter (· == .passingWitness)) =
          (keep es v xs).filter (· == .passingWitness) := by
      cases v <;> simp only [keep,yes] <;> simp
      split <;> rfl
    split
    · exact ih _
    · rw [ih,filter]
    · split
      · exact ih _
      · rw [ih,filter]

theorem resetReadings (s : SavedOn V) (i : ℕ) (words receipt : String) (ids : List String) :
    readings (LifecycleClick.appendPassive s (.operatorAnswer i words receipt true ids)) =
      (readings s).filter (· == .passingWitness) :=
  resetScan _ _ _ _ _ _

/-- A naming contributes neither an attempt nor a reset. -/
theorem scanNaming (es : List (EntryOn V)) (seen : List Attempt) (a : LifecycleClick.NamingAnswer) :
    scan seen (es ++ [.naming a]) = scan seen es := by
  induction es generalizing seen with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append,scan,scan]
    split <;> simp [ih,keep,reset]

theorem namingReadings (s : SavedOn V) (a : LifecycleClick.NamingAnswer) :
    readings (LifecycleClick.appendPassive s (.naming a)) = readings s :=
  scanNaming s.trail [] a

/-- A skim has no attempt key. Appending it leaves the old scan intact,
including the keys of attempts and the earlier operator resets. -/
theorem scanSkim (es : List (EntryOn V)) (seen : List Attempt) (n : LifecycleClick.SkimNote) :
    scan seen (es ++ [.skim n]) = scan seen es ++ n.observed := by
  induction es generalizing seen with
  | nil =>
    cases h : n.refusal with
    | none => cases a : n.reply.answer <;> simp [scan,observation,LifecycleClick.SkimNote.observed,
        h,a,SelectionSkim.observe,keep]
    | some _ => simp [scan,observation,LifecycleClick.SkimNote.observed,h]
  | cons e es ih =>
    rw [List.cons_append,scan,scan]
    split <;> simp [ih,keep,reset]
    all_goals split_ifs <;> rfl

theorem skimReadings (s : SavedOn V) (n : LifecycleClick.SkimNote) :
    readings (LifecycleClick.appendPassive s (.skim n)) = readings s ++ n.observed :=
  scanSkim s.trail [] n

theorem skimReset (s : SavedOn V) (n : LifecycleClick.SkimNote)
    (i : ℕ) (words receipt : String) (ids : List String) :
    readings (LifecycleClick.appendPassive (LifecycleClick.appendPassive s (.skim n))
      (.operatorAnswer i words receipt true ids)) =
      (readings s ++ n.observed).filter (· == .passingWitness) := by
  rw [resetReadings,skimReadings]


theorem unchangedReadings (s : SavedOn V) (i : ℕ) (words receipt : String) :
    readings (LifecycleClick.answer s i words receipt false) = readings s := by
  rcases LifecycleClick.answerNo s i words receipt with eq|eq
  · rw [eq]
  rw [eq]
  suffices ∀ (es : List (EntryOn V)) (seen : List Attempt),
      scan seen (es ++ [EntryOn.operatorAnswer i words receipt false []]) = scan seen es from this _ _
  intro es seen
  induction es generalizing seen with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append,scan,scan]
    split <;> simp [keep,reset,ih]

theorem answeredReadings (s : SavedOn V) (i : ℕ) (words receipt : String)
    (h : LifecycleClick.answer s i words receipt true ≠ s) :
    readings (LifecycleClick.answer s i words receipt true) =
      (readings s).filter (· == .passingWitness) := by
  unfold LifecycleClick.answer at h ⊢
  split
  · rename_i ok
    rw [if_pos ok] at h
    cases e : LifecycleClick.answerTarget s i with
    | none => rw [e] at h; contradiction
    | some ds => exact resetReadings s _ _ _ _
  · rename_i no
    rw [if_neg no] at h
    contradiction

theorem change (os : List ObservationValue) (o : ObservationValue) :
    chance (belief (o :: os)) =
      let p := chance (belief os)
      let a := channel.mass .part o
      let b := channel.mass .nothing o
      p * a / (p * a + (1-p)*b) := by
  let t := belief os
  have sum := t.sum_one
  simp [states] at sum
  have eq : t.p .nothing = 1 - chance t := by unfold chance; linarith
  have same : channel.mass .all o = channel.mass .part o := rfl
  have den : evid prior.p channel (o :: os) =
      (chance t * channel.mass .part o + (1 - chance t)*channel.mass .nothing o) *
      evid prior.p channel os := by
    rw [← eq]
    unfold chance t
    simp [belief,update,post,evid,states,lik,same]
    have nz := (evidence os).ne'
    unfold evid at nz
    simp [states,lik] at nz
    field_simp
    ring
  dsimp only
  unfold chance
  simp only [belief,update,post,lik,List.map_cons,List.prod_cons,same]
  rw [den]
  unfold chance t
  simp only [belief,update,post,lik]
  have nz := (evidence os).ne'
  field_simp

theorem interior (os : List ObservationValue) : 0 < chance (belief os) ∧ chance (belief os) < 1 := by
  have pos (i : State) : 0 < (belief os).p i := by
    apply div_pos _ (evidence os)
    refine mul_pos (by norm_num [prior]) ?_
    induction os with
    | nil => simp [lik]
    | cons o os ih => exact mul_pos (positive i o) ih
  have sum := (belief os).sum_one
  simp [states] at sum
  unfold chance
  exact ⟨add_pos (pos _) (pos _),by linarith [pos .nothing]⟩

theorem direction (os : List ObservationValue) :
    chance (belief (os ++ [.recordedMismatch])) < chance (belief os) ∧
    chance (belief os) < chance (belief (os ++ [.passingWitness])) := by
  rw [order (List.perm_append_singleton _ _),order (List.perm_append_singleton _ _),change,change]
  have ⟨lo,hi⟩ := interior os
  have h := mul_pos lo (sub_pos.mpr hi)
  simp (disch := decide) [channel,finiteKernel,likelihood,LifecycleTurn.instrumentLikelihood,
    LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
  constructor
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith

theorem noAttempt (s : SavedOn V) (ds : LifecycleClick.ReturnReasons) :
    chance (read (LifecycleClick.appendReturn s ds false)) < chance (read s) := by
  rw [read,returned]
  exact (direction _).1

theorem afterAttempt (s : SavedOn V) (ds : LifecycleClick.ReturnReasons) :
    read (LifecycleClick.appendReturn s ds true) = read s := by
  rw [read,returned]
  simp [read]

open CTauClassPreference CascadeEFE
def focusScore (q : ℝ) :=
  stop + ((2/3)*q * Real.log ((2/3)*q*(3/11)) +
    (2/3)*(1-q) * Real.log ((2/3)*(1-q)*3) +
    (1/3)* Real.log (10/3) - 1/4)

theorem focusValue (q : ℝ) (lo : 0 < q) (hi : q < 1) :
    score preference (2/3) q .focused true 1 = some (.ok (focusScore q)) := by
  rw [admissible,endings]
  have a : 0 < (2/3)*q := by positivity
  have b : 0 < (2/3)*(1-q) := by positivity
  have t : 0 < (22 + nowhere)/3 := by norm_num [nowhere]
  simp (disch := decide) [forecast,mix,predictMass,klTerm,mass,scale,nowhere,SelectionBenefitScore.pref,
    CascadeCoApplyG.classKernel,classPreference,terminalPreference,lo.ne', (sub_pos.mpr hi).ne']
  norm_num
  unfold focusScore stop
  rw [show (2/3)*q / (110/223) = (2/3)*q*(3/11)*((22 + nowhere)/3) by norm_num [nowhere]; ring,
    show (2/3)*(1-q) / (10/223) = (2/3)*(1-q)*3*((22 + nowhere)/3) by norm_num [nowhere]; ring,
    show (223:ℝ)/9 = (10/3)*((22 + nowhere)/3) by norm_num [nowhere],
    Real.log_mul (by positivity) t.ne',Real.log_mul (by positivity) t.ne',Real.log_mul (by norm_num) t.ne']
  ring

theorem focusWins (q : ℝ) (lo : 3/5 ≤ q) (hi : q ≤ 5/7) : focusScore q < stop := by
  have a := Real.log_lt_log (by linarith : 0 < (2/3)*q*(3/11)) (by linarith : (2/3)*q*(3/11) < (2:ℝ)⁻¹)
  have b := Real.log_le_sub_one_of_pos (by linarith : 0 < (2/3)*(1-q)*3)
  have c := Real.log_lt_log (by norm_num : (0:ℝ) < 10/3) (by norm_num : (10:ℝ)/3 < 2^2)
  rw [Real.log_inv] at a
  rw [Real.log_pow] at c
  have x := mul_lt_mul_of_pos_left a (by linarith : 0 < (2/3)*q)
  have y := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ (2/3)*(1-q))
  norm_num at c
  unfold focusScore
  nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr Real.log_two_gt_d9.le)]

end
end DarkTower.WarMachine.SelectionFeasibility
