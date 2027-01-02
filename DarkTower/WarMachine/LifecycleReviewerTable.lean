import DarkTower.WarMachine.PatternUse
import DarkTower.WarMachine.SituatedMissionTrial
import DarkTower.AIF.Forgetting

/-!
One pool over missions and reviewers. A finer table would be keyed by the
named reviewer. The coordinator's provisional strength is ten per state.
The starting instrument is the existing nine in ten. One independently
checked judgment contributes one observation, with no forgetting.

The state is whether the statement is adequate. The later check is fallible.
The original verdict selects a row of counts but never helps estimate the
state for its own update. A known omission remains a contradiction.
This file offers a reader and a comparison, not a change to the click.
-/
namespace DarkTower.WarMachine.LifecycleReviewerTable
open DarkTower.AIF
open DarkTower.AIF.PolicyRollout
open LifecycleHole (TypingVerdict TypingBreadcrumb)
open LifecycleTurn (ObservationValue HoleObservation EvidenceProvenance)
open LifecycleFirstStep.Defaults (provisional)
noncomputable section

abbrev Verdict := TypingVerdict

local instance : Nonempty Verdict := ⟨.adequate⟩
local instance : Fintype Verdict := Fintype.ofEquiv Bool
  ⟨fun x => if x then .adequate else .inadequate, fun u => decide (u = .adequate),
    by intro x; cases x <;> rfl, by intro x; cases x <;> rfl⟩

structure Counts where
  conc : Verdict → Bool → ℚ
  pos : ∀ v b, 0 < conc v b

def Counts.params (c : Counts) : DirichletLearning.DirichletParams Verdict Bool :=
  ⟨fun v b => c.conc v b, fun v b => by exact_mod_cast c.pos v b⟩

def strength : ℚ := 10

def seed : Counts where
  conc v b := strength * (if (v == .adequate) = b then
    provisional.instrument.reliability.probability else 1 - provisional.instrument.reliability.probability)
  pos v b := by
    cases v <;> cases b <;> norm_num [strength, provisional, LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide,
      show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

def law (c : Counts) (b : Bool) (v : Verdict) : ℚ :=
  c.conc v b / (c.conc .adequate b + c.conc .inadequate b)

theorem column (c : Counts) (b : Bool) : law c b .adequate + law c b .inadequate = 1 := by
  rw [law, law, ← add_div, div_self (add_pos (c.pos _ _) (c.pos _ _)).ne']

theorem positive (c : Counts) (b : Bool) (v : Verdict) : 0 < law c b v :=
  div_pos (c.pos _ _) (add_pos (c.pos _ _) (c.pos _ _))

theorem startLaw (b : Bool) (v : Verdict) :
    (law seed b v : ℝ) = SituatedTypingChoice.channel b v := by
  cases b <;> cases v <;> simp only [(SituatedTypingChoice.channelValues _).1,
    (SituatedTypingChoice.channelValues _).2] <;>
    norm_num [law, seed, strength, provisional, LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide,
      show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

/-- Replace only the typing channel. With no question there is still
no verdict, even when both verdicts have positive concentration. -/
def verdictLaw {I J : Type} (c : Counts) (p : CascadeBuild.Partial I J)
    (h : SituatedTypingChoice.Bits I) : SituatedTypingChoice.D → ℝ :=
  match p.last with
  | none => CascadeBuild.noneDueMass
  | some i => CascadeBuild.dueMass (fun v => (law c (h i) v : ℝ))

theorem startVerdict {I J : Type} (p : CascadeBuild.Partial I J)
    (h : SituatedTypingChoice.Bits I) :
    verdictLaw seed p h = SituatedTypingChoice.adequacy p h := by
  simp [verdictLaw, SituatedTypingChoice.adequacy, startLaw]
  rfl

def posterior (c : Counts) (p : ℚ) (v : Verdict) : ℚ :=
  law c true v * p / (law c true v * p + law c false v * (1-p))

theorem startPosterior (p : ℚ) (v : Verdict) :
    posterior seed p v = LifecycleClick.update p v.asObservationValue := by
  cases v <;> norm_num [posterior, law, seed, strength, LifecycleClick.update,
    LifecycleHole.TypingVerdict.asObservationValue, provisional, LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide,
      show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

theorem sameTyping (b : TypingBreadcrumb) (h : b.Valid)
    (instrument : b.observation.evidence.instrument = provisional.instrument) :
    posterior seed b.priorAdequate b.observation.verdict = b.posteriorAdequate := by
  rw [startPosterior]
  apply Rat.cast_injective (α := ℝ)
  rw [LifecycleClick.marginal, h.2.2.1.2.2.2, instrument]

def afterFault (c : Counts) (p : ℚ) (v : Verdict) :=
  LifecycleClick.update (posterior c p v) .recordedMismatch

theorem startFault (p : ℚ) (v : Verdict) :
    afterFault seed p v = LifecycleClick.update
      (LifecycleClick.update p v.asObservationValue) .recordedMismatch := by
  rw [afterFault, startPosterior]

theorem omitted {V : Type} [DecidableEq V] (missing : Finset V) (h : missing.Nonempty) :
    LifecycleClick.typingRead .adequate missing = (.inadequate,true) :=
  LifecycleClick.contradictionRead missing h

/-- State weights come from the later check alone, with the fresh prior.
The check uses the fixed instrument, not the table it is testing. -/
def estimate (o : ObservationValue) (b : Bool) : ℚ :=
  let p := LifecycleClick.update provisional.adequacy o
  if b then p else 1-p

theorem estimateValues (b : Bool) :
    estimate .passingWitness b = (if b then 9/10 else 1/10) ∧
    estimate .recordedMismatch b = (if b then 1/10 else 9/10) := by
  cases b <;> norm_num [estimate, LifecycleClick.update, provisional, LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide,
      show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

theorem estimatePositive (o : ObservationValue) (b : Bool) : 0 < estimate o b := by
  cases o <;> cases b <;> norm_num [estimate, LifecycleClick.update, provisional, LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide,
      show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

def add (c : Counts) (v : Verdict) (o : ObservationValue) : Counts where
  conc j b := c.conc j b + if j = v then estimate o b else 0
  pos j b := add_pos_of_pos_of_nonneg (c.pos j b) (by
    split
    · exact (estimatePositive o b).le
    · exact le_rfl)

def pair (v : Verdict) (o : ObservationValue) : (Verdict → ℝ) × (Bool → ℝ) :=
  (fun j => if j = v then 1 else 0, fun b => estimate o b)

theorem addStep (c : Counts) (v : Verdict) (o : ObservationValue) :
    (add c v o).params = DirichletLearning.step c.params (pair v o)
      (by intro j; dsimp [pair]; split <;> norm_num)
      (by intro b; dsimp [pair]; exact_mod_cast (estimatePositive o b).le) := by
  apply DirichletLearning.ext
  intro j b
  by_cases h : j = v <;> simp [Counts.params, add, DirichletLearning.step, pair, h]

/-- One observed tick of the likelihood table, with the outcome vector
and state estimate of softPairs. The trial's other tables are outside
this projection. -/
theorem oneTick (c : Counts) (v : Verdict) (o : ObservationValue)
    (h : DirichletLearning.TrialNonneg [pair v o]) :
    (add c v o).params = DirichletLearning.accumulate c.params [pair v o] h := by
  rw [DirichletLearning.accumulate_cons, DirichletLearning.accumulate_nil]
  exact addStep _ _ _

theorem kept (c : Counts) (v : Verdict) (b : Bool) :
    ForgetRates.one.a.val * c.params.conc v b = c.params.conc v b := by
  simp [ForgetRates.one, ForgetRate.one]

/-- The state estimate here is deliberately from the later check. If a
trial uses that estimate and this point outcome, its tick is our pair. -/
theorem softTick {U Ω : Type} [Fintype U] [Fintype Ω] {T : ℕ}
    (x : Trial Bool Verdict U T) (K : Bool → Ω → ℝ) (hK : ∀ b w, 0 ≤ K b w)
    (ξ : ℕ → Ω → ℝ) (ℓ : ℕ → Verdict → ℝ) (i : Fin (T+1))
    (v : Verdict) (o : ObservationValue)
    (reading : ∀ j, ℓ i.val j = if j = v then 1 else 0)
    (state : ∀ b, x.softStateEstimate K hK ξ i.val b = estimate o b) :
    (x.softPairs K hK ξ ℓ 1)[i.val]? = some (pair v o) := by
  rw [Trial.softPairs, List.getElem?_eq_getElem (by simpa using i.isLt), List.getElem_ofFn]
  simp [pair, reading]
  exact funext state

/-- The one-step parameter acts on exactly the two verdicts. -/
theorem modelLaw {U : Type} [Fintype U] [DecidableEq U] {T : ℕ}
    (z : Concentrations Bool Verdict U T) (c : Counts) (h : z.a = c.params)
    (b : Bool) (v : Verdict) :
    z.model.A b v = law c b v := by
  rw [Concentrations.model_A, h,
    show (Finset.univ : Finset Verdict) = {.adequate,.inadequate} by decide,
    Finset.sum_pair (by decide)]
  simp [Counts.params, law]


/-- The trail position identifies the judgment on this mission. The
pin is the reading the judge saw. An independent follow-up names the
whole key, including the statement. -/
structure Key where
  mission : String
  row : String
  pin : String
  statement : String
  place : ℕ
  deriving DecidableEq

structure Judgment where
  id : Key
  judge : String
  ticket : String
  word : Verdict

inductive Source where
  | passed (revision : String)
  | fault (revision : String)
  | reviewed
  | operator
  deriving DecidableEq

structure Receipt where
  judgment : Judgment
  source : Source
  later : ℕ
  reader : String
  ticket : String
  result : ObservationValue

def Receipt.id (r : Receipt) := r.judgment.id

def ticketOf : EvidenceProvenance → String
  | .externalJudgment t | .independentReplay t => t
  | .authorAssertion => ""

def independent (j : Judgment) (n : ℕ) (who ticket : String) : Bool :=
  decide (j.id.place < n) && who != "" && who != j.judge && ticket != "" && ticket != j.ticket

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The click writes the omitted and discovered conditions separately.
An explicit omission already settles this reading by rule. -/
def judgmentAt (s : LifecycleClick.SavedOn V) (i : ℕ) : Option Judgment := do
  let some (.typing b omitted said found ..) := s.trail[i]? | none
  let obs := b.observation
  let e := obs.evidence
  let ticket := ticketOf e.evidence
  guard (omitted ∪ found = ∅ ∧ obs.verdict = (LifecycleClick.typingRead said (omitted ∪ found)).1 ∧
    b.before.id = e.holeId ∧ e.artifactRevision = b.before.place.reading.contentHash ∧
    e.judge ≠ "" ∧ e.author ≠ e.judge ∧ ticket ≠ "")
  return ⟨⟨s.mission.entry.id,b.before.id,e.artifactRevision,obs.proposal,i⟩,e.judge,ticket,obs.verdict⟩

/-- An accepted fill carries its own judge. A mismatch needs the
separate statement diagnosis, not merely the failed work. -/
def resultOf (j : Judgment) (n : ℕ) (o : HoleObservation)
    (audit : Option LifecycleClick.FillAudit) : Option Receipt := do
  guard (o.holeId = j.id.row ∧ o.author ≠ o.judge ∧ ticketOf o.evidence ≠ "")
  match o.value with
  | .passingWitness =>
    let t := ticketOf o.evidence
    guard (independent j n o.judge t)
    return ⟨j,.passed o.artifactRevision,n,o.judge,t,.passingWitness⟩
  | .recordedMismatch =>
    let a ← audit
    let d ← a.review.diagnosis
    guard (a.textHash = j.id.pin ∧ d.fault = .statement ∧ d.judge = o.judge ∧
      independent j n d.judge d.receipt)
    return ⟨j,.fault o.artifactRevision,n,d.judge,d.receipt,.recordedMismatch⟩

/-- Use the first occurrence of this fill key in the trail. The source
must be the typing that PatternUse attributed to this work. A division
is a different installation. The ledger forgets the diagnosis and judge,
so these are read from the original entries. -/
def fromWork (s : LifecycleClick.SavedOn V) (l : PatternUse.Ledger)
    (item : LifecycleClick.EntryOn V × ℕ) : Option Receipt := do
  let (.fill q o _ _ _ audit,n) := item | none
  let w := PatternUse.fill q o
  let a ← l.witnesses.find? (fun a => a.work == w)
  let u ← a.source
  let .typing .. := u.purpose | none
  let j ← judgmentAt s u.place
  guard (j.id.statement = q ∧ j.id.row = w.row ∧
    !(s.trail.take n).any (fun e => match e with
      | .fill p z .. => (PatternUse.fill p z).key == w.key
      | _ => false))
  resultOf j n o audit

def fromSave (s : LifecycleClick.SavedOn V) : List Receipt :=
  let l := PatternUse.read s
  s.trail.zipIdx.filterMap (fromWork s l)

/-- A separate check on the statement itself can follow either verdict.
The caller supplies its place on the same clock, its identity and the
independent receipt. An operator answer to a return alone is no check. -/
structure Check where
  id : Key
  later : ℕ
  reader : String
  ticket : String
  operator : Bool
  word : Verdict

def fromCheck (s : LifecycleClick.SavedOn V) (a : Check) : Option Receipt := do
  let j ← judgmentAt s a.id.place
  guard (j.id = a.id ∧ independent j a.later a.reader a.ticket)
  return ⟨j,if a.operator then .operator else .reviewed,a.later,a.reader,a.ticket,
    a.word.asObservationValue⟩

theorem noSelf (j : Judgment) (n : ℕ) (ticket : String) :
    independent j n j.judge ticket = false := by simp [independent]

theorem workFault (j : Judgment) (n : ℕ) (o : HoleObservation) (a : LifecycleClick.FillAudit)
    (d : LifecycleClick.Diagnosis) (wrong : o.value = .recordedMismatch)
    (h : a.review.diagnosis = some d) (work : d.fault = .work) :
    resultOf j n o (some a) = none := by
  simp [resultOf, wrong, h, work]

namespace Example

open PatternUse.Example (first start success failure)

def saved (o : HoleObservation) (a : Option LifecycleClick.FillAudit := none) :
    LifecycleClick.Saved :=
  { LifecycleClick.fresh start () with trail := [.typing first, .fill "first" o (1/2) (9/10) [] a] }

def later := {success with judge := "later"}
def mismatch := {failure with judge := "later"}
def diagnosis (f : LifecycleClick.Fault) : LifecycleClick.FillAudit :=
  ⟨mismatch, ⟨none, some ⟨f,"later","diagnosis","statement checked"⟩⟩,
    first.observation.evidence.artifactRevision, none, none⟩

/-- These are reader fixtures, not a claim that the click produced them. -/
theorem linked :
    (fromSave (saved later)).map Receipt.result = [.passingWitness] ∧
    (fromSave (saved mismatch (some (diagnosis .statement)))).map Receipt.result = [.recordedMismatch] ∧
    fromSave (saved mismatch (some (diagnosis .work))) = [] ∧
    fromSave (saved success) = [] ∧
    fromSave {saved later with trail := [.typing first]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def rejected := LifecycleClick.judge start "other" .inadequate

def rejectedSave : LifecycleClick.Saved :=
  { LifecycleClick.fresh start () with trail := [.typing rejected] }

def review : Check :=
  ⟨⟨start.id,rejected.before.id,rejected.observation.evidence.artifactRevision,"other",0⟩,
    1,"later","review",false,.adequate⟩

theorem separateCheck :
    (fromCheck rejectedSave review).map (fun r => (r.judgment.word,r.result)) =
      some (.inadequate,.passingWitness) ∧
    fromCheck rejectedSave {review with reader := rejected.observation.evidence.judge} = none ∧
    fromCheck rejectedSave {review with later := 0} = none ∧
    fromCheck rejectedSave {review with id := {review.id with statement := "different"}} = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Example


structure Table where
  counts : Counts
  seen : Finset Key

def initial : Table := ⟨seed,∅⟩

def update (t : Table) (r : Receipt) : Table :=
  if r.id ∈ t.seen then t else
    ⟨add t.counts r.judgment.word r.result, insert r.id t.seen⟩

theorem firstReceipt (t : Table) (r u : Receipt) (same : u.id = r.id) :
    update (update t r) u = update t r := by
  have seen : r.id ∈ (update t r).seen := by
    unfold update
    split <;> simp_all
  exact if_pos (same.symm ▸ seen)

theorem once (t : Table) (r : Receipt) : update (update t r) r = update t r :=
  firstReceipt t r r rfl

theorem measuredStep (t : Table) (r : Receipt) (h : r.id ∉ t.seen) :
    (update t r).counts = add t.counts r.judgment.word r.result := by simp [update, h]

def carry (t : Table) (rs : List Receipt) := rs.foldl update t

theorem betweenClicks (t : Table) (xs ys : List Receipt) :
    carry t (xs ++ ys) = carry (carry t xs) ys := List.foldl_append

/-- An audit list must be fixed before seeing the verdicts. The caller
attests that selection was independent of the word. Wait for every
scheduled judgment to have a check. Use the same update on that batch. -/
def audited (scheduled : Finset Key) (rs : List Receipt) :=
  if scheduled = (rs.map Receipt.id).toFinset then rs else []

theorem noAudit (t : Table) (rs : List Receipt) :
    carry t (audited ∅ rs) = t := by
  cases rs with
  | nil => simp [audited,carry]
  | cons r rs =>
    have ne : (∅ : Finset Key) ≠ ((r :: rs).map Receipt.id).toFinset := by
      intro eq
      have h : r.id ∈ ((r :: rs).map Receipt.id).toFinset := by simp
      rw [← eq] at h
      simp at h
    rw [audited, if_neg ne]
    rfl

/-- Ten independently checked approvals, nine passes and one diagnosis.
The iteration below is the count part of update on distinct judgments. -/
def batch (c : Counts) : Counts :=
  let p := fun d => add d .adequate .passingWitness
  add (p^[9] c) .adequate .recordedMismatch

def run (n : ℕ) := batch^[n] seed

theorem drift (n : ℕ) :
    (run n).conc .adequate true = 9 + 41/5 * n ∧
    (run n).conc .adequate false = 1 + 9/5 * n ∧
    (run n).conc .inadequate true = 1 ∧ (run n).conc .inadequate false = 9 := by
  induction n with
  | zero => norm_num [run, seed, strength, provisional, LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide]
  | succ n ih =>
    rw [run, Function.iterate_succ_apply']
    change (batch (run n)).conc .adequate true = _ ∧
      (batch (run n)).conc .adequate false = _ ∧
      (batch (run n)).conc .inadequate true = _ ∧ (batch (run n)).conc .inadequate false = _
    norm_num [batch, Function.iterate_succ_apply', add, (estimateValues _).1,
      (estimateValues _).2, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, show TypingVerdict.inadequate ≠ .adequate by decide]
    constructor <;> ring

theorem approvals (n : ℕ) :
    law (run n) true .adequate = (9 + 41/5 * n) / (10 + 41/5 * n) ∧
    law (run n) false .adequate = (1 + 9/5 * n) / (10 + 9/5 * n) := by
  obtain ⟨a,b,c,d⟩ := drift n
  simp only [law,a,b,c,d]
  constructor <;> congr 1 <;> ring

theorem sample :
    posterior (run 1) (1/2) .adequate = 2537/3174 ∧
    posterior (run 10) (1/2) .adequate = 637/1074 ∧
    posterior (run 100) (1/2) .adequate = 15751/30774 := by
  norm_num [posterior, (approvals _).1, (approvals _).2]

/-- A complete independent audit can include negative verdicts. In
each group of six in this example, four later readings agree and two
disagree. These are supplied checks, not a live run. -/
def auditedCase (i : ℕ) (v : Verdict) : Receipt :=
  let j : Judgment := ⟨⟨"audit", "row", "pin", "statement", i⟩,"first","typing",v⟩
  ⟨j,.reviewed,i+1,"second","check",
    if decide (i % 6 < 4) = (v == .adequate) then .passingWitness else .recordedMismatch⟩

def auditBatch :=
  (List.range 6).map (fun i => auditedCase i .adequate) ++
  (List.range 6).map (fun i => auditedCase (i+6) .inadequate)

def auditedCounts := (carry initial (audited (auditBatch.map Receipt.id).toFinset auditBatch)).counts

theorem auditedLaw (b : Bool) (v : Verdict) : law auditedCounts b v =
    if (v == .adequate) = b then 4/5 else 1/5 := by
  cases b <;> cases v <;> decide +kernel


open SituatedTypingChoice.Forecast (riskAt riskPair passing)
open DarkTower.AIF.CascadeBuild (factWeight factBase)

/-- The hand-over chance uses the saved typing belief. The attempt
instrument and its fresh prior are unchanged. -/
def chance (c : Counts) (b : ℚ) : ℝ :=
  ((b * law c true .adequate + (1-b) * law c false .adequate : ℚ) : ℝ) * SituatedTypingChoice.Forecast.pass (1/2)

theorem startChance (b : ℚ) :
    chance seed b = SituatedTypingChoice.Forecast.chance 1 (b : ℝ) (1/2) := by
  simp [chance, SituatedTypingChoice.Forecast.chance, SituatedTypingChoice.Forecast.adequate,
    startLaw]

/-- At the single typing step the hidden adequacy bit is fair. The
marginal verdict entropy enters risk with a minus sign. Ambiguity
adds the mean entropy of the two conditional laws. -/
def entropy (p : ℝ) := -(p * Real.log p + (1-p) * Real.log (1-p))

def readingCost (c : Counts) : ℝ :=
  let a := (law c true .adequate : ℝ)
  let b := (law c false .adequate : ℝ)
  (entropy a + entropy b) / 2 - entropy ((a+b)/2)

theorem startingCost : readingCost seed = SituatedTypingChoice.entropy - Real.log 2 := by
  norm_num [readingCost, startLaw, (SituatedTypingChoice.channelValues _).1,
    entropy, SituatedTypingChoice.entropy, Real.log_div]
  ring

/-- Compare single-fit plans from an empty finish, dropping only the
common preference normalization. The rest of the plan is hand-over and
waiting. The wanted facts and the two rows' beliefs are inputs. -/
def score (c : Counts) (w u : Finset (Fin 3)) (b : ℚ) :=
  readingCost c + riskAt w ∅ u (chance c b)

def wanted : Finset (Fin 3) := {0,1}
def short (c : Counts) := score c wanted {0} (9/10)
def whole (c : Counts) := score c wanted wanted (1/2)

theorem chances :
    chance seed (9/10) = 41/100 ∧ chance seed (1/2) = 1/4 ∧
    chance auditedCounts (9/10) = 37/100 ∧ chance auditedCounts (1/2) = 1/4 := by
  simp only [chance, passing, auditedLaw, startLaw, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
  norm_num [(SituatedTypingChoice.channelValues _).1]

theorem shortRisk (q : ℝ) :
    riskAt wanted ∅ {0} q = (1-q) * Real.log (1-q) + q * Real.log (q/3) := by
  rw [riskPair _ _ _ _ (by decide)]
  norm_num [SituatedTypingChoice.Forecast.grade, factWeight, factBase, wanted]

theorem wholeRisk (q : ℝ) :
    riskAt wanted ∅ wanted q = (1-q) * Real.log (1-q) + q * Real.log (q/9) := by
  rw [riskPair _ _ _ _ (by decide)]
  norm_num [SituatedTypingChoice.Forecast.grade, factWeight, factBase, wanted]

/-- The order at the start is close. Compare the exact likelihood
products after multiplying both scores by one hundred. -/
theorem firstChoice : short seed < whole seed := by
  unfold short whole score
  rw [chances.1,chances.2.1,shortRisk,wholeRisk]
  have lt : (59/100:ℝ)^59 * (41/300)^41 < (3/4)^75 * (1/36)^25 := by
    norm_num
  have l := Real.log_lt_log (by positivity) lt
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at l
  norm_num at l ⊢
  linarith

theorem nextChoice : whole auditedCounts < short auditedCounts := by
  unfold short whole score
  rw [chances.2.2.1,chances.2.2.2,shortRisk,wholeRisk]
  have lt : (3/4:ℝ)^75 * (1/36)^25 < (63/100)^63 * (37/300)^37 := by
    norm_num
  have l := Real.log_lt_log (by positivity) lt
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at l
  norm_num at l ⊢
  linarith

inductive Fit where
  | short | whole
  deriving DecidableEq

def choose (c : Counts) : Fit :=
  if short c < whole c then .short else .whole

theorem choice : choose seed = .short ∧ choose auditedCounts = .whole := by
  simp [choose, firstChoice, nextChoice.not_gt]

theorem beliefs :
    posterior seed (1/2) .adequate = 9/10 ∧ afterFault seed (1/2) .adequate = 1/2 ∧
    posterior auditedCounts (1/2) .adequate = 4/5 ∧ afterFault auditedCounts (1/2) .adequate = 4/13 := by
  simp only [afterFault, posterior, auditedLaw]
  norm_num [law, seed, strength, LifecycleClick.update, provisional, LifecycleTurn.Examples.instrument,
    show TypingVerdict.inadequate ≠ .adequate by decide,
    show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

end
end DarkTower.WarMachine.LifecycleReviewerTable
