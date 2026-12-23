import DarkTower.AIF.OutsideKind
import DarkTower.WarMachine.LifecycleUpper

/-! # The operator's answer as an outside kind of the upper level

**Statements only, for review (2026-12-23).** Joe, 2026-12-23, rejecting the
locked form in which the operator was the instrument of a return click: "my
judgement shouldn't be blocking, the machine should be able to continue onto
something else". The operator's answer is to be its own kind of observation,
receivable at any step including a later click, moving the claim belief when
it arrives; a return click ends and the machine moves on.

## Where the answer is received

An answer is about one residual, and it arrives while the machine is working
on whatever it has since chosen. The click trial's hidden state is the truth
of the one claim in focus, so an answer about another residual is not an
outcome of that trial. The upper level's state holds the truth of every
candidate. So the answer is an outcome of the **upper** level.

The generic theory already has this: `AIF/OutsideKind.lean`, an upper kind
with no linked lower factor, observed directly (`spm_MDP_VB_X.m:550`). The
upper level has two kinds (`Two`): the linked kind, which receives what the
click passes up, and the outside kind, which receives the vector the outside
supplied during that lower run. Each kind has its own likelihood and
preference counts (`KindCounts`) and learns from what it received against
the upper level's state estimate (`ofKindCountsOutside_learn_a`). The click's
replay table is then learned against a prior the operator's answers have
shaped, and the operator's table against a state estimate the replays have
shaped.

## The model

* `OperatorOutcome ι`: the candidate answered and what the operator says of
  its claim.
* `OperatorSeed`: positive counts for what the operator says given the
  claim's truth. Declared value 9 / 1 / 1 / 9, as before.
* `upperKindCounts`: the linked kind keeps `LifecycleUpper.aCount` and
  `cCount`. The outside kind's likelihood count for `(c, said)` in state
  `(focus, truth)` is `seed.reply (truth c) said`; it does not depend on the
  focus, and normalising gives each candidate equal share. Its preference
  counts are all 1: the machine does not prefer one answer to another.
* An answer is supplied as the point vector on `(c, said)` (`answerVector`).

## What changes in the locked click (lower level)

* A return click receives **no reading about the claim**. It issues its
  request and ends. Its likelihood seed is `LifecycleCountSlice.aCount`
  again: `LifecycleCountSliceGeneral.aCountOperator`, `OperatorCounts`,
  `operatorConcentrations` and the answered-return instance
  (`exists_tables_answered_return_instance`) are removed.
* In `LifecycleClickModel` (L3a) the clause that a return's observation must
  be an external judgment, and the belief update on a return's payload, are
  removed. A return click's after-belief is the trial's own generic update
  on the unanswered cell, as for any click.
* The declared counts `answered` / `unanswered` are dropped. Not having an
  answer is "the outside kind received nothing at this step" (O2), which is
  not an outcome and has no count.

## Declared

* **The outside kind's likelihood counts are not forgotten** (rate 1), and
  its preference counts likewise. `KindsUpper` (Declared) records why: a
  kind that is seldom fed and forgotten each run shrinks, and its novelty
  weight grows without bound.
* **The upper level's transitions, first-state belief and habit are given,
  not learned**, in `ofKindCountsOutside`; and its likelihood precision is
  not used. This agrees with the declared limit that the work share is a
  declared value.
* **One answer per lower run.** If two answers arrive during one click, the
  second is supplied with the next lower run.
* `OutsideKind`'s own declared items stand, in particular that reading each
  kind through its marginal is exact for a likelihood that is a product over
  the two kinds, which `KindCounts.trial` has.

## Owed

Generic (`DarkTower/AIF`, new modules only; no locked statement changes):

* O1. **A lower run during which the outside supplied nothing.** `Supplied`
  asks for a vector summing to one, and `OutsideKind` declares the nothing
  case unstated. Needed: the run carries `Option (Supplied Oe)`; for `none`
  the outside kind receives the zero vector, so its likelihood factor is 1
  and it adds no likelihood or preference count; `up_linked` unchanged.
* O2. **A valid record for the outside stack**: the counterpart of
  `Concentrations.StackRecords.valid` for `Level.stackOutside`, per-kind
  tables as in `KindCountsValid`. At every upper step the linked kind is
  received, so the hypothesis "some kind received at every step" holds.

War Machine:

* O3. See `DarkTower/WarMachine/LifecycleUpperOutside.lean`: the lifecycle
  instance of the optional-outside enacted-B continuation and raw record.
  U1–U3 use the unchanged linked kind; U8 uses O2's record theorems.
* O4. `AnswerIsForARequest`, `AnswerSupplied` (below) become clauses of the
  adapter rule, and the retained record carries the answer's receipt.
* O5. the published upper belief for the answered residual is the candidate's
  share of the upper level's belief after the answer is read (U5 restated;
  not the lower lifecycle state).
* O6. At one upper step, hold the predicted prior, linked input and
  temperature fixed. Reading "holds" for `c` rather than no outside answer does not lower
  `holdsShare · c` if every holds-state entry of the in-use answer column
  is at least every fails-state entry. Strict separation raises an interior
  share. This is a Bayes comparison for the same prior, not a claim about
  a mixture of different policy priors with changing policy weights.
  The record check uses a supplied rational column with exact casts to the
  actual soft receipt kernel; without that witness it returns `none`.
  The declared 9/1/1/9 seed separates before learning. Learning can remove
  separation: with unit credits and outside forgetting 1, the earliest
  adverse strict reversal takes 17 credits for one candidate, 15 for two,
  and `⌊80n/(10n−9)⌋ + 1` for `n ≥ 3`. With two or more candidates, even
  correct credits for another candidate can reverse it after `80n+1` credits.
  `LifecycleUpperAnswerMonotone` keeps the counterexamples as tests: the
  old seed condition can lower the asked share, and full-kind normalization
  can move another candidate's share even when the two truths are independent.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.LifecycleUpperOperator

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleUpper

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [DecidableEq M]

/-- The candidate answered, and what the operator says of its claim. -/
abbrev OperatorOutcome (ι : Type) := ι × ClaimTruth

/-- Positive counts for what the operator says, given the claim's truth. -/
structure OperatorSeed where
  reply : ClaimTruth → ClaimTruth → ℝ
  reply_pos : ∀ truth said, 0 < reply truth said

/-- The outside kind's likelihood count: by the answered candidate's truth
only. -/
def operatorCount (seed : OperatorSeed) (s : UpperState ι) (o : OperatorOutcome ι) : ℝ :=
  seed.reply (s.2 o.1) o.2

theorem operatorCount_pos (seed : OperatorSeed) (s : UpperState ι) (o : OperatorOutcome ι) :
    0 < operatorCount seed s o := seed.reply_pos _ _

/-- **The focus does not enter**: two upper states with the same truths give
the operator's answer the same count. -/
theorem operatorCount_focus (seed : OperatorSeed) (f f' : ι) (truth : ι → ClaimTruth)
    (o : OperatorOutcome ι) :
    operatorCount seed (f, truth) o = operatorCount seed (f', truth) o := rfl

/-- Likelihood counts of the two kinds: the linked kind (`true`) keeps the
upper level's own table; the outside kind (`false`) is the operator's. -/
def kindA (counts : UpperCounts) (F : UpperField ι M Bn) (seed : OperatorSeed) :
    ∀ m, UpperState ι → Two (UpperObservation ι) (OperatorOutcome ι) m → ℝ
  | true => fun s o => LifecycleUpper.aCount counts F o s
  | false => fun s o => operatorCount seed s o

/-- Preference counts of the two kinds: the linked kind keeps `cCount`; the
operator's answers are all preferred alike. -/
def kindC (counts : UpperCounts) :
    ∀ m, Two (UpperObservation ι) (OperatorOutcome ι) m → ℝ
  | true => fun o => LifecycleUpper.cCount counts o
  | false => fun _ => 1

/-- The upper level's per-kind seed counts. -/
def upperKindCounts (counts : UpperCounts) (F : UpperField ι M Bn) (seed : OperatorSeed) :
    KindCounts (UpperState ι) (Two (UpperObservation ι) (OperatorOutcome ι)) where
  a := kindA counts F seed
  a_pos := by
    intro m s o
    cases m with
    | true => exact (countsPositive counts F).2 o s
    | false => exact operatorCount_pos seed s o
  c := kindC counts
  c_pos := by
    intro m o
    cases m with
    | true => exact cCount_pos counts o
    | false => exact one_pos

/-- An answer as the vector the outside supplies: all its mass on what was
said. -/
def answerVector (answer : OperatorOutcome ι) : OperatorOutcome ι → ℝ :=
  fun o => if o = answer then 1 else 0

theorem answerVector_nonneg (answer o : OperatorOutcome ι) : 0 ≤ answerVector answer o := by
  unfold answerVector
  split <;> norm_num

theorem answerVector_sum (answer : OperatorOutcome ι) :
    ∑ o, answerVector answer o = 1 := by
  simp [answerVector]

/-- An answer as `Supplied`. -/
def answerSupplied (answer : OperatorOutcome ι) : Supplied (OperatorOutcome ι) :=
  ⟨answerVector answer, answerVector_nonneg answer, answerVector_sum answer⟩

/-! ## To be required by the adapter rule (statements) -/

/-- O4a. An answer is for a request the machine made: its candidate's residual
is among those with a request outstanding. -/
def AnswerIsForARequest (F : UpperField ι M Bn) (outstanding : List ResidualId)
    (answer : OperatorOutcome ι) : Prop :=
  F.residual answer.1 ∈ outstanding

/-- O4b. What the outside kind is given during a lower run is the answer that
arrived during it, or nothing. `received` is what the record retains;
`supplied` is what the run of the wrapped level carried. -/
def AnswerSupplied (received : Option (OperatorOutcome ι))
    (supplied : Option (Supplied (OperatorOutcome ι))) : Prop :=
  supplied = received.map answerSupplied

end DarkTower.WarMachine.LifecycleUpperOperator
