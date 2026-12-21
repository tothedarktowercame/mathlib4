import DarkTower.AIF.CascadeOfSquaresFollow
import DarkTower.AIF.LevelsKinds

/-!
# Building a cascade move by move

Diagram queue DQ7 (`futon2 wm-defproject.clj`; shortfalls O2, O4, O6, O12);
design agreed with claude-11 (whistle r31, 2026-12-13). `Construction` has a
build layer that chooses a whole cascade in one step. The construction
library describes building on a partial cascade, one move at a time. This
module states that as a trial like any other.

* **Moves** (`Move`): add a square of the library, add a candidate joining,
  hand over.
* **What the level controls** (`Partial`): the squares and joinings added so
  far, whether it has handed over, and the square just added. `step` is the
  effect of a move; it is deterministic. After hand-over no move changes what
  was built (`step_squares_of_not_building`, `step_joinings_of_not_building`).
* **What the level does not know** (`Hidden`): whether each square of the
  library fits (`ι → Bool`), and anything else the run and the reviewer
  report on (`X`). No move changes it (`kernel`).
* **Who judges the fit** (`Readers.reader`, O2): a reader outside the level.
  At the step after a square is added the level receives the reader's verdict
  on that square: fits, does not fit, or could not say. Its likelihood row
  depends on the hidden state only through whether that square fits
  (`fitA_due`). The rows are the reader's error rates, one pair of rows per
  square. Fit is an observation; no move of the level sets it.
* **What the level observes** (`Kind`, `Ok`, `Readers.modal`, O4): four kinds
  of outcome. `fit` is the reader's verdict, due at the step after a square
  is added. `ran` is the result of a run of the built cascade on a real case
  and `review` a reviewer's verdict on the built cascade; both are due once,
  at the step after hand-over, and their rows may depend on all of the hidden
  state and on what was built. `handed` is the built cascade itself, due at
  the same step, with probability 1 on what was built (`handedA_built`).
* **None due.** At a state where a kind is not due, the model predicts the
  outcome level `none` of that kind with probability 1 (`fitA_none`,
  `ranA_none`). This is not `Received.nothing`: that is for an outcome that
  was due and did not arrive. A reader who was asked and gave no answer is
  `Verdict.couldNotSay`.
* **The trial's model** (`Readers.model`): `kernel` for the transitions, the
  product over the four kinds for the likelihood, and a starting belief that
  puts the level at `start` with a given belief about the hidden state.
* **Allowable move sequences** (`Allowable`): those that hand over something
  `good`. `good` is a parameter; `goodOf` is the case of
  `CascadeOfSquares`: the squares and joinings added are a cascade
  (`IsCascadeOn`, which is `IsCascade` for the squares `0 … n − 1`,
  `isCascadeOn_range_iff`). `buildHabit` gives weight 0 to a sequence that is
  not allowable, so it has posterior mass 0 at every step and temperature
  (`policyPosterior_of_not_allowable`).
  **Allowability does not read the hidden state**: `Allowable` takes the move
  sequence and `good` and nothing else, so it is settled before any verdict.
  A cascade containing a square the reader rejected stays allowable. Verdicts
  act through `G` and the preferences only, as the reference fixes its policy
  set for the trial.
* **Against the one-step layer** (`allowable_good`,
  `exists_allowable_built`): every allowable sequence builds something
  `good`, and everything `good` is built by an allowable sequence when the
  trial has at least one step per square, per joining, and one to hand over.
  So this layer and a layer that chooses a `good` pair at once rule out the
  same structures. This is relative to `good`; it is not proved against the
  build layer of `Construction`, whose cascades are of the December form.
* **One policy per way of building** (`Fresh`, `Tidy`): an allowable sequence
  adds no square or joining twice, and after the hand-over makes only the
  hand-over move. Without this, a sequence that hands over at move `k` would
  stand for as many policies as there are ways to fill the remaining moves,
  and a uniform habit would favour handing over early by that factor. It
  also means the reader is asked about a square once. "Do nothing" is the
  sequence that hands over the empty cascade at once, which is allowable for
  `goodOf` (`goodOf_empty`). A sequence that never hands over is not
  allowable: it receives no run result, and stands for building beyond the
  trial.
* **The join with the level that enacts** (`BuildOverEnact`, O6): a run of
  the build trial on what it receives per kind; the level below, set up from
  what was built (`enact`, `setUp`), run once; what that run passes up, read
  as the `ran` outcome at the step after hand-over (a soft outcome:
  `ran_nonneg`, `ran_sum`); the `handed` outcome at that step is what was
  built. The step after hand-over is within the trial (`arrive_le`). When a
  verdict is due follows from the moves: `fit` is "none due" at a step whose
  state has no square just added (`fit_else`), and `review` at every step but
  the one after hand-over (`review_else`). What the verdicts say, when due,
  comes from outside and is not constrained.

## Declared

* **The posteriors of the two build layers are not claimed to agree.** Move
  by move the level receives verdicts between moves and the one-step layer
  does not; `G` differs through the order of moves and the steps left.
* **The order of moves is a real difference between policies**, since
  verdicts arrive between moves. That is why many sequences build the same
  pair.
* **`BuildOverEnact` is not an instance of `Level.stack`.** The reference
  runs the lower level at every upper step that has a link
  (`spm_MDP_VB_X.m:558–647`, read by claude-11), setting it up from the upper
  level's outcomes. Here the lower level is set up from what was built,
  which is the upper level's `handed` outcome (`handed_at`), and is run
  once. An idle lower run at the other steps
  would count steps that are not taken.
* `enact` gives a level for each built cascade: the cascade fixes which
  sequences the lower level may take (its habit, as `Construction
  .IsEnactmentOf`) as well as where it starts. `HandedDown` holds only the
  first-state belief, so the habit enters through `enact` and not through
  what is handed down.
* The likelihood rows are given here, not read from counts. Read from counts,
  each square and truth value has its own row for the reader, as the
  reference learns `a` per column of the joint state; a single pair of error
  rates shared by all squares would be a tying of parameters and is not
  stated. The rows at states where a kind is not due are fixed and are not to
  be learned; that is not stated in Lean.
* The reader's verdict on a square is due once, at the step after it is
  added. Adding a square again is not allowable (`Fresh`), so asking again
  is not a policy.
* **Reader and reviewer.** If the reviewer's row reads the fit of the
  squares, the reader and the reviewer are two kinds reporting on one part
  of the hidden state, and the product over kinds takes them as independent
  given that state. Whether they are is a judgement about the two sources
  (`futon3 library/aif/two-sources-count-twice-only-if-independent`).
* How `Hidden`'s fit relates to `Occurrence.Fitted`: `Fitted` is the part
  that can be checked (every element has a particular); the hidden fit is the
  part that is judged.
* Not stated: the search beyond hand-over being a move scored by `G` like the
  others; tensions and free parameters; the chances with which squares yield
  when the cascade is enacted (see `CascadeOfSquaresFollow`).
* Types here are in universe 0. Existence of a run is not proved.
-/

namespace DarkTower.AIF.CascadeBuild

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.AIF Modalities
open DarkTower.AIF.CascadeOfSquares

/-! ## Moves and what they do -/

/-- A move of the build level. -/
inductive Move (ι J : Type)
  | addSquare (i : ι)
  | addJoining (j : J)
  | handOver
  deriving DecidableEq

/-- Where the build level is: still building, at the step after hand-over,
or later. -/
inductive Phase
  | building
  | justHanded
  | done
  deriving DecidableEq, Fintype

/-- What the build level controls: the partial cascade. -/
structure Partial (ι J : Type) where
  squares : Finset ι
  joinings : Finset J
  phase : Phase
  /-- The square just added, whose verdict is due. -/
  last : Option ι
  deriving DecidableEq

variable {ι J : Type} [DecidableEq ι] [DecidableEq J]

instance [Fintype ι] [Fintype J] : Fintype (Move ι J) :=
  Fintype.ofEquiv (Option (ι ⊕ J))
    { toFun := fun
        | some (.inl i) => .addSquare i
        | some (.inr j) => .addJoining j
        | none => .handOver
      invFun := fun
        | .addSquare i => some (.inl i)
        | .addJoining j => some (.inr j)
        | .handOver => none
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

instance [Fintype ι] [Fintype J] : Fintype (Partial ι J) :=
  Fintype.ofEquiv (Finset ι × Finset J × Phase × Option ι)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun s => (s.squares, s.joinings, s.phase, s.last)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Nothing built, nothing handed over. -/
def start : Partial ι J := ⟨∅, ∅, .building, none⟩

/-- The effect of a move. While building, a square or a joining is added, or
the cascade is handed over. After hand-over nothing built changes. -/
def step (m : Move ι J) (p : Partial ι J) : Partial ι J :=
  match p.phase with
  | .building =>
    match m with
    | .addSquare i => ⟨insert i p.squares, p.joinings, .building, some i⟩
    | .addJoining j => ⟨p.squares, insert j p.joinings, .building, none⟩
    | .handOver => ⟨p.squares, p.joinings, .justHanded, none⟩
  | _ => ⟨p.squares, p.joinings, .done, none⟩

theorem step_addSquare {p : Partial ι J} (h : p.phase = .building) (i : ι) :
    step (.addSquare i) p = ⟨insert i p.squares, p.joinings, .building, some i⟩ := by
  simp [step, h]

theorem step_addJoining {p : Partial ι J} (h : p.phase = .building) (j : J) :
    step (.addJoining j) p = ⟨p.squares, insert j p.joinings, .building, none⟩ := by
  simp [step, h]

theorem step_handOver {p : Partial ι J} (h : p.phase = .building) :
    step (.handOver : Move ι J) p = ⟨p.squares, p.joinings, .justHanded, none⟩ := by
  simp [step, h]

theorem step_of_not_building {p : Partial ι J} (h : p.phase ≠ .building) (m : Move ι J) :
    step m p = ⟨p.squares, p.joinings, .done, none⟩ := by
  unfold step
  cases hp : p.phase with
  | building => exact absurd hp h
  | justHanded => rfl
  | done => rfl

/-- After hand-over no move changes the squares. -/
theorem step_squares_of_not_building {p : Partial ι J} (h : p.phase ≠ .building)
    (m : Move ι J) : (step m p).squares = p.squares := by
  rw [step_of_not_building h]

/-- After hand-over no move changes the joinings. -/
theorem step_joinings_of_not_building {p : Partial ι J} (h : p.phase ≠ .building)
    (m : Move ι J) : (step m p).joinings = p.joinings := by
  rw [step_of_not_building h]

/-- A verdict is due only at the step after a square is added. -/
theorem step_last_eq_some_iff (m : Move ι J) (p : Partial ι J) (i : ι) :
    (step m p).last = some i ↔ p.phase = .building ∧ m = .addSquare i := by
  by_cases h : p.phase = .building
  · cases m with
    | addSquare k => rw [step_addSquare h]; simp [h]
    | addJoining j => rw [step_addJoining h]; simp
    | handOver => rw [step_handOver h]; simp
  · rw [step_of_not_building h]; simp [h]

/-- The state after a list of moves. -/
def run (l : List (Move ι J)) (p : Partial ι J) : Partial ι J :=
  l.foldl (fun s m => step m s) p

theorem run_cons (m : Move ι J) (l : List (Move ι J)) (p : Partial ι J) :
    run (m :: l) p = run l (step m p) := rfl

theorem run_append (l l' : List (Move ι J)) (p : Partial ι J) :
    run (l ++ l') p = run l' (run l p) := List.foldl_append

theorem run_of_not_building (l : List (Move ι J)) :
    ∀ p : Partial ι J, p.phase ≠ .building →
      (run l p).squares = p.squares ∧ (run l p).joinings = p.joinings ∧
        (run l p).phase ≠ .building := by
  induction l with
  | nil => intro p hp; exact ⟨rfl, rfl, hp⟩
  | cons m l ih =>
    intro p hp
    rw [run_cons]
    have hs : (step m p).phase ≠ .building := by rw [step_of_not_building hp]; simp
    obtain ⟨h1, h2, h3⟩ := ih (step m p) hs
    exact ⟨h1.trans (step_squares_of_not_building hp m),
      h2.trans (step_joinings_of_not_building hp m), h3⟩

theorem run_addSquares (L : List ι) :
    ∀ p : Partial ι J, p.phase = .building →
      (run (L.map Move.addSquare) p).squares = p.squares ∪ L.toFinset ∧
        (run (L.map Move.addSquare) p).joinings = p.joinings ∧
        (run (L.map Move.addSquare) p).phase = .building := by
  induction L with
  | nil => intro p hp; simp [run, hp]
  | cons i L ih =>
    intro p hp
    rw [List.map_cons, run_cons]
    obtain ⟨h1, h2, h3⟩ := ih (step (.addSquare i) p) (by rw [step_addSquare hp])
    refine ⟨?_, ?_, h3⟩
    · rw [h1, step_addSquare hp]
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    · rw [h2, step_addSquare hp]

theorem run_addJoinings (L : List J) :
    ∀ p : Partial ι J, p.phase = .building →
      (run (L.map Move.addJoining) p).squares = p.squares ∧
        (run (L.map Move.addJoining) p).joinings = p.joinings ∪ L.toFinset ∧
        (run (L.map Move.addJoining) p).phase = .building := by
  induction L with
  | nil => intro p hp; simp [run, hp]
  | cons j L ih =>
    intro p hp
    rw [List.map_cons, run_cons]
    obtain ⟨h1, h2, h3⟩ := ih (step (.addJoining j) p) (by rw [step_addJoining hp])
    refine ⟨?_, ?_, h3⟩
    · rw [h1, step_addJoining hp]
    · rw [h2, step_addJoining hp]
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto

/-! ## Moves that do something new -/

/-- A move that does something new: while building, a square or a joining not
yet added, or the hand-over; after hand-over, only the hand-over move, which
then changes nothing. -/
def Fresh (m : Move ι J) (p : Partial ι J) : Prop :=
  match m with
  | .addSquare i => p.phase = .building ∧ i ∉ p.squares
  | .addJoining j => p.phase = .building ∧ j ∉ p.joinings
  | .handOver => True

/-- Every move of the list does something new at the state it is made in. -/
def Tidy : List (Move ι J) → Partial ι J → Prop
  | [], _ => True
  | m :: l, p => Fresh m p ∧ Tidy l (step m p)

theorem tidy_cons (m : Move ι J) (l : List (Move ι J)) (p : Partial ι J) :
    Tidy (m :: l) p ↔ Fresh m p ∧ Tidy l (step m p) := Iff.rfl

theorem tidy_append (l l' : List (Move ι J)) :
    ∀ p : Partial ι J, Tidy (l ++ l') p ↔ Tidy l p ∧ Tidy l' (run l p) := by
  induction l with
  | nil => intro p; simp [Tidy, run]
  | cons m l ih =>
    intro p
    rw [List.cons_append, tidy_cons, tidy_cons, run_cons, ih, and_assoc]

theorem tidy_replicate_handOver (n : ℕ) :
    ∀ p : Partial ι J, Tidy (List.replicate n (Move.handOver : Move ι J)) p := by
  induction n with
  | zero => intro p; trivial
  | succ n ih => intro p; exact ⟨trivial, ih _⟩

theorem tidy_addSquares (L : List ι) (hnd : L.Nodup) :
    ∀ p : Partial ι J, p.phase = .building → (∀ i ∈ L, i ∉ p.squares) →
      Tidy (L.map Move.addSquare) p := by
  induction L with
  | nil => intro p _ _; trivial
  | cons i L ih =>
    intro p hp hnew
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hnd
    refine ⟨⟨hp, hnew i List.mem_cons_self⟩, ?_⟩
    apply ih hL
    · rw [step_addSquare hp]
    · intro k hk
      rw [step_addSquare hp]
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hi (h ▸ hk), hnew k (List.mem_cons_of_mem _ hk)⟩

theorem tidy_addJoinings (L : List J) (hnd : L.Nodup) :
    ∀ p : Partial ι J, p.phase = .building → (∀ j ∈ L, j ∉ p.joinings) →
      Tidy (L.map Move.addJoining) p := by
  induction L with
  | nil => intro p _ _; trivial
  | cons j L ih =>
    intro p hp hnew
    obtain ⟨hj, hL⟩ := List.nodup_cons.mp hnd
    refine ⟨⟨hp, hnew j List.mem_cons_self⟩, ?_⟩
    apply ih hL
    · rw [step_addJoining hp]
    · intro k hk
      rw [step_addJoining hp]
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hj (h ▸ hk), hnew k (List.mem_cons_of_mem _ hk)⟩

/-- In a tidy list a verdict is asked of a square at most once: a square is
added only if it has not been added. -/
theorem fresh_addSquare_iff (i : ι) (p : Partial ι J) :
    Fresh (Move.addSquare i : Move ι J) p ↔ p.phase = .building ∧ i ∉ p.squares := Iff.rfl

/-! ## Move sequences: what they build, and which are allowable -/

variable {T : ℕ}

/-- The state at the end of a sequence of `T` moves. -/
def stateOf (π : Fin T → Move ι J) : Partial ι J := run (List.ofFn π) start

/-- What a sequence of moves builds. -/
def built (π : Fin T → Move ι J) : Finset ι × Finset J :=
  ((stateOf π).squares, (stateOf π).joinings)

/-- The sequence hands over. -/
def HandsOver (π : Fin T → Move ι J) : Prop := (stateOf π).phase ≠ .building

/-- **An allowable move sequence** hands over something `good`, and every
move in it does something new: no square or joining is added twice, and after
the hand-over every move is the hand-over move. So there is one allowable
sequence for each order of building and each step of handing over. It reads
the moves and `good`, and nothing the level does not know. -/
def Allowable (good : Finset ι → Finset J → Prop) (π : Fin T → Move ι J) : Prop :=
  HandsOver π ∧ Tidy (List.ofFn π) start ∧ good (built π).1 (built π).2

/-- Every allowable sequence builds something `good`. -/
theorem allowable_good {good : Finset ι → Finset J → Prop} {π : Fin T → Move ι J}
    (h : Allowable good π) : good (built π).1 (built π).2 := h.2.2

private theorem exists_ofFn {α : Type} (l : List α) (T : ℕ) (h : l.length = T) :
    ∃ π : Fin T → α, List.ofFn π = l := by
  subst h
  exact ⟨l.get, List.ofFn_get l⟩

/-- **Any pair of sets is built by a sequence that hands over**, when the
trial has a step for each square, each joining, and the hand-over. -/
theorem exists_built (sq : Finset ι) (js : Finset J) (hT : sq.card + js.card + 1 ≤ T) :
    ∃ π : Fin T → Move ι J, HandsOver π ∧ Tidy (List.ofFn π) start ∧ built π = (sq, js) := by
  let l : List (Move ι J) :=
    sq.toList.map Move.addSquare ++ (js.toList.map Move.addJoining ++
      (Move.handOver :: List.replicate (T - (sq.card + js.card + 1)) Move.handOver))
  have hlen : l.length = T := by
    simp only [l, List.length_append, List.length_map, Finset.length_toList, List.length_cons,
      List.length_replicate]
    omega
  obtain ⟨π, hπ⟩ := exists_ofFn l T hlen
  have hstate : stateOf π = run l start := by unfold stateOf; rw [hπ]
  obtain ⟨a1, a2, a3⟩ := run_addSquares (J := J) sq.toList start rfl
  obtain ⟨b1, b2, b3⟩ := run_addJoinings js.toList (run (sq.toList.map Move.addSquare) start) a3
  set p₂ := run (js.toList.map Move.addJoining) (run (sq.toList.map Move.addSquare) start)
    with hp₂
  have hstep : (step (Move.handOver : Move ι J) p₂).phase ≠ .building := by
    rw [step_handOver b3]; simp
  obtain ⟨c1, c2, c3⟩ := run_of_not_building
    (List.replicate (T - (sq.card + js.card + 1)) (Move.handOver : Move ι J))
    (step Move.handOver p₂) hstep
  have hrun : run l start = run (List.replicate (T - (sq.card + js.card + 1)) Move.handOver)
      (step Move.handOver p₂) := by
    simp only [l, run_append, run_cons, hp₂]
  refine ⟨π, ?_, ?_, ?_⟩
  · unfold HandsOver; rw [hstate, hrun]; exact c3
  · rw [hπ]
    simp only [l]
    rw [tidy_append, tidy_append]
    refine ⟨tidy_addSquares sq.toList sq.nodup_toList start rfl (by simp [start]),
      tidy_addJoinings js.toList js.nodup_toList _ a3 (by rw [a2]; simp [start]), ?_⟩
    exact ⟨trivial, tidy_replicate_handOver _ _⟩
  · unfold built
    rw [hstate, hrun, c1, c2, step_handOver b3]
    show (p₂.squares, p₂.joinings) = (sq, js)
    rw [b1, b2, a1, a2]
    simp [start]

/-- **Everything `good` is built by an allowable sequence**, given enough
steps. With `allowable_good`: the move-by-move layer and the layer that
chooses a whole cascade at once rule out the same structures. -/
theorem exists_allowable_built {good : Finset ι → Finset J → Prop} (sq : Finset ι)
    (js : Finset J) (hg : good sq js) (hT : sq.card + js.card + 1 ≤ T) :
    ∃ π : Fin T → Move ι J, Allowable good π ∧ built π = (sq, js) := by
  obtain ⟨π, h1, ht, h2⟩ := exists_built sq js hT
  exact ⟨π, ⟨h1, ht, by rw [h2]; exact hg⟩, h2⟩

/-! ## The cascades of `CascadeOfSquares` as what may be handed over -/

/-- `IsCascade` for a chosen set of squares of a library, not necessarily the
first `n`. -/
structure IsCascadeOn {V : Type*} [DecidableEq V] (c : Finset Nat) (occ : Nat → Occurrence V)
    (R : V → V → Prop) (js : Finset Joining) (sit : FromSituation) : Prop where
  inRange : ∀ j ∈ js, j.src ∈ c ∧ j.tgt ∈ c
  wellFormed : ∀ j ∈ js, j.WellFormed fun i => (occ i).square
  fitted : ∀ i ∈ c, (occ i).Fitted
  agrees : ∀ j ∈ js, j.Agrees occ R
  acyclic : acyclicDescent (arrow js)
  connected : ∀ a ∈ c, ∀ b ∈ c,
    Relation.ReflTransGen (fun x y => arrow js x y ∨ arrow js y x) a b
  covered : ∀ i ∈ c, ∀ k : Corner, ∀ y ∈ ((occ i).square.object (cornerRole k)).elems,
    y ∈ sit i k ∨ ∃ j ∈ js, j.tgt = i ∧ j.corner = k ∧ ∃ p ∈ j.map.rel, p.2 = y

theorem isCascadeOn_range_iff {V : Type*} [DecidableEq V] (n : Nat) (occ : Nat → Occurrence V)
    (R : V → V → Prop) (js : Finset Joining) (sit : FromSituation) :
    IsCascadeOn (Finset.range n) occ R js sit ↔ CascadeOfSquares.IsCascade n occ R js sit := by
  constructor
  · intro h
    exact
      { inRange := fun j hj => ⟨Finset.mem_range.mp (h.inRange j hj).1,
          Finset.mem_range.mp (h.inRange j hj).2⟩
        wellFormed := h.wellFormed
        fitted := fun i hi => h.fitted i (Finset.mem_range.mpr hi)
        agrees := h.agrees
        acyclic := h.acyclic
        connected := fun a ha b hb =>
          h.connected a (Finset.mem_range.mpr ha) b (Finset.mem_range.mpr hb)
        covered := fun i hi => h.covered i (Finset.mem_range.mpr hi) }
  · intro h
    exact
      { inRange := fun j hj => ⟨Finset.mem_range.mpr (h.inRange j hj).1,
          Finset.mem_range.mpr (h.inRange j hj).2⟩
        wellFormed := h.wellFormed
        fitted := fun i hi => h.fitted i (Finset.mem_range.mp hi)
        agrees := h.agrees
        acyclic := h.acyclic
        connected := fun a ha b hb =>
          h.connected a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)
        covered := fun i hi => h.covered i (Finset.mem_range.mp hi) }

/-- What may be handed over, for a library of occurrences numbered by `num`
and candidate joinings `cand`: the squares and joinings added are a cascade. -/
def goodOf {V : Type*} [DecidableEq V] (occ : Nat → Occurrence V) (R : V → V → Prop)
    (sit : FromSituation) (num : ι → Nat) (cand : J → Joining) :
    Finset ι → Finset J → Prop :=
  fun sq js => IsCascadeOn (sq.image num) occ R (js.image cand) sit

/-- **Handing over nothing is always good**: with no squares and no joinings
`IsCascadeOn` holds vacuously, as `isCascade_zero`. So "do nothing" is the
allowable sequence that hands over at once. -/
theorem goodOf_empty {V : Type*} [DecidableEq V] (occ : Nat → Occurrence V) (R : V → V → Prop)
    (sit : FromSituation) (num : ι → Nat) (cand : J → Joining) :
    goodOf occ R sit num cand ∅ ∅ := by
  unfold goodOf
  rw [Finset.image_empty, Finset.image_empty]
  exact
    { inRange := fun j hj => absurd hj (Finset.notMem_empty j)
      wellFormed := fun j hj => absurd hj (Finset.notMem_empty j)
      fitted := fun i hi => absurd hi (Finset.notMem_empty i)
      agrees := fun j hj => absurd hj (Finset.notMem_empty j)
      acyclic := by
        have key : ∀ a b, ¬ arrow (∅ : Finset Joining) a b := by
          rintro a b ⟨j, hj, -⟩; exact Finset.notMem_empty j hj
        intro x hx
        cases hx with
        | single h => exact key _ _ h
        | tail _ h => exact key _ _ h
      connected := fun a ha => absurd ha (Finset.notMem_empty a)
      covered := fun i hi => absurd hi (Finset.notMem_empty i) }

/-! ## The habit that admits only allowable sequences -/

open scoped Classical in
/-- The habit that gives weight 0 to a move sequence that is not allowable. -/
noncomputable def buildHabit (good : Finset ι → Finset J → Prop)
    (E₀ : Habit (Policy (Move ι J) T)) : Habit (Policy (Move ι J) T) where
  weight := fun π => if Allowable good π then E₀.weight π else 0
  nonneg := fun π => by
    split_ifs
    · exact E₀.nonneg π
    · exact le_rfl

theorem buildHabit_of_allowable (good : Finset ι → Finset J → Prop)
    (E₀ : Habit (Policy (Move ι J) T)) (π : Policy (Move ι J) T) (h : Allowable good π) :
    (buildHabit good E₀).weight π = E₀.weight π := by
  simp [buildHabit, h]

/-- A sequence that is not allowable has weight 0 in the posterior, whatever
its `F` and `G`. -/
theorem extendedPolicyWeight_of_not_allowable (good : Finset ι → Finset J → Prop)
    (E₀ : Habit (Policy (Move ι J) T)) (β : PolicyTemperature)
    (F G : Policy (Move ι J) T → EReal) (π : Policy (Move ι J) T) (h : ¬ Allowable good π) :
    extendedPolicyWeight β (buildHabit good E₀) F G π = 0 := by
  simp [extendedPolicyWeight, buildHabit, h]

/-- **A move sequence that does not hand over something `good` has posterior
mass 0** at every step and temperature, in any trial whose habit is a
`buildHabit`. -/
theorem policyPosterior_of_not_allowable {S O : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype ι] [Fintype J]
    (x : Trial S O (Move ι J) T) (good : Finset ι → Finset J → Prop)
    (E₀ : Habit (Policy (Move ι J) T)) (hE : x.gen.E = buildHabit good E₀) (o : ℕ → O)
    (β : PolicyTemperature) (t : ℕ) (π : Policy (Move ι J) T) (h : ¬ Allowable good π) :
    x.policyPosterior o β t π = 0 := by
  unfold Trial.policyPosterior extendedPolicyPosterior
  rw [hE, extendedPolicyWeight_of_not_allowable good E₀ β _ _ π h, ENNReal.zero_div]

/-! ## What the level does not know, and what it observes -/

/-- What the level does not know: whether each square of the library fits,
and whatever else the run and the reviewer report on. -/
abbrev Hidden (ι X : Type) := (ι → Bool) × X

/-- The state of the build trial: what the level controls and what it does
not know. -/
abbrev BuildState (ι J X : Type) := Partial ι J × Hidden ι X

/-- The transition: the move acts on the partial cascade; the hidden part
does not change. -/
def kernel {X : Type} [DecidableEq X] [Fintype ι] (m : Move ι J) (s s' : BuildState ι J X) : ℝ :=
  if s' = (step m s.1, s.2) then 1 else 0

/-- A verdict. -/
inductive Verdict
  | fits
  | doesNot
  | couldNotSay
  deriving DecidableEq, Fintype

/-- The kinds of outcome the build level observes. -/
inductive Kind
  | fit
  | ran
  | review
  | handed
  deriving DecidableEq, Fintype

/-- The outcome levels of each kind. `none` is the level "none due". `E` is
the type of results of a run on a real case. -/
@[reducible] def Ok (ι J E : Type) : Kind → Type
  | .fit => Option Verdict
  | .ran => Option E
  | .review => Option Verdict
  | .handed => Option (Finset ι × Finset J)

instance {E : Type} [Fintype ι] [Fintype J] [Fintype E] (m : Kind) : Fintype (Ok ι J E m) := by
  cases m <;> (dsimp only [Ok]; infer_instance)

instance {E : Type} [DecidableEq E] (m : Kind) : DecidableEq (Ok ι J E m) := by
  cases m <;> (dsimp only [Ok]; infer_instance)

/-- The mass on "none due". -/
def noneDueMass {α : Type} : Option α → ℝ
  | none => 1
  | some _ => 0

/-- The mass `p` on what is due. -/
def dueMass {α : Type} (p : α → ℝ) : Option α → ℝ
  | none => 0
  | some a => p a

theorem noneDueMass_nonneg {α : Type} (d : Option α) : 0 ≤ noneDueMass d := by
  cases d <;> simp [noneDueMass]

theorem dueMass_nonneg {α : Type} {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (d : Option α) :
    0 ≤ dueMass p d := by
  cases d with
  | none => simp [dueMass]
  | some a => exact hp a

theorem sum_noneDueMass {α : Type} [Fintype α] : ∑ d : Option α, noneDueMass d = 1 := by
  rw [Fintype.sum_option]; simp [noneDueMass]

theorem sum_dueMass {α : Type} [Fintype α] (p : α → ℝ) :
    ∑ d : Option α, dueMass p d = ∑ a, p a := by
  rw [Fintype.sum_option]; simp [dueMass]

/-- The likelihoods of what comes from outside the level. -/
structure Readers (ι J E X : Type) [Fintype E] where
  /-- The reader's verdict on square `i`, given whether it fits. -/
  reader : ι → Bool → Verdict → ℝ
  reader_nonneg : ∀ i b v, 0 ≤ reader i b v
  reader_sum : ∀ i b, ∑ v, reader i b v = 1
  /-- The result of a run of what was built on a real case. -/
  ran : Finset ι → Finset J → Hidden ι X → E → ℝ
  ran_nonneg : ∀ sq js h e, 0 ≤ ran sq js h e
  ran_sum : ∀ sq js h, ∑ e, ran sq js h e = 1
  /-- A reviewer's verdict on what was built. -/
  review : Finset ι → Finset J → Hidden ι X → Verdict → ℝ
  review_nonneg : ∀ sq js h v, 0 ≤ review sq js h v
  review_sum : ∀ sq js h, ∑ v, review sq js h v = 1

namespace Readers

variable {E X : Type} [Fintype E] (Rd : Readers ι J E X)

/-- The `fit` kind: the reader's verdict on the square just added; none due
otherwise. -/
def fitA (s : BuildState ι J X) : Option Verdict → ℝ :=
  match s.1.last with
  | some i => dueMass (Rd.reader i (s.2.1 i))
  | none => noneDueMass

/-- The `ran` kind: due at the step after hand-over. -/
def ranA (s : BuildState ι J X) : Option E → ℝ :=
  if s.1.phase = .justHanded then dueMass (Rd.ran s.1.squares s.1.joinings s.2)
  else noneDueMass

/-- The `review` kind: due at the step after hand-over. -/
def reviewA (s : BuildState ι J X) : Option Verdict → ℝ :=
  if s.1.phase = .justHanded then dueMass (Rd.review s.1.squares s.1.joinings s.2)
  else noneDueMass

/-- The `handed` kind: what was built, at the step after hand-over. -/
def handedA (s : BuildState ι J X) : Option (Finset ι × Finset J) → ℝ :=
  if s.1.phase = .justHanded then
    dueMass fun b => if b = (s.1.squares, s.1.joinings) then 1 else 0
  else noneDueMass

/-- **The reader's verdict depends on the hidden state only through whether
the square just added fits.** -/
theorem fitA_due {s : BuildState ι J X} {i : ι} (h : s.1.last = some i) (v : Verdict) :
    Rd.fitA s (some v) = Rd.reader i (s.2.1 i) v := by
  simp [fitA, h, dueMass]

/-- Where no verdict is due, "none due" has probability 1. -/
theorem fitA_none {s : BuildState ι J X} (h : s.1.last = none) :
    Rd.fitA s none = 1 := by
  simp [fitA, h, noneDueMass]

theorem ranA_none {s : BuildState ι J X} (h : s.1.phase ≠ .justHanded) :
    Rd.ranA s none = 1 := by
  simp [ranA, h, noneDueMass]

theorem ranA_due {s : BuildState ι J X} (h : s.1.phase = .justHanded) (e : E) :
    Rd.ranA s (some e) = Rd.ran s.1.squares s.1.joinings s.2 e := by
  simp [ranA, h, dueMass]

/-- At the step after hand-over, the `handed` outcome is what was built, with
probability 1. -/
theorem handedA_built {s : BuildState ι J X} (h : s.1.phase = .justHanded) :
    handedA (X := X) s (some (s.1.squares, s.1.joinings)) = 1 := by
  simp [handedA, h, dueMass]

variable [Fintype ι] [Fintype J]

/-- The four kinds as one likelihood per kind. -/
def modal : Modal (BuildState ι J X) (Ok ι J E) where
  A := fun m =>
    match m with
    | .fit => Rd.fitA
    | .ran => Rd.ranA
    | .review => Rd.reviewA
    | .handed => handedA
  A_nonneg := by
    intro m s a
    cases m
    · show 0 ≤ Rd.fitA s a
      unfold fitA
      cases s.1.last with
      | some i => exact dueMass_nonneg (Rd.reader_nonneg _ _) a
      | none => exact noneDueMass_nonneg a
    · show 0 ≤ Rd.ranA s a
      unfold ranA
      split_ifs
      · exact dueMass_nonneg (Rd.ran_nonneg _ _ _) a
      · exact noneDueMass_nonneg a
    · show 0 ≤ Rd.reviewA s a
      unfold reviewA
      split_ifs
      · exact dueMass_nonneg (Rd.review_nonneg _ _ _) a
      · exact noneDueMass_nonneg a
    · show 0 ≤ handedA s a
      unfold handedA
      split_ifs
      · exact dueMass_nonneg (fun b => by split_ifs <;> norm_num) a
      · exact noneDueMass_nonneg a
  A_sum := by
    intro m s
    cases m
    · show ∑ a, Rd.fitA s a = 1
      unfold fitA
      cases s.1.last with
      | some i => exact (sum_dueMass _).trans (Rd.reader_sum _ _)
      | none => exact sum_noneDueMass
    · show ∑ a, Rd.ranA s a = 1
      unfold ranA
      split_ifs
      · rw [sum_dueMass]; exact Rd.ran_sum _ _ _
      · exact sum_noneDueMass
    · show ∑ a, Rd.reviewA s a = 1
      unfold reviewA
      split_ifs
      · rw [sum_dueMass]; exact Rd.review_sum _ _ _
      · exact sum_noneDueMass
    · show ∑ a, handedA s a = 1
      unfold handedA
      split_ifs
      · rw [sum_dueMass]; simp
      · exact sum_noneDueMass

variable [Fintype X] [DecidableEq X] [DecidableEq E]

/-- **The build trial's model**: the move acts on the partial cascade and
leaves the hidden part alone; the likelihood is the product over the four
kinds; the level starts at `start` with belief `d` about what it does not
know. -/
noncomputable def model (d : Hidden ι X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) :
    ForwardModel (BuildState ι J X) (∀ m, Ok ι J E m) (Move ι J) where
  B := kernel
  B_nonneg := fun m s s' => by unfold kernel; split_ifs <;> norm_num
  B_rowsum := fun m s => by unfold kernel; simp
  A := Rd.modal.joint
  A_nonneg := Rd.modal.joint_nonneg
  A_colsum := Rd.modal.joint_sum
  q₀ := fun s => if s.1 = start then d s.2 else 0
  q₀_nonneg := fun s => by split_ifs; exacts [d_nonneg _, le_rfl]
  q₀_sum := by
    rw [Fintype.sum_prod_type]
    simp [d_sum]

end Readers

/-! ## The join with the level that enacts -/

section Join

variable {E X S₁ : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  [Fintype ι] [Fintype J] [Fintype S₁]

/-- The kernel through which the build level reads what it receives per
kind: the marginal of its likelihood in that kind. -/
def readKernel (A : BuildState ι J X → (∀ m, Ok ι J E m) → ℝ) (s : BuildState ι J X)
    (ω : Σ m, Ok ι J E m) : ℝ :=
  marginal (A s) ω.1 ω.2

theorem readKernel_nonneg {A : BuildState ι J X → (∀ m, Ok ι J E m) → ℝ}
    (hA : ∀ s o, 0 ≤ A s o) (s : BuildState ι J X) (ω : Σ m, Ok ι J E m) :
    0 ≤ readKernel A s ω :=
  marginal_nonneg (hA s) ω.1 ω.2

/-- **A run of the build trial over the level that enacts.** The build level
takes its turns on what it receives per kind. It hands over; the level below
is the one `enact` gives for what was built, started from `setUp` of what was
built, and is run once. What that run passes up, read by `read`, is the `ran`
outcome at the step after hand-over; the `handed` outcome there is what was
built; at every other step both are "none due". The `fit` and `review`
outcomes come from outside and are not constrained here. -/
structure BuildOverEnact (x : Trial (BuildState ι J X) (∀ m, Ok ι J E m) (Move ι J) T)
    (enact : Finset ι × Finset J → Level S₁)
    (setUp : ∀ b : Finset ι × Finset J, (enact b).State × HandedDown S₁)
    (read : (S₁ → ℝ) → E → ℝ) where
  /-- What the build level receives at each step, per kind. -/
  received : ℕ → (Σ m, Ok ι J E m) → ℝ
  /-- The build level's result at each of its turns. -/
  out : Fin T → TurnOutput (Move ι J)
  yields : ∀ t : Fin T,
    x.SoftYields (readKernel x.gen.model.A) (readKernel_nonneg x.gen.model.A_nonneg)
      received t.val t.isLt (out t)
  /-- The moves taken hand over. -/
  handsOver : HandsOver fun t => (out t).action
  /-- The step after hand-over. -/
  arrive : ℕ
  arrive_le : arrive ≤ T
  arrive_spec :
    (run ((List.ofFn fun t => (out t).action).take arrive) start).phase = .justHanded
  /-- The run of the level below, on what was built. -/
  lowerRun : (enact (built fun t => (out t).action)).Run
    (setUp (built fun t => (out t).action)).1 (setUp (built fun t => (out t).action)).2
  ran_at : ∀ e : E, received arrive ⟨.ran, some e⟩ =
    read ((enact (built fun t => (out t).action)).estimate lowerRun) e
  ran_at_none : received arrive ⟨.ran, none⟩ = 0
  /-- What is received as the run result is a soft outcome. -/
  ran_nonneg : ∀ e : E,
    0 ≤ read ((enact (built fun t => (out t).action)).estimate lowerRun) e
  ran_sum : ∑ e : E, read ((enact (built fun t => (out t).action)).estimate lowerRun) e = 1
  /-- No verdict on fit is received at a step whose state has no square just
  added. -/
  fit_else : ∀ t,
    (run ((List.ofFn fun t => (out t).action).take t) start).last = none →
      ∀ d : Option Verdict, received t ⟨.fit, d⟩ = noneDueMass d
  /-- No review is received at any step but the one after hand-over. -/
  review_else : ∀ t, t ≠ arrive → ∀ d : Option Verdict,
    received t ⟨.review, d⟩ = noneDueMass d
  ran_else : ∀ t, t ≠ arrive → ∀ d : Option E,
    received t ⟨.ran, d⟩ = noneDueMass d
  handed_at : ∀ d : Option (Finset ι × Finset J), received arrive ⟨.handed, d⟩ =
    dueMass (fun b => if b = built (fun t => (out t).action) then 1 else 0) d
  handed_else : ∀ t, t ≠ arrive → ∀ d : Option (Finset ι × Finset J),
    received t ⟨.handed, d⟩ = noneDueMass d

/-- What a run built. -/
def BuildOverEnact.built' {x : Trial (BuildState ι J X) (∀ m, Ok ι J E m) (Move ι J) T}
    {enact : Finset ι × Finset J → Level S₁}
    {setUp : ∀ b : Finset ι × Finset J, (enact b).State × HandedDown S₁}
    {read : (S₁ → ℝ) → E → ℝ} (R : BuildOverEnact x enact setUp read) :
    Finset ι × Finset J :=
  built fun t => (R.out t).action

/-- **The level below is set up from what was built and nothing else**: two
runs that build the same thing run the same level below, from the same
carried state and first-state belief. This holds by the type of `lowerRun`;
it is stated so that it can be cited. -/
theorem BuildOverEnact.lower_of_built_eq
    {x : Trial (BuildState ι J X) (∀ m, Ok ι J E m) (Move ι J) T}
    {enact : Finset ι × Finset J → Level S₁}
    {setUp : ∀ b : Finset ι × Finset J, (enact b).State × HandedDown S₁}
    {read : (S₁ → ℝ) → E → ℝ} (R R' : BuildOverEnact x enact setUp read)
    (h : R.built' = R'.built') :
    enact R.built' = enact R'.built' ∧ HEq (setUp R.built') (setUp R'.built') := by
  rw [h]; exact ⟨rfl, HEq.rfl⟩

end Join

end DarkTower.AIF.CascadeBuild
