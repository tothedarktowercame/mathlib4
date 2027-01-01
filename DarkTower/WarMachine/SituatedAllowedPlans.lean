import DarkTower.WarMachine.SituatedNextMove
import DarkTower.AIF.HabitSupport
import DarkTower.AIF.StepRecord

/-! # The policies with habit weight

The policy sums in a turn and the first move of a situated trial need only
the positive support of the same habit. Keep the entire move type, including
moves with zero mass. This is a calculation with the original model and
scores, not a change to the record checker or to the trial's horizon.
-/

namespace DarkTower.WarMachine.SituatedAllowedPlans
open DarkTower.AIF PolicyPrecision PolicyRollout
open scoped Classical
noncomputable section

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {P X : Type*} [Fintype P]

def support (e : Habit P) := Finset.univ.filter fun p => 0 < e.weight p

theorem sumOnly [AddCommMonoid X] (e : Habit P) (f : P → X)
    (zero : ∀ p, e.weight p = 0 → f p = 0) :
    ∑ p ∈ support e, f p = ∑ p, f p := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ h
  exact zero p (le_antisymm (not_lt.mp (by simpa [support] using h)) (e.nonneg p))

/-- A record's indices must name every positive-weight policy exactly once. -/
theorem indexed [AddCommMonoid X] (e : Habit P) (f : P → X)
    (zero : ∀ p, e.weight p = 0 → f p = 0) {n : ℕ} (ix : Fin n ≃ ↥(support e)) :
    ∑ i, f (ix i).val = ∑ p, f p := by
  rw [← sumOnly e f zero, Finset.sum_subtype (support e) (fun _ => Iff.rfl)]
  exact Equiv.sum_comp ix (fun p => f p.val)

def normalized (β : PolicyTemperature) (e : Habit P) (F G : P → EReal) (p : P) :=
  extendedPolicyWeight β e F G p / ∑ j ∈ support e, extendedPolicyWeight β e F G j

theorem normalize (β : PolicyTemperature) (e : Habit P) (F G : P → EReal) :
    normalized β e F G = extendedPolicyPosterior β e F G := by
  funext p
  unfold normalized extendedPolicyPosterior
  rw [sumOnly e _ (by intro j h; simp [extendedPolicyWeight, h])]

theorem omitted (β : PolicyTemperature) (e : Habit P) (F G : P → EReal)
    {p : P} (h : e.weight p = 0) : normalized β e F G p = 0 := by
  simp [normalized, extendedPolicyWeight, h]

section Turn
variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] {T : ℕ} (x : Trial S O U T) (o : ℕ → O)
  (β : PolicyTemperature) (t : ℕ)

def post := normalized β x.gen.E (fun p => x.freeEnergy o p t)
  (fun p => x.expectedFreeEnergy o p t)
def prior := normalized β x.gen.E (fun _ => 0) (fun p => x.expectedFreeEnergy o p t)

theorem postEq : post x o β t = x.policyPosterior o β t := normalize ..
theorem priorEq : prior x o β t = x.policyPrior o β t := normalize ..

def error := x.betaPrior.beta - β.beta + ∑ p ∈ support x.gen.E,
  ((post x o β t p).toReal - (prior x o β t p).toReal) * (x.expectedFreeEnergy o p t).toReal

theorem errorEq : error x o β t = x.precisionError o β t := by
  unfold error Trial.precisionError
  rw [sumOnly x.gen.E _ (by
    intro p h
    simp [post, prior, omitted _ _ _ _ h]), postEq, priorEq]

/-- This also covers the smoothed estimate used in a stopping test and
the weighted prediction of the next state, with their own per-policy terms. -/
theorem weighted (F G : P → EReal) (e : Habit P) (f : P → ℝ) :
    (∑ p ∈ support e, (normalized β e F G p).toReal * f p) =
      ∑ p, (extendedPolicyPosterior β e F G p).toReal * f p := by
  rw [sumOnly e _ (by intro p hp; simp [omitted _ _ _ _ hp]), normalize]

theorem softError (bel : Policy U T → ℕ → Option (Belief S)) (F : Policy U T → ℕ → EReal) :
    let G := fun p => x.gFrom bel p t
    x.betaPrior.beta - β.beta + (∑ p ∈ support x.gen.E,
      ((normalized β x.gen.E (fun q => F q t) G p).toReal -
       (normalized β x.gen.E (fun _ => 0) G p).toReal) * (G p).toReal) =
      x.precisionErrorFrom bel F β t := by
  intro G
  rw [sumOnly x.gen.E _ (by intro p hp; simp [omitted _ _ _ _ hp]), normalize, normalize]
  rfl

variable [DecidableEq U]

def mass (ht : t < T) (u : U) := ∑ p ∈ support x.gen.E,
  if p ⟨t, ht⟩ = u then post x o β t p else 0

theorem massEq (ht : t < T) : mass x o β t ht = x.actionMass o β t ht := by
  funext u
  unfold mass Trial.actionMass
  rw [sumOnly x.gen.E _ (by intro p h; simp [post, omitted _ _ _ _ h]), postEq]

def selects (ht : t < T) (u : U) := ∀ v, mass x o β t ht v ≤ mass x o β t ht u

theorem selectEq (ht : t < T) : selects x o β t ht = x.Selects o β t ht := by
  unfold selects Trial.Selects
  rw [massEq]

theorem yields (ht : t < T) (r : TurnOutput U) :
    (error x o r.temperature t = 0 ∧ selects x o r.temperature t ht r.action) ↔
      x.Yields o t ht r := by rw [errorEq, selectEq]; rfl

end Turn

section Record
variable {nP nS nO nU H : ℕ} {r : StepRecord nP nS nO nU H} {ε : ℝ}

/-- The recorded prior and posterior vanish off the habit support even
at nonzero tolerance. A positive habit need not make a policy Live. -/
theorem recordSums (h : r.PosteriorValid ε) :
    let e : Habit (Fin nP) := ⟨fun p => (r.E p).value, h.habit_nonneg⟩
    (∀ f : Fin nP → ℝ, (∑ p ∈ support e, r.posterior p * f p) = ∑ p, r.posterior p * f p) ∧
    (∀ f : Fin nP → ℝ, (∑ p ∈ support e, r.policyPrior p * f p) = ∑ p, r.policyPrior p * f p) ∧
    (∑ p ∈ support e, (r.posterior p - r.policyPrior p) * r.G p) =
      ∑ p, (r.posterior p - r.policyPrior p) * r.G p ∧
    ∀ (ht : r.step.val < H) u,
      (∑ p ∈ support e, if r.policy p ⟨r.step.val, ht⟩ = u then r.posterior p else 0) =
        r.actionMass ht u := by
  intro e
  have zero (p) (hp : e.weight p = 0) : r.posterior p = 0 ∧ r.policyPrior p = 0 := by
    have no : ¬r.Live p := fun l => (ne_of_gt l.2) hp
    exact ⟨h.posterior_none p (by simpa using mt (h.logPosterior_iff p).mp no),
      h.prior_none p (by simpa using mt (h.logPrior_iff p).mp no)⟩
  refine ⟨fun f => sumOnly e _ ?_, fun f => sumOnly e _ ?_, sumOnly e _ ?_,
    fun ht u => sumOnly e _ ?_⟩ <;> intro p hp <;> simp [(zero p hp).1, (zero p hp).2]

end Record

section Listing
open CascadeBuild
variable {A : Type} [DecidableEq A] {T : ℕ} (good : Finset A → Finset Empty → Prop)

private theorem suffix {l : List (Move A Empty)} {p : Partial A Empty}
    (h : Tidy l p) (hp : p.phase ≠ .building) : l = List.replicate l.length .handOver := by
  induction l generalizing p with
  | nil => rfl
  | cons m l ih =>
    rw [tidy_cons] at h
    cases m with
    | addJoining j => exact j.elim
    | addSquare i => exact (hp h.1.1).elim
    | handOver =>
      rw [List.length_cons, List.replicate_succ, ih h.2 (by rw [step_of_not_building hp]; simp), List.length_replicate]

private theorem shape {l : List (Move A Empty)} {p : Partial A Empty}
    (h : Tidy l p) (hp : p.phase = .building) (done : (run l p).phase ≠ .building) :
    ∃ (xs : List A) (n : ℕ), l = xs.map Move.addSquare ++ List.replicate (n+1) .handOver ∧
      xs.Nodup ∧ ∀ i ∈ xs, i ∉ p.squares := by
  induction l generalizing p with
  | nil => exact (done hp).elim
  | cons m l ih =>
    rw [tidy_cons] at h
    rw [run_cons] at done
    cases m with
    | addJoining j => exact j.elim
    | handOver =>
      refine ⟨[], l.length, ?_, by simp, by simp⟩
      rw [List.replicate_succ, suffix h.2 (by rw [step_handOver hp]; simp), List.length_replicate]
      rfl
    | addSquare i =>
      obtain ⟨xs, n, eq, nd, new⟩ := ih h.2 (by rw [step_addSquare hp]) done
      rw [step_addSquare h.1.1] at new
      refine ⟨i::xs, n, by rw [eq]; rfl, List.nodup_cons.mpr ⟨fun hi => ?_, nd⟩, ?_⟩
      · exact new i hi (by simp)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact h.1.2
        · exact fun old => new j hj (Finset.mem_insert_of_mem old)

def moves (T : ℕ) (xs : List A) : List (Move A Empty) :=
  xs.map Move.addSquare ++ List.replicate (T-xs.length) .handOver

theorem form (π : Policy (Move A Empty) T) :
    Allowable good π ↔ ∃ xs : List A, xs.Nodup ∧ xs.length < T ∧ good xs.toFinset ∅ ∧
      List.ofFn π = moves T xs := by
  have result (xs : List A) (lt : xs.length < T) (eq : List.ofFn π = moves T xs) :
      built π = (xs.toFinset, ∅) ∧ HandsOver π := by
    obtain ⟨n, hn⟩ : ∃ n, T-xs.length = n+1 := ⟨T-xs.length-1, by omega⟩
    have a := run_addSquares (J := Empty) xs start rfl
    have b := run_of_not_building (List.replicate n .handOver)
      (step .handOver (run (xs.map Move.addSquare) start)) (by rw [step_handOver a.2.2]; simp)
    rw [step_handOver a.2.2] at b
    simp only [built, HandsOver, stateOf, eq, moves, hn, List.replicate_succ, run_append, run_cons,
      step_handOver a.2.2]
    refine ⟨?_, b.2.2⟩
    rw [b.1, b.2.1, a.1, a.2.1]
    rw [show (start : Partial A Empty).squares = ∅ from rfl, Finset.empty_union]
    rfl
  constructor
  · intro h
    obtain ⟨xs, n, eq, nd, _⟩ := shape h.2.1 rfl h.1
    have size := congrArg List.length eq
    simp at size
    have lt : xs.length < T := by omega
    have e : List.ofFn π = moves T xs := by rw [moves, eq, show T-xs.length = n+1 by omega]
    exact ⟨xs, nd, lt, by simpa [(result xs lt e).1] using h.2.2, e⟩
  · rintro ⟨xs, nd, lt, g, e⟩
    refine ⟨(result xs lt e).2, ?_, by rw [(result xs lt e).1]; exact g⟩
    rw [e, moves, tidy_append]
    exact ⟨tidy_addSquares xs nd start rfl (by simp [start]), tidy_replicate_handOver _ _⟩

variable [Fintype A]

/-- Generate only subsets smaller than the horizon. Test the final set,
then take its permutations and pad each with hand-overs. -/
def orders (T : ℕ) : Finset (List A) :=
  (Finset.range T).biUnion fun k =>
    ((Finset.univ.powersetCard k).filter (fun s => good s ∅)).biUnion fun s =>
      s.toList.permutations.toFinset

theorem listed (xs : List A) :
    xs ∈ orders good T ↔ xs.Nodup ∧ xs.length < T ∧ good xs.toFinset ∅ := by
  simp only [orders, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    Finset.mem_powersetCard, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨k, lt, s, ⟨⟨_, rfl⟩, g⟩, perm⟩
    exact ⟨perm.nodup_iff.mpr s.nodup_toList, by simpa [perm.length_eq], by
      rw [List.toFinset_eq_of_perm _ _ perm, Finset.toList_toFinset]; exact g⟩
  · rintro ⟨nd, lt, g⟩
    exact ⟨xs.length, lt, xs.toFinset, ⟨⟨Finset.subset_univ _, List.toFinset_card_of_nodup nd⟩, g⟩,
      (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr (by simp)⟩

theorem exactList (e : Habit (Policy (Move A Empty) T))
    (ok : ∀ π, 0 < e.weight π ↔ Allowable good π) (π : Policy (Move A Empty) T) :
    π ∈ support e ↔ List.ofFn π ∈ (orders good T).image (moves T) := by
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, ok, form, Finset.mem_image, listed]
  exact ⟨fun ⟨xs, a, b, c, d⟩ => ⟨xs, ⟨a, b, c⟩, d.symm⟩,
    fun ⟨xs, ⟨a, b, c⟩, d⟩ => ⟨xs, a, b, c, d.symm⟩⟩

end Listing

section Click
open CascadeBuild SituatedNextMove
open LifecycleClick (Action ViewOn SavedOn delivered finish)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry InHand requests)
variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V) {T : ℕ} (ht : 2 ≤ T)

def habit (x : SituatedFitRow.ModelTrial V A T) := x.gen.E
def policies (x : SituatedFitRow.ModelTrial V A T) := support (habit x)

def firstOnly (x : SituatedFitRow.ModelTrial V A T) :=
  mass x (fun _ => (((finish s, start), none, none), none)) x.betaPrior 0 (by omega)

def firstFull (x : SituatedFitRow.ModelTrial V A T) :=
  x.actionMass (fun _ => (((finish s, start), none, none), none)) x.betaPrior 0 (by omega)

theorem firstMass (x : SituatedFitRow.ModelTrial V A T) :
    firstOnly s ht x = firstFull s ht x := massEq ..

def tiedOnly (x : SituatedFitRow.ModelTrial V A T) :=
  Finset.univ.filter (selects x (fun _ => (((finish s, start), none, none), none))
    x.betaPrior 0 (by omega))

theorem tiedEq (x : SituatedFitRow.ModelTrial V A T) :
    tiedOnly s ht x = tied s ht x := by rw [tiedOnly, selectEq]; rfl

def winnersOnly (hand : InHand c fits s) : Finset (Option Action) :=
  if extra c s ≠ [] then
    (tiedOnly s ht (SituatedSplitRow.trial c s fits ht hand (extra c s))).image
      (translate (extendedAction fits (requests c s) (extra c s).toFinset))
  else match SituatedFitRow.trial c fits s ht hand with
  | .inl t => (tiedOnly s ht t).image (translate (typing fits))
  | .inr t => (tiedOnly s ht t).image (translate (Sum.elim (typing fits) (fun i => .fitRow i.val)))

theorem winnersEq (hand : InHand c fits s) :
    winnersOnly c fits s ht hand = winners c fits s ht hand := by
  unfold winnersOnly winners ordinaryWinners
  by_cases plain : extra c s = []
  case neg => simp only [if_neg plain,if_pos (show extra c s ≠ [] from plain),tiedEq]
  rw [if_neg (not_not.mpr plain),if_pos plain]
  cases SituatedFitRow.trial c fits s ht hand <;> simp only [winnersFor, tiedEq]

def chooseOnly (hand : InHand c fits s) : Action :=
  if delivered s then .done else
    (first (ordered c s) ((winnersOnly c fits s ht hand).biUnion fun u =>
      match u with | none => ∅ | some a => {a})).getD (handOver c s)

theorem chooseEq (hand : InHand c fits s) :
    chooseOnly c fits s ht hand = choose c fits s ht hand := by
  rw [chooseOnly, winnersEq]; rfl

theorem missionList (Q : EndPrediction V (SituatedMissionTrial.I fits) Empty)
    (π : SituatedMissionTrial.Plan fits T) :
    π ∈ support (SituatedMissionTrial.trial c fits s Q ht).gen.E ↔
      List.ofFn π ∈ (orders (SituatedMissionTrial.allowed c fits s) T).image (moves T) :=
  exactList _ _ (SituatedMissionTrial.supported c fits s Q ht) π

theorem expandedList (rs : Finset String) (π : Policy (Move (Entry fits rs) Empty) T) :
    π ∈ policies (SituatedFitRow.expanded c fits s rs ht) ↔
      List.ofFn π ∈ (orders (SituatedFitRow.allowed c fits s rs) T).image (moves T) :=
  exactList _ _ (SituatedFitRow.supported c fits s rs ht) π

theorem nonempty (Q : EndPrediction V (SituatedMissionTrial.I fits) Empty) (rs : Finset String) :
    (support (SituatedMissionTrial.trial c fits s Q ht).gen.E).Nonempty ∧
    (policies (SituatedFitRow.expanded c fits s rs ht)).Nonempty := by
  constructor
  · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (SituatedMissionTrial.supported c fits s Q ht _).mpr
        (SituatedMissionTrial.handAllowed c fits s ht)⟩⟩
  · obtain ⟨π, h, _⟩ := exists_allowable_built (T := T) (good := SituatedFitRow.allowed c fits s rs)
      ∅ ∅ (by simp [SituatedFitRow.allowed]) (by simp; omega)
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (SituatedFitRow.supported c fits s rs ht π).mpr h⟩⟩

end Click

section Count
open CascadeBuild
variable {A : Type} [Fintype A] [DecidableEq A] (a b : A)
  (ne : a ≠ b) (all : ∀ i, i = a ∨ i = b)

include ne all in
theorem count (e : Habit (Policy (Move A Empty) 3))
    (ok : ∀ π, 0 < e.weight π ↔ Allowable (fun _ _ => True) π) :
    Fintype.card (Policy (Move A Empty) 3) = 27 ∧ (support e).card = 5 := by
  constructor
  · have u : (Finset.univ : Finset A) = {a, b} := by ext i; simp [all i]
    have n : Fintype.card A = 2 := by rw [← Finset.card_univ, u]; simp [ne]
    rw [Fintype.card_fun]
    have m : Fintype.card (Move A Empty) = 3 := by
      let eq : Move A Empty ≃ Option (A ⊕ Empty) :=
        { toFun := fun
            | .addSquare i => some (.inl i)
            | .addJoining j => some (.inr j)
            | .handOver => none
          invFun := fun
            | some (.inl i) => .addSquare i
            | some (.inr j) => .addJoining j
            | none => .handOver
          left_inv := by rintro (_|_|_) <;> rfl
          right_inv := by rintro (_|(_|_)) <;> rfl }
      rw [Fintype.card_congr eq]
      simp [n]
    simp [m]
  · let h : Move A Empty := .handOver
    let x : Move A Empty := .addSquare a
    let y : Move A Empty := .addSquare b
    have eq : (support e).image List.ofFn =
        { [h, h, h], [x, h, h], [y, h, h], [x, y, h], [y, x, h] } := by
      ext l
      simp only [Finset.mem_image, support, Finset.mem_filter, Finset.mem_univ, true_and, ok,
        form, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨π, ⟨xs, nd, lt, p⟩, eq⟩
        rw [← eq, p]
        match xs with
        | [] => exact Or.inl rfl
        | [i] =>
          rcases all i with rfl|rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        | [i, j] =>
          rcases all i with rfl|rfl <;> rcases all j with rfl|rfl
          · simp at nd
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · simp at nd
        | _::_::_::_ => simp at lt; omega
      · have mk (xs : List A) (nd : xs.Nodup) (lt : xs.length < 3) :
            ∃ π : Policy (Move A Empty) 3, (∃ ys : List A, ys.Nodup ∧ ys.length < 3 ∧
              List.ofFn π = moves 3 ys) ∧ List.ofFn π = moves 3 xs := by
          have size : (moves 3 xs).length = 3 := by simp [moves]; omega
          obtain ⟨π, p⟩ : ∃ π : Policy (Move A Empty) 3, List.ofFn π = moves 3 xs := by
            generalize moves 3 xs = z at size ⊢
            generalize 3 = k at size ⊢
            subst k
            exact ⟨z.get, List.ofFn_get _⟩
          exact ⟨π, ⟨xs, nd, lt, p⟩, p⟩
        rintro (rfl|rfl|rfl|rfl|rfl)
        · exact mk [] (by simp) (by simp)
        · exact mk [a] (by simp) (by simp)
        · exact mk [b] (by simp) (by simp)
        · exact mk [a, b] (by simp [ne]) (by simp)
        · exact mk [b, a] (by simp [Ne.symm ne]) (by simp)
    rw [← Finset.card_image_of_injective _ List.ofFn_injective, eq]
    simp [h, x, y, ne, Ne.symm ne]

end Count

namespace Example
open CascadeBuild SituatedFitRow SituatedFitRow.Example
open LifecycleFirstFit.Example (input)
open LifecycleStart (row)

abbrev MixedRequests := requests view mixed
abbrev A := Entry catalogue MixedRequests
def a : A := .inl ⟨0, by decide⟩
def b : A := .inr ⟨"other", by simp [MixedRequests, twoEntries.1]⟩

theorem entries (i : A) : i = a ∨ i = b := by
  cases i with
  | inl i => left; fin_cases i; rfl
  | inr i =>
    right
    have mem := i.property
    change i.val ∈ requests view mixed at mem
    rw [twoEntries.1] at mem
    exact congrArg Sum.inr (Subtype.ext (Finset.mem_singleton.mp mem))

theorem valueA : SituatedFitRow.yields catalogue mixed MixedRequests a = {2} := by
  change SituatedMissionTrial.credit mixed (catalogue.get ⟨0,by decide⟩).1 = _
  rw [SituatedMissionTrial.full]
  · rfl
  · simp [LifecycleClick.missing,mixed,catalogue,LifecycleFirstFit.Example.alt,LifecycleFirstFit.Example.pattern]

theorem both (sq : Finset A) (js : Finset Empty) : allowed view catalogue mixed MixedRequests sq js := by
  constructor
  · intro i _
    fin_cases i
    exact ⟨row input, mixedEligible⟩
  · intro i _ j _
    rcases entries i with rfl|rfl <;> rcases entries j with rfl|rfl
    · exact fun _ => rfl
    · rintro (h|h)
      · exact ((by decide : "initial" ≠ "other") h).elim
      · rw [valueA] at h; exact ((by decide : ({2} : Finset (Fin 3)) ≠ {1}) h).elim
    · rintro (h|h)
      · exact ((by decide : "other" ≠ "initial") h).elim
      · rw [valueA] at h; exact ((by decide : ({1} : Finset (Fin 3)) ≠ {2}) h).elim
    · exact fun _ => rfl

abbrev x := expanded view catalogue mixed MixedRequests (T := 3) (by decide)

theorem sizes : Fintype.card (Policy (Move A Empty) 3) = 27 ∧ (policies x).card = 5 :=
  count a b (by simp [a, b]) entries (habit x) fun π => by
    change 0 < weights x π ↔ _
    rw [supported]
    exact ⟨fun h => ⟨h.1, h.2.1, trivial⟩, fun h => ⟨h.1, h.2.1, both _ _⟩⟩

theorem runExample :
    firstOnly mixed (by decide) x = firstFull mixed (by decide) x ∧
    tiedOnly mixed (T := 3) (by decide) x = SituatedNextMove.tied mixed (by decide) x ∧
    chooseOnly view catalogue mixed (T := 3) (by decide) mixedFits =
      SituatedNextMove.choose view catalogue mixed (T := 3) (by decide) mixedFits :=
  ⟨firstMass mixed (by decide) x, tiedEq .., chooseEq ..⟩

end Example
end
end DarkTower.WarMachine.SituatedAllowedPlans
