import DarkTower.WarMachine.LiveField
import DarkTower.WarMachine.SelectionMissionNeeds
import DarkTower.WarMachine.SelectionRankEvidence
import DarkTower.WarMachine.SelectionDecision
/-!
Validate the published IDs and pins, account for every mission and number
candidates in string order. Missing ranks sort last. Missing Giraffe facts
are marked and use undetermined status and zero counts. Set links stay visible.
The explanation, reading including sets, field-wide construction reading,
construction work bound and Q11 wording remain open.
-/
namespace DarkTower.WarMachine.SelectionMissionField
open LiveField SelectionMissionNeeds SelectionGOverCascades DarkTower.AIF PolicyPrecision
open R20Step (Target Candidate GiraffeFacts)
inductive Link (B : Type) where
  | none | single (b : B) | set (bs : List B)
  deriving DecidableEq
structure Row (B : Type) where
  mission : MissionRow B
  pin : Option SourcePin
  facts : Option GiraffeFacts
  rank : Option ℕ
  kind : Link B
  extra : Bool × Bool × Bool × Bool
  reach : ℚ
def Row.id {B} (x : Row B) := x.mission.id
def Row.unstated {B} (x : Row B) := x.facts.isNone
inductive Disposition (B : Type) where
  | candidate | delivered | outOfScope | waiting (b : B) | unpinned
  deriving DecidableEq
inductive Refusal where
  | duplicate (id : String) | missing (id : String) | unexpected (id : String) | pin (id : String)
  deriving DecidableEq
variable {B : Type} [DecidableEq B]
abbrev Ledger (B : Type) := List (Row B × Disposition B)
def reason (stated : B → Bool) (rs : List (Row B)) (x : Row B) : Disposition B :=
  if x.pin.isNone then .unpinned else if x.mission.delivered then .delivered
  else if !x.mission.inScope then .outOfScope
  else match x.mission.needs.find? (fun b => !(stated b ||
      rs.any (fun y => y.mission.link == some b && y.mission.delivered))) with
    | some b => .waiting b
    | none => .candidate
theorem onlyNamed (s : B → Bool) (rs : List (Row B)) (x : Row B)
    (h : reason s rs x ≠ .candidate) :
    (reason s rs x = .unpinned ∧ x.pin = none) ∨
    (reason s rs x = .delivered ∧ x.mission.delivered = true) ∨
    (reason s rs x = .outOfScope ∧ x.mission.inScope = false) ∨
    ∃ b, reason s rs x = .waiting b ∧ WaitingOn (fun a => s a) (rs.map Row.mission) x.mission b := by
  unfold reason at h ⊢
  split
  · exact .inl ⟨rfl, by simpa using ‹x.pin.isNone = true›⟩
  split
  · exact .inr (.inl ⟨rfl, by assumption⟩)
  split
  · exact .inr (.inr (.inl ⟨rfl, by simpa using ‹(!x.mission.inScope) = true›⟩))
  split
  · rename_i b eq
    refine Or.inr (Or.inr (Or.inr ⟨b, rfl, List.mem_of_find?_eq_some eq, ?_⟩))
    have hs := List.find?_some eq
    simp [Available, List.mem_map] at hs ⊢
    exact hs
  · rename_i eq; exact False.elim (h (by rw [eq]; split_ifs; rfl))
def ids (xs : List String) := xs.insertionSort (· ≤ ·)
def check (pub given : List String) : Option Refusal :=
  match (pub ++ given).find? (fun i => decide (pub.count i > 1 ∨ given.count i > 1)) with
  | some i => some (.duplicate i)
  | none => match pub.find? (· ∉ given) with
    | some i => some (.missing i)
    | none => (given.find? (· ∉ pub)).map Refusal.unexpected
def sorted (rs : List (Row B)) := rs.insertionSort (fun a b => a.id ≤ b.id)
def dispose (p : LiveFieldPublication) (rs : List (Row B)) (s : B → Bool) :
    Except Refusal (Ledger B) :=
  match check (ids p.candidates) (ids (rs.map Row.id)) with
  | some e => .error e
  | none =>
    let xs := sorted rs
    match xs.find? (fun x => x.pin != publicationSource p x.id) with
    | some x => .error (.pin x.id)
    | none => .ok (xs.map fun x => (x, reason s xs x))
theorem checked (a b : List String) (h : check a b = none) : a.Nodup ∧ b.Nodup ∧ a.Perm b := by
  unfold check at h
  split at h <;> try contradiction
  rename_i dup
  split at h <;> try contradiction
  rename_i missing
  have extra := Option.map_eq_none_iff.mp h
  have nd (i : String) (hi : i ∈ a ++ b) : a.count i ≤ 1 ∧ b.count i ≤ 1 := by
    simpa using List.find?_eq_none.mp dup i hi
  have na := List.nodup_iff_count_le_one.mpr (fun i => by
    by_cases hi : i ∈ a
    · exact (nd i (List.mem_append.mpr (.inl hi))).1
    · simp [List.count_eq_zero.mpr hi])
  have nb := List.nodup_iff_count_le_one.mpr (fun i => by
    by_cases hi : i ∈ b
    · exact (nd i (List.mem_append.mpr (.inr hi))).2
    · simp [List.count_eq_zero.mpr hi])
  exact ⟨na, nb, (List.perm_ext_iff_of_nodup na nb).mpr fun i => by
    constructor
    · intro hi; simpa using List.find?_eq_none.mp missing i hi
    · intro hi; simpa using List.find?_eq_none.mp extra i hi⟩
omit [DecidableEq B] in
theorem sortedPerm (rs : List (Row B)) : (sorted rs).Perm rs := List.perm_insertionSort _ _
omit [DecidableEq B] in
theorem canon {rs ts : List (Row B)} (h : rs.Perm ts) (nd : (rs.map Row.id).Nodup) :
    sorted rs = sorted ts := by
  let le := fun (x y : Row B) => x.id ≤ y.id
  letI : Std.Total le := ⟨fun _ _ => le_total _ _⟩
  letI : IsTrans (Row B) le := ⟨fun _ _ _ => le_trans⟩
  have pair (xs : List (Row B)) (n : (xs.map Row.id).Nodup) :
      (sorted xs).Pairwise (fun a b => a.id < b.id) := by
    have ne := List.pairwise_map.mp (((sortedPerm xs).map Row.id).nodup_iff.mpr n)
    exact ((List.pairwise_insertionSort le xs).and ne).imp fun e => lt_of_le_of_ne e.1 e.2
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => False.elim (lt_asymm a b))
    (pair rs nd) (pair ts ((h.map Row.id).nodup_iff.mp nd))
    ((sortedPerm rs).trans (h.trans (sortedPerm ts).symm))
theorem orderFree {p q : LiveFieldPublication} {rs ts : List (Row B)} (s : B → Bool)
    (hp : p.candidates.Perm q.candidates) (src : p.sources = q.sources) (hr : rs.Perm ts) :
    dispose p rs s = dispose q ts s := by
  have eq {a b : List String} (h : a.Perm b) : ids a = ids b :=
    List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
      ((List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm))
  unfold dispose
  rw [eq hp, eq (hr.map Row.id)]
  split
  · rfl
  · rename_i h
    have nd := (List.perm_insertionSort (· ≤ ·) (ts.map Row.id)).nodup_iff.mp (checked _ _ h).2.1
    rw [canon hr ((hr.map Row.id).nodup_iff.mpr nd)]
    simp only [publicationSource, src]
theorem sameDecision {p q : LiveFieldPublication} {rs ts : List (Row B)} (s : B → Bool)
    (hp : p.candidates.Perm q.candidates) (src : p.sources = q.sources) (hr : rs.Perm ts)
    {n : ℕ} (build : Ledger B → SelectionCascadeTrial.Menu n B)
    (keys : ∀ xs, SelectionDecision.Keying (build xs))
    (E : Habit (Policy (Fin n) 1))
    (β : PolicyTemperature) (stopG : ℝ) (draw : Option SelectionDraw.Draw) :
    (dispose p rs s).map (fun xs => SelectionDecision.run (build xs) (keys xs) E β stopG draw) =
    (dispose q ts s).map (fun xs => SelectionDecision.run (build xs) (keys xs) E β stopG draw) := by
  rw [orderFree s hp src hr]
def tally (xs : Ledger B) :=
  xs.countP (·.2 == .candidate) + xs.countP (·.2 == .delivered) +
  xs.countP (·.2 == .outOfScope) + xs.countP (·.2 == .unpinned) +
  xs.countP (fun x => match x.2 with | .waiting _ => true | _ => false)
theorem total {p : LiveFieldPublication} {rs : List (Row B)} {s : B → Bool} {xs : Ledger B}
    (h : dispose p rs s = .ok xs) :
    (xs.map (fun x => x.1.id)).Perm p.candidates ∧ p.candidates.Nodup ∧ tally xs = p.candidates.length := by
  unfold dispose at h
  split at h <;> try contradiction
  rename_i hc
  dsimp only at h
  split at h <;> cases h
  obtain ⟨nd, _, perm⟩ := checked _ _ hc
  have a := List.perm_insertionSort (· ≤ ·) p.candidates
  have b := List.perm_insertionSort (· ≤ ·) (rs.map Row.id)
  refine ⟨?_, a.nodup_iff.mp nd, ?_⟩
  · simp only [List.map_map, Function.comp_def]
    exact ((sortedPerm rs).map Row.id).trans (b.symm.trans (perm.symm.trans a))
  · rw [← (perm.symm.trans a).length_eq, (show (ids (rs.map Row.id)).length = _ from b.length_eq), List.length_map, ← (sortedPerm rs).length_eq]
    generalize sorted rs = ys
    generalize reason s ys = f
    induction ys with
    | nil => simp [tally]
    | cons x ys ih =>
      simp only [tally, List.map_cons, List.countP_cons, List.length_cons] at *
      cases f x <;> simp only [beq_iff_eq, reduceCtorEq, if_false, if_true, Nat.add_zero] <;> omega
def candidates (xs : Ledger B) := (xs.filter (·.2 == .candidate)).map Prod.fst
def target {n : ℕ} (i : Fin n) : Target := i.val + 1
theorem targetsInjective {n : ℕ} : Function.Injective (@target n) :=
  fun _ _ h => Fin.ext (Nat.succ.inj h)
def field (xs : Ledger B) := List.ofFn fun i : Fin (candidates xs).length =>
  (⟨target i, ((candidates xs).get i).reach⟩ : Candidate)
def atTarget (xs : Ledger B) (t : Target) := if t = 0 then none else (candidates xs)[t-1]?
def facts (xs : Ledger B) (t : Target) : SelectionFacts :=
  let x := atTarget xs t
  let g := (x.bind Row.facts).getD ⟨.undetermined, 0, 0⟩
  let a := (x.map Row.extra).getD (false, false, false, false)
  ⟨g, a.1, a.2.1, a.2.2.1, a.2.2.2⟩
def kind (xs : Ledger B) (t : Target) := ((atTarget xs t).map Row.kind).getD .none
def link (xs : Ledger B) (t : Target) := match kind xs t with
  | .single b => some b
  | _ => none
def rank (xs : Ledger B) (t : Target) := (atTarget xs t).bind Row.rank
def lastRank (xs : Ledger B) := (xs.filterMap (fun x => x.1.rank)).toFinset.sup id + 1
def rankKey (xs : Ledger B) (t : Target) := (rank xs t).getD (lastRank xs)
theorem fieldComplete (xs : Ledger B) (x : Row B) :
    (x, .candidate) ∈ xs ↔ ∃ a ∈ field xs, atTarget xs a.target = some x := by
  have eq (i : Fin (candidates xs).length) : atTarget xs (target i) = some ((candidates xs).get i) :=
    if_neg (Nat.succ_ne_zero i.val) |>.trans (List.getElem?_eq_getElem i.isLt)
  have e : x ∈ candidates xs ↔ (x, .candidate) ∈ xs := by simp [candidates]
  rw [← e, List.mem_iff_get]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, eq i⟩
  · rintro ⟨a, ha, hx⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨i, Option.some.inj ((eq i).symm.trans hx)⟩
theorem unrankedStillCandidate (xs : Ledger B) (x : Row B) (h : (x, .candidate) ∈ xs)
    (noneRank : x.rank = none) : ∃ a ∈ field xs, atTarget xs a.target = some x ∧ rank xs a.target = none := by
  obtain ⟨a, ha, hx⟩ := (fieldComplete xs x).mp h
  exact ⟨a, ha, hx, by simp [rank, hx, noneRank]⟩
theorem unrankedLast (xs : Ledger B) :
    (R20Step.applySelectionStep (fun t => (facts xs t).giraffe) (field xs)
      (SelectionRankEvidence.rankStep (rankKey xs))).Pairwise
        (fun a b => rank xs a.target = none → ∀ k, rank xs b.target = some k → False) := by
  let le := fun (a b : Candidate) => (rankKey xs a.target : ℚ) ≤ rankKey xs b.target
  letI : Std.Total le := ⟨fun _ _ => le_total _ _⟩
  letI : IsTrans Candidate le := ⟨fun _ _ _ => le_trans⟩
  apply (List.pairwise_insertionSort le (field xs)).imp_of_mem
  intro a b _ mb h ha k hb
  have hn : rankKey xs a.target ≤ rankKey xs b.target := by exact_mod_cast (show (rankKey xs a.target : ℚ) ≤ rankKey xs b.target from h)
  simp [rankKey, ha, hb, lastRank] at hn
  obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.mp hb
  have mem : (r, .candidate) ∈ xs := (fieldComplete xs r).mpr ⟨b, (List.mem_insertionSort le).mp mb, hr⟩
  have hk : k ∈ (xs.filterMap (fun x => x.1.rank)).toFinset :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, mem, e⟩)
  exact hn.not_ge (Finset.le_sup (f := id) hk)
namespace Example
def pin : SourcePin := ⟨"file", "hash"⟩
def pub : LiveFieldPublication :=
  ⟨⟨"run", "hash"⟩, ["d","c","e","a","b"], ["a","b","c","d","e"].map (·, pin)⟩
def row (id : String) (r : Option ℕ) (k : Link String) (need : List String := [])
    (done : Bool := false) : Row String :=
  ⟨⟨id, match k with | .single b => some b | _ => none, need, done, true⟩, some pin,
    r.map fun _ => ⟨.ready, 0, 0⟩, r, k, (false,false,false,false), 1⟩
def a := row "a" (some 2) (.single "x")
def b := row "b" none .none
def c := row "c" (some 1) (.set ["y","z"])
def d := row "d" (some 3) .none ["x"]
def e := row "e" (some 4) .none [] true
def rs := [d,c,e,a,b]
def s (_ : String) := false
def ledger : Ledger String := [(a,.candidate),(b,.candidate),(c,.candidate),(d,.waiting "x"),(e,.delivered)]
theorem disposed : dispose pub rs s = .ok ledger := by
  simp only [dispose, ids, sorted, pub, rs, a,b,c,d,e,row, Row.id, List.map_cons, List.map_nil,
    List.insertionSort, List.foldr_cons, List.foldr_nil, List.orderedInsert, String.le_iff_toList_le]
  rfl
theorem reversed : dispose {pub with candidates := pub.candidates.reverse} rs.reverse s = .ok ledger :=
  (orderFree (p := {pub with candidates := pub.candidates.reverse}) (q := pub) s
    (List.reverse_perm _) rfl (List.reverse_perm _)).trans disposed
theorem values : field ledger = [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩] ∧
    atTarget ledger 1 = some a ∧ atTarget ledger 2 = some b ∧ atTarget ledger 3 = some c ∧
    rankKey ledger 2 = 5 ∧ b.unstated = true ∧ (facts ledger 2).giraffe.status = .undetermined ∧
    link ledger 1 = some "x" ∧ link ledger 2 = none ∧ kind ledger 3 = .set ["y","z"] := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  simp [rankKey, rank, atTarget, candidates, ledger, lastRank, a,b,c,d,e,row]
theorem picks :
    R20Step.cascadePick [SelectionRankEvidence.rankStep (rankKey ledger)]
      (fun t => (facts ledger t).giraffe) (field ledger) = some ⟨3,1⟩ ∧
    R20Step.cascadePick [.gate (fun x => decide ((facts ledger x.target).giraffe.status = .undetermined))]
      (fun t => (facts ledger t).giraffe) (field ledger) = some ⟨2,1⟩ := by
  rw [values.1]
  have r1 : rankKey ledger 1 = 2 := rfl
  have r3 : rankKey ledger 3 = 1 := rfl
  norm_num [R20Step.cascadePick, R20Step.applySelectionCascade, R20Step.applySelectionStep,
    SelectionRankEvidence.rankStep, r1, r3, values.2.2.2.2.1, List.insertionSort, List.orderedInsert,
    show (facts ledger 1).giraffe.status = .ready from rfl, show (facts ledger 3).giraffe.status = .ready from rfl,
    show (facts ledger 2).giraffe.status = .undetermined from rfl, show R20Step.ReadinessStatus.ready ≠ .undetermined by decide]
theorem controls :
    dispose pub [d,c,e,a] s = .error (.missing "b") ∧
    dispose {pub with candidates := ["a","a"]} [a] s = .error (.duplicate "a") ∧
    dispose {pub with candidates := ["a"], sources := []} [{a with pin := none}] s =
      .ok [({a with pin := none}, .unpinned)] := by
  simp only [dispose, ids, sorted, pub, a,c,d,e,row, Row.id, List.map_cons, List.map_nil,
    List.insertionSort, List.foldr_cons, List.foldr_nil, List.orderedInsert, String.le_iff_toList_le]
  exact ⟨rfl,rfl,rfl⟩
end Example
end DarkTower.WarMachine.SelectionMissionField
