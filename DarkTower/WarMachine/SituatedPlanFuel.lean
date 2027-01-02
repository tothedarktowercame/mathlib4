import DarkTower.WarMachine.PlanSearch
import DarkTower.WarMachine.SituatedChancesChoiceCore
import DarkTower.WarMachine.SituatedNoReturn
import DarkTower.WarMachine.SituatedMove

/-!
# Fuel for one decision inside a click

Item 72(a–d). A caller supplies fresh fuel for each choice. A unit buys
one complete plan comparison. The last plan counts as completion even
at zero. With plans left, use a winning attempt in the hole trial or
return the open rows. No tie costs another unit.

Use SituatedNextMove's three trials, with their own initial reading,
preference, uniform habit on allowed plans and zero novelty. Assume the
same horizon (at least two), save and catalogue as the ordinary choice.
There is no assumption on a minimum gain for splits. Generation of a
list is separate from the comparisons paid for here.
-/
namespace DarkTower.WarMachine.SituatedPlanFuel
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open LifecycleClick (Action ViewOn SavedOn finish delivered)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (ModelTrial InHand requests)
open SituatedNextMove (ordered first holeTies extra typing translate extendedAction)
open SituatedAllowedPlans (moves orders)
open scoped Classical ENNReal
noncomputable section

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  {T : ℕ} (ht : 2 ≤ T)

abbrev Plan (A : Type) (T : ℕ) := Policy (Move A Empty) T

section Total
open SituatedNoReturn (seen G weight)

variable (s : SavedOn V) (x : ModelTrial V A T)
  (q : EndPrediction V A Empty)

/-- Before any square there is no verdict due. Replacing the reviewer law
therefore leaves the probability of the opening observation equal to one. -/
theorem firstReadWithReview (review : Option SituatedChancesChoice.ReviewLaw)
    (hm : x.gen.model = SituatedNoReturn.model (finish s) q) :
    let t := SituatedChancesChoice.readTrial review x
    ExactBeliefTrajectory.observationProbability t.gen.model.A noTransition
      (seen (A := A) (finish s) 0) t.gen.model.q₀ = 1 := by
  cases review with
  | none => simpa only [SituatedChancesChoice.readTrial, hm] using
      SituatedNoReturn.firstRead (finish s) q
  | some law =>
    dsimp only [SituatedChancesChoice.readTrial]
    rw [ExactBeliefTrajectory.observationProbability, predictedState_noTransition]
    have same (z : SituatedTypingChoice.S V A Empty) :
        law.likelihood z (seen (finish s) 0) * x.gen.model.q₀ z = x.gen.model.q₀ z := by
      rw [hm]
      have shape : (SituatedNoReturn.model (finish s) q).q₀ z =
          (if z.1 = finish s ∧ z.2.2.1 = start then
            SituatedTypingChoice.stay.mass start (finish s) z.2.1 *
              SituatedMissionTrial.Provisional.hidden z.2.2.2 else 0) := rfl
      rw [shape]
      split_ifs with h
      · have read : law.likelihood z (seen (finish s) 0) = 1 := by
          simp [SituatedChancesChoice.ReviewLaw.likelihood, SituatedChancesChoice.ReviewLaw.verdict,
            Readers.situatedOpenA, Readers.fitA, Readers.reviewA, seen, start, noneDueMass,
            SituatedBuildState.start, SituatedBuildState.build, h.1, h.2]
        rw [read,one_mul]
      · exact mul_zero _
    simp_rw [same]
    exact x.gen.model.q₀_sum

/-- The positive canonical preference rules out infinite risk at every
step. At the start we need only the probability of the received reading,
so this also applies to a normalized learned verdict channel. -/
theorem finiteAtRead
    (read : ExactBeliefTrajectory.observationProbability x.gen.model.A noTransition
      (seen (A := A) (finish s) 0) x.gen.model.q₀ = 1)
    (hc : x.gen.C = SituatedTypingChoice.preference (SituatedMissionTrial.wanted s))
    (hn : x.novelty = fun _ _ => 0) (p : Plan A T) :
    G x (finish s) p ≠ ⊥ ∧ G x (finish s) p ≠ ⊤ := by
  have canon : x.gen.C.IsCanonical := hc.symm ▸ SituatedTypingChoice.preferenceSum _
  refine ⟨SituatedNoReturn.finiteG _ _ canon hn p,?_⟩
  have cpos (n : ℕ) (o : SituatedTypingChoice.O V A Empty) : 0 < (x.gen.C.shift 0).mass n o := by
    rw [Preference.shift,hc]
    exact div_pos (canonicalPlan_pos _ _ o.1) (by norm_num)
  unfold G Trial.expectedFreeEnergy
  cases h : x.beliefUnder (seen (finish s)) p 0 with
  | none =>
    rw [Trial.beliefUnder,bayesUpdate_eq_none_iff] at h
    change ExactBeliefTrajectory.observationProbability x.gen.model.A noTransition
      (seen (A := A) (finish s) 0) x.gen.model.q₀ = 0 at h
    exact (one_ne_zero (read.symm.trans h)).elim
  | some b =>
    simp only [dif_pos x.horizon_pos, Trial.noveltyFrom, Trial.noveltyStep, hn,
      mul_zero, Finset.sum_const_zero, EReal.coe_zero, sub_zero, DarkTower.AIF.expectedFreeEnergy]
    intro bad
    obtain ⟨i,hi⟩ := (horizonEFE_eq_top_iff _ _ _ _ (x.gen.C.shift 0).nonneg
      (fun n => canon (0+n))).mp bad
    unfold stepRisk at hi
    split at hi
    · rename_i zero
      obtain ⟨o,_,e⟩ := zero
      exact (cpos _ o).ne' e
    · simp at hi

theorem finite (hm : x.gen.model = SituatedNoReturn.model (finish s) q)
    (hc : x.gen.C = SituatedTypingChoice.preference (SituatedMissionTrial.wanted s))
    (hn : x.novelty = fun _ _ => 0) (p : Plan A T) :
    G x (finish s) p ≠ ⊥ ∧ G x (finish s) p ≠ ⊤ :=
  finiteAtRead s x (hm.symm ▸ SituatedNoReturn.firstRead (finish s) q) hc hn p

theorem totalAtRead
    (read : ExactBeliefTrajectory.observationProbability x.gen.model.A noTransition
      (seen (A := A) (finish s) 0) x.gen.model.q₀ = 1)
    (hc : x.gen.C = SituatedTypingChoice.preference (SituatedMissionTrial.wanted s))
    (hn : x.novelty = fun _ _ => 0)
    (live : ∃ p, 0 < x.gen.E.weight p) :
    (∑ p, weight x (finish s) p) ≠ 0 ∧ (∑ p, weight x (finish s) p) ≠ ⊤ := by
  have f := SituatedNoReturn.zeroFRead x (finish s) read
  obtain ⟨p,hp⟩ := live
  exact PlanSearch.total _ _ _ _ (fun j => by rw [f]; simp)
    (fun j => (finiteAtRead s x read hc hn j).1)
    ⟨p,hp,by rw [f]; simp,(finiteAtRead s x read hc hn p).2⟩

theorem total (hm : x.gen.model = SituatedNoReturn.model (finish s) q)
    (hc : x.gen.C = SituatedTypingChoice.preference (SituatedMissionTrial.wanted s))
    (hn : x.novelty = fun _ _ => 0)
    (live : ∃ p, 0 < x.gen.E.weight p) :
    (∑ p, weight x (finish s) p) ≠ 0 ∧ (∑ p, weight x (finish s) p) ≠ ⊤ :=
  totalAtRead s x (hm.symm ▸ SituatedNoReturn.firstRead (finish s) q) hc hn live

variable (c : ViewOn V) (l : Catalogue V) (hand : InHand c l s)

theorem missionTotal (Q : EndPrediction V (SituatedMissionTrial.I l) Empty) :
    let t := SituatedMissionTrial.trial c l s Q ht
    (∑ p, weight t (finish s) p) ≠ 0 ∧ (∑ p, weight t (finish s) p) ≠ ⊤ :=
  total s _ Q rfl rfl rfl ⟨_,(SituatedMissionTrial.supported c l s Q ht _).mpr
    (SituatedMissionTrial.handAllowed c l s ht)⟩

theorem requestTotal (rs : Finset String) :
    let t := SituatedFitRow.expanded c l s rs ht
    (∑ p, weight t (finish s) p) ≠ 0 ∧ (∑ p, weight t (finish s) p) ≠ ⊤ := by
  obtain ⟨π,h,_⟩ := exists_allowable_built (T := T) (good := SituatedFitRow.allowed c l s rs)
    ∅ ∅ (by simp [SituatedFitRow.allowed]) (by simp; omega)
  exact total s _ (SituatedFitRow.prediction c l s rs) rfl rfl rfl
    ⟨π,(SituatedFitRow.supported c l s rs ht _).mpr h⟩

theorem splitTotal (ps : List (SituatedSplitRow.Candidate V)) :
    let t := SituatedSplitRow.trial c s l ht hand ps
    (∑ p, weight t (finish s) p) ≠ 0 ∧ (∑ p, weight t (finish s) p) ≠ ⊤ := by
  obtain ⟨π,h,_⟩ := exists_allowable_built (T := T)
    (good := SituatedSplitRow.allowed c s l (requests c s) ps.toFinset)
    ∅ ∅ (by simp [SituatedSplitRow.allowed]) (by simp; omega)
  exact total s _ (SituatedSplitRow.prediction c s l (requests c s) ps.toFinset)
    rfl rfl rfl ⟨π,(SituatedSplitRow.supported c s l _ _ ht _).mpr h⟩

end Total

section Listing
variable (good : Finset A → Finset Empty → Prop)

/-- Take the sublists of the entry list in List.sublists order, keep
those shorter than T that pass good, then take each one's permutations
in List.permutations order and pad with hand-over. Only an unfinished scan
depends on this order. The choice still uses SituatedNextMove.ordered. -/
def sequences (T : ℕ) (xs : List A) : List (List A) :=
  (xs.sublists.filter fun l => decide (l.length < T ∧ good l.toFinset ∅)).flatMap
    List.permutations

theorem sequencesExact (xs : List A) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) (l : List A) :
    l ∈ sequences good T xs ↔ l ∈ orders good T := by
  rw [SituatedAllowedPlans.listed]
  simp only [sequences,List.mem_flatMap,List.mem_filter,List.mem_sublists,
    decide_eq_true_eq,List.mem_permutations]
  constructor
  · rintro ⟨ys,⟨sub,lt,ok⟩,perm⟩
    exact ⟨perm.nodup_iff.mpr (nd.sublist sub),perm.length_eq.trans_lt lt,
      by rw [List.toFinset_eq_of_perm _ _ perm]; exact ok⟩
  · rintro ⟨nd',lt,ok⟩
    obtain ⟨ys,perm,sub⟩ := nd'.subperm (fun i _ => all i)
    refine ⟨ys,⟨sub,perm.length_eq ▸ lt,?_⟩,perm.symm⟩
    rw [List.toFinset_eq_of_perm _ _ perm]
    exact ok

def padded (T : ℕ) (l : List A) : Plan A T :=
  fun i => ((moves T l)[i.val]?).getD .handOver

omit [Fintype A] [DecidableEq A] in
theorem padding (l : List A) (lt : l.length < T) :
    List.ofFn (padded T l) = moves T l := by
  have n : (moves T l).length = T := by simp [moves]; omega
  apply List.ext_getElem
  · simp [n]
  · intro i hi hj
    rw [List.getElem_ofFn]
    simp [padded,List.getElem?_eq_getElem hj]

omit [Fintype A] [DecidableEq A] in
theorem unpad (l r : List A) (eq : moves T l = moves T r) : l = r := by
  have h := congrArg (List.filterMap (fun m : Move A Empty => match m with
    | .addSquare a => some a | _ => none)) eq
  let f := fun m : Move A Empty => match m with
    | .addSquare a => some a | _ => none
  have clean (xs : List A) : (moves T xs).filterMap f = xs := by
    have pad (k : ℕ) : (List.replicate k .handOver).filterMap f = [] := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ]; exact ih
    rw [moves,List.filterMap_append,pad,List.append_nil]
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (x :: ·) ih
  change (moves T l).filterMap f = (moves T r).filterMap f at h
  rw [clean,clean] at h
  exact h

def plans (T : ℕ) (xs : List A) :=
  ((sequences good T xs).map (padded T)).dedup

omit [Fintype A] in
theorem distinct (xs : List A) : (plans good T xs).Nodup := List.nodup_dedup _

theorem exactPlans (xs : List A) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) (p : Plan A T) :
    p ∈ plans good T xs ↔ Allowable good p := by
  rw [SituatedAllowedPlans.form]
  simp only [plans,List.mem_dedup,List.mem_map,sequencesExact good xs nd all,
    SituatedAllowedPlans.listed]
  constructor
  · rintro ⟨l,⟨h,lt,g⟩,rfl⟩
    exact ⟨l,h,lt,g,padding l lt⟩
  · rintro ⟨l,h,lt,g,eq⟩
    exact ⟨l,⟨h,lt,g⟩,List.ofFn_injective ((padding l lt).trans eq.symm)⟩

theorem coverage (xs : List A) (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (e : Habit (Plan A T)) (ok : ∀ p, 0 < e.weight p ↔ Allowable good p) :
    ∀ p, p ∈ plans good T xs ↔ 0 < e.weight p :=
  fun p => (exactPlans good xs nd all p).trans (ok p).symm

theorem lengthEq (xs : List A) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    (plans good T xs).length = (orders good T).card := by
  rw [← List.toFinset_card_of_nodup (distinct (T := T) good xs)]
  have eq : (plans good T xs).toFinset = (orders good T).image (padded T) := by
    ext p
    simp [plans,sequencesExact good xs nd all]
  rw [eq,Finset.card_image_iff]
  intro l hl r hr h
  apply unpad (T := T)
  rw [← padding l ((SituatedAllowedPlans.listed _ _).mp hl).2.1,
    ← padding r ((SituatedAllowedPlans.listed _ _).mp hr).2.1,h]

/-- Number of ordered selections of fewer than T distinct entries. -/
def ceiling (k T : ℕ) := ∑ j ∈ Finset.range T, k.choose j * j.factorial

theorem allOrders :
    (orders (A := A) (fun _ _ => True) T).card = ceiling (Fintype.card A) T := by
  let f := fun s : Finset A => s.toList.permutations.toFinset
  have size (s : Finset A) (l : List A) (h : l ∈ f s) :
      l.toFinset = s ∧ l.length = s.card := by
    have e := List.mem_permutations.mp (List.mem_toFinset.mp h)
    exact ⟨by rw [List.toFinset_eq_of_perm _ _ e,Finset.toList_toFinset],by simp [e.length_eq]⟩
  have inner (j : ℕ) :
      ((Finset.univ.powersetCard j).biUnion f).card = (Fintype.card A).choose j * j.factorial := by
    rw [Finset.card_biUnion]
    · rw [← Finset.card_univ,← Finset.card_powersetCard]
      apply Finset.sum_const_nat
      intro s hs
      rw [show (f s).card = s.toList.permutations.length from
        List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
        List.length_permutations,Finset.length_toList,(Finset.mem_powersetCard.mp hs).2]
    · intro s _ t _ ne
      apply Finset.disjoint_left.mpr
      intro l a b
      exact ne ((size s l a).1.symm.trans (size t l b).1)
  unfold orders ceiling
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial)]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ => inner j
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro l a b
    obtain ⟨s,hs,h⟩ := Finset.mem_biUnion.mp a
    obtain ⟨t,ht',k⟩ := Finset.mem_biUnion.mp b
    exact ne (((Finset.mem_powersetCard.mp hs).2.symm.trans (size s l h).2.symm).trans
      ((size t l k).2.trans (Finset.mem_powersetCard.mp ht').2))

theorem bound (xs : List A) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    (plans good T xs).length ≤ ceiling (Fintype.card A) T := by
  rw [lengthEq good xs nd all,← allOrders]
  apply Finset.card_le_card
  intro l h
  obtain ⟨a,b,_⟩ := (SituatedAllowedPlans.listed _ _).mp h
  exact (SituatedAllowedPlans.listed _ _).mpr ⟨a,b,trivial⟩

theorem allAllowed (xs : List A) (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (ok : ∀ s, good s ∅) :
    (plans good T xs).length = ceiling (Fintype.card A) T := by
  rw [lengthEq good xs nd all,← allOrders]
  congr 1
  ext l
  simp [SituatedAllowedPlans.listed,ok]

end Listing

section Entries
variable (c : ViewOn V) (l : Catalogue V) (s : SavedOn V)

def catalogueOrder := List.finRange l.length

def requestOrder : List ↥(requests c s) :=
  ((ordered c s).filterMap fun a => match a with
    | .fitRow i => if h : i ∈ requests c s then some ⟨i,h⟩ else none
    | _ => none).reverse.dedup.reverse

theorem requestHere (i : ↥(requests c s)) : i ∈ requestOrder c s := by
  have h := (SituatedFitRow.offered c s i.val).mp i.property
  have a := SituatedNextMove.covers c s h (by simp)
  simp only [requestOrder,List.mem_reverse,List.mem_dedup,List.mem_filterMap]
  exact ⟨_,a,by simp [i.property]⟩

def ordinaryOrder : List (SituatedFitRow.Entry l (requests c s)) :=
  (catalogueOrder l).map Sum.inl ++ (requestOrder c s).map Sum.inr

def splitOrder : List (SituatedSplitRow.Entry l (requests c s) (extra c s).toFinset) :=
  (ordinaryOrder c l s).map Sum.inl ++
    ((extra c s).attach.map fun x => Sum.inr ⟨x.val,List.mem_toFinset.mpr x.property⟩).reverse.dedup.reverse

theorem ordinaryAll (i : SituatedFitRow.Entry l (requests c s)) : i ∈ ordinaryOrder c l s := by
  cases i with
  | inl j => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_finRange j,rfl⟩)
  | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,requestHere _ _ j,rfl⟩)

theorem splitAll (i : SituatedSplitRow.Entry l (requests c s) (extra c s).toFinset) :
    i ∈ splitOrder c l s := by
  cases i with
  | inl j => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ordinaryAll _ _ _ j,rfl⟩)
  | inr j =>
    apply List.mem_append_right
    simp only [List.mem_reverse,List.mem_dedup,List.mem_map]
    exact ⟨⟨j.val,List.mem_toFinset.mp j.property⟩,List.mem_attach _ _,rfl⟩

theorem ordinaryDistinct : (ordinaryOrder c l s).Nodup := by
  rw [ordinaryOrder,List.nodup_append]
  exact ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_reverse.mpr (List.nodup_dedup _)).map Sum.inr_injective,
    by simp⟩

theorem splitDistinct : (splitOrder c l s).Nodup := by
  rw [splitOrder,List.nodup_append]
  refine ⟨(ordinaryDistinct c l s).map Sum.inl_injective,
    List.nodup_reverse.mpr (List.nodup_dedup _),?_⟩
  intro i hi j hj
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  simp only [List.mem_reverse,List.mem_dedup,List.mem_map] at hj
  obtain ⟨_,_,rfl⟩ := hj
  simp

end Entries

/-- The scan holds the actual policies, including entry identities, even
when two entries translate to the same action. Its leaders are evidence.
Only a complete comparison can supply an ordinary planned move. -/
structure Record (T : ℕ) where
  A : Type
  entries : List A
  action : A → Action
  result : PlanSearch.Result (Plan A T) (Move A Empty)

def Record.leaders (r : Record T) := (r.result.ties.map (translate r.action)).reverse.dedup.reverse
def Record.winners (r : Record T) := r.leaders.toFinset
def Record.count (r : Record T) := r.result.scan.looked.length + r.result.scan.left.length

section Scan
open SituatedNoReturn (seen G weight)

variable (s : SavedOn V) (x : ModelTrial V A T) (f : A → Action)
  (xs : List A) (good : Finset A → Finset Empty → Prop)

def compare (n : ℕ) : Record T :=
  ⟨A,xs,f,PlanSearch.search x.betaPrior x.gen.E (fun p => x.freeEnergy (seen (finish s)) p 0)
    (G x (finish s)) (by omega) n (plans good T xs)⟩

theorem compared (n : ℕ) :
    let r := compare ht s x f xs good n
    r.result.scan.looked = (plans good T xs).take n ∧
    r.result.scan.left = (plans good T xs).drop n ∧
    r.result.label = if (plans good T xs).length ≤ n then .complete n (plans good T xs).length
      else if n = 0 then .nothingLookedAt n (plans good T xs).length
      else .bestFoundWithin n n ((plans good T xs).length - n) := by
  let f₀ := fun p => x.freeEnergy (seen (finish s)) p 0
  have cmp := PlanSearch.comparison x.betaPrior x.gen.E f₀ (G x (finish s))
    (by omega) n (plans good T xs)
  exact ⟨cmp.1,cmp.2.1,PlanSearch.labels x.betaPrior x.gen.E f₀ (G x (finish s)) (by omega) n (plans good T xs)⟩

theorem listedOnce (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (ok : ∀ p, 0 < x.gen.E.weight p ↔ Allowable good p) (n : ℕ) :
    let r := compare ht s x f xs good n
    let list := r.result.scan.looked ++ r.result.scan.left
    list.Nodup ∧ ∀ p, p ∈ list ↔ 0 < x.gen.E.weight p := by
  dsimp only
  have e := compared ht s x f xs good n
  have list := (congrArg₂ List.append e.1 e.2.1).trans (List.take_append_drop n (plans good T xs))
  refine ⟨Eq.mpr (congrArg List.Nodup list) (distinct good xs),fun p => ?_⟩
  exact (iff_of_eq (congrArg (fun ps => p ∈ ps) list)).trans (coverage _ _ nd all _ ok p)

theorem full (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (ok : ∀ p, 0 < x.gen.E.weight p ↔ Allowable good p)
    (live : (∑ p, weight x (finish s) p) ≠ 0 ∧ (∑ p, weight x (finish s) p) ≠ ⊤)
    (n : ℕ) (done : (compare ht s x f xs good n).result.scan.left = []) :
    (compare ht s x f xs good n).winners =
      (SituatedNextMove.tied s ht x).image (translate f) := by
  have h := PlanSearch.agreement x (seen (finish s)) x.betaPrior (by omega) n
    (plans good T xs) (distinct good xs) (coverage good xs nd all _ ok) done live.1 live.2
  ext u
  simp only [Record.winners,Record.leaders,List.mem_toFinset,List.mem_reverse,List.mem_dedup,
    List.mem_map,Finset.mem_image]
  exact exists_congr fun j => and_congr ((h j).trans (SituatedNextMove.greatest s ht x j).symm) Iff.rfl

/-- The scan uses the same policy support under a learned verdict law.
Only the likelihood in the trial changes. -/
theorem fullWithReview (review : Option SituatedChancesChoice.ReviewLaw)
    (q : EndPrediction V A Empty) (hm : x.gen.model = SituatedNoReturn.model (finish s) q)
    (hc : x.gen.C = SituatedTypingChoice.preference (SituatedMissionTrial.wanted s))
    (hn : x.novelty = fun _ _ => 0)
    (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (ok : ∀ p, 0 < x.gen.E.weight p ↔ Allowable good p)
    (live : ∃ p : Plan A T, Allowable good p)
    (n : ℕ)
    (done : (compare ht s (SituatedChancesChoice.readTrial review x) f xs good n).result.scan.left = []) :
    (compare ht s (SituatedChancesChoice.readTrial review x) f xs good n).winners =
      (SituatedNextMove.tied s ht (SituatedChancesChoice.readTrial review x)).image (translate f) := by
  let t := SituatedChancesChoice.readTrial review x
  have he : t.gen.E = x.gen.E := by cases review <;> rfl
  have hc' : t.gen.C = SituatedTypingChoice.preference (SituatedMissionTrial.wanted s) := by
    cases review <;> exact hc
  have hn' : t.novelty = fun _ _ => 0 := by cases review <;> exact hn
  have ok' (p : Plan A T) : 0 < t.gen.E.weight p ↔ Allowable good p := by
    rw [he]
    exact ok p
  obtain ⟨p,hp⟩ := live
  have total := totalAtRead s t (firstReadWithReview s x q review hm) hc' hn' ⟨p,(ok' p).mpr hp⟩
  exact full ht s t f xs good nd all ok' total n done

end Scan

section Click
variable (c : ViewOn V) (l : Catalogue V) (s : SavedOn V) (hand : InHand c l s)

/-- Branch in exactly the order used by winners and trialFor. -/
def scan (n : ℕ) (chances : Option (SituatedChancesChoice.Chances l) := none) : Record T :=
  let used := chances.map (SituatedChancesChoice.onSave l s)
  if extra c s = [] then
    if requests c s = ∅ then
      let trial := (used.map (fun ch => SituatedChancesChoice.namedTrial c l s ch ht)).getD
        (SituatedMissionTrial.trial c l s (SituatedHandOver.forecast c l s) ht)
      compare ht s trial (typing l) (catalogueOrder l) (SituatedMissionTrial.allowed c l s) n
    else
      let trial := (used.map (fun ch =>
        SituatedChancesChoice.requestedTrial c l s ch (requests c s) ht)).getD
        (SituatedFitRow.expanded c l s (requests c s) ht)
      compare ht s trial (Sum.elim (typing l) (fun i => .fitRow i.val)) (ordinaryOrder c l s)
        (SituatedFitRow.allowed c l s (requests c s)) n
  else
    let trial := (used.map (fun ch => SituatedChancesChoice.extendedTrial c l s ch (requests c s) ht
      (extra c s).toFinset)).getD (SituatedSplitRow.trial c s l ht hand (extra c s))
    compare ht s trial (extendedAction l (requests c s) (extra c s).toFinset) (splitOrder c l s)
      (SituatedSplitRow.allowed c s l (requests c s) (extra c s).toFinset) n

/-- At the ruled readings the entire fuel record is identical, including a
scan that stops before comparing all allowed plans. -/
theorem scanAtToday (n : ℕ) :
    scan ht c l s hand n (some (SituatedChancesChoice.today l s)) = scan ht c l s hand n := by
  simp only [scan, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    SituatedChancesChoice.onSave_today, SituatedChancesChoice.namedTrialToday,
    SituatedChancesChoice.requestedTrialToday, SituatedChancesChoice.extendedTrialToday,
    SituatedSplitRow.trial]

theorem scanDistinct (n : ℕ) :
    let r := scan ht c l s hand n
    (r.result.scan.looked ++ r.result.scan.left).Nodup := by
  unfold scan
  by_cases e : extra c s = []
  · by_cases req : requests c s = ∅
    · rw [if_pos e,if_pos req]
      exact (listedOnce ht s _ _ _ _ (List.nodup_finRange _) (fun i => List.mem_finRange i)
        (SituatedMissionTrial.supported _ _ _ _ ht) n).1
    · rw [if_pos e,if_neg req]
      exact (listedOnce ht s _ _ _ _ (ordinaryDistinct _ _ _) (ordinaryAll _ _ _)
        (SituatedFitRow.supported _ _ _ _ ht) n).1
  · rw [if_neg e]
    exact (listedOnce ht s _ _ _ _ (splitDistinct _ _ _) (splitAll _ _ _)
      (SituatedSplitRow.supported _ _ _ _ _ ht) n).1

theorem winners (n : ℕ) (done : (scan ht c l s hand n).result.scan.left = []) :
    (scan ht c l s hand n).winners = SituatedNextMove.winners c l s ht hand := by
  unfold scan at done ⊢
  unfold SituatedNextMove.winners SituatedNextMove.ordinaryWinners SituatedFitRow.trial SituatedFitRow.trialFor
  by_cases e : extra c s = []
  · by_cases req : requests c s = ∅
    · rw [if_pos e,if_pos req] at done
      rw [if_pos e,if_pos e,if_pos req,if_pos req,SituatedNextMove.winnersFor]
      exact full ht s _ _ _ _ (List.nodup_finRange _) (fun i => List.mem_finRange i)
        (SituatedMissionTrial.supported _ _ _ _ ht) (missionTotal ht s c l _) n done
    · rw [if_pos e,if_neg req] at done
      rw [if_pos e,if_pos e,if_neg req,if_neg req,SituatedNextMove.winnersFor]
      exact full ht s _ _ _ _ (ordinaryDistinct _ _ _) (ordinaryAll _ _ _)
        (SituatedFitRow.supported _ _ _ _ ht) (requestTotal ht s c l _) n done
  · rw [if_neg e] at done
    rw [if_neg e,if_neg e]
    exact full ht s _ _ _ _ (splitDistinct _ _ _) (splitAll _ _ _)
      (SituatedSplitRow.supported _ _ _ _ _ ht) (splitTotal ht s c l hand _) n done

set_option maxHeartbeats 1200000 in
/-- The completed supplied-chance scan and the shared choice use the
same trial and the same translation of first moves. -/
theorem learnedWinners (ch : SituatedChancesChoice.Chances l) (n : ℕ)
    (done : (scan ht c l s hand n (some ch)).result.scan.left = []) :
    (scan ht c l s hand n (some ch)).winners =
      SituatedChancesChoice.winners c l s ch ht := by
  let used := SituatedChancesChoice.onSave l s ch
  by_cases e : extra c s = []
  · by_cases req : requests c s = ∅
    · have eq : scan ht c l s hand n (some ch) =
          compare ht s (SituatedChancesChoice.namedTrial c l s used ht)
            (typing l) (catalogueOrder l) (SituatedMissionTrial.allowed c l s) n := by
        simp [scan,e,req,used]
      rw [eq] at done ⊢
      simp only [SituatedChancesChoice.winners, if_pos e, SituatedChancesChoice.ordinaryTrial,
        if_pos req, SituatedNextMove.winnersFor, SituatedChancesChoice.namedTrial]
      let q := SituatedChancesChoice.named c l s used
      let x := SituatedMissionTrial.trial c l s q ht
      exact fullWithReview ht s x (typing l) (catalogueOrder l) (SituatedMissionTrial.allowed c l s)
        used.review q rfl rfl rfl (List.nodup_finRange _) (fun i => List.mem_finRange i)
        (SituatedMissionTrial.supported c l s q ht) ⟨_,SituatedMissionTrial.handAllowed c l s ht⟩ n done
    · have eq : scan ht c l s hand n (some ch) =
          compare ht s (SituatedChancesChoice.requestedTrial c l s used (requests c s) ht)
            (Sum.elim (typing l) (fun i => .fitRow i.val)) (ordinaryOrder c l s)
            (SituatedFitRow.allowed c l s (requests c s)) n := by
        simp [scan,e,req,used]
      rw [eq] at done ⊢
      simp only [SituatedChancesChoice.winners, if_pos e, SituatedChancesChoice.ordinaryTrial,
        if_neg req, SituatedNextMove.winnersFor, SituatedChancesChoice.requestedTrial]
      obtain ⟨p,h,_⟩ := exists_allowable_built (T := T)
        (good := SituatedFitRow.allowed c l s (requests c s))
        ∅ ∅ (by simp [SituatedFitRow.allowed]) (by simp; omega)
      let rs := requests c s
      let q := SituatedChancesChoice.ordinary l s used rs (SituatedChancesChoice.attempts c l s used)
      let x := SituatedFitRow.buildTrial s q (SituatedFitRow.allowed c l s rs) ht
      let f : SituatedFitRow.Entry l rs → Action := Sum.elim (typing l) (fun i => .fitRow i.val)
      exact fullWithReview ht s x f (ordinaryOrder c l s) (SituatedFitRow.allowed c l s rs)
        used.review q rfl rfl rfl (ordinaryDistinct c l s) (ordinaryAll c l s)
        (SituatedFitRow.supported c l s rs ht) ⟨p,h⟩ n done
  · have eq : scan ht c l s hand n (some ch) =
        compare ht s (SituatedChancesChoice.extendedTrial c l s used (requests c s) ht (extra c s).toFinset)
          (extendedAction l (requests c s) (extra c s).toFinset) (splitOrder c l s)
          (SituatedSplitRow.allowed c s l (requests c s) (extra c s).toFinset) n := by
      simp [scan,e,used]
    rw [eq] at done ⊢
    simp only [SituatedChancesChoice.winners, if_neg e, SituatedChancesChoice.extendedTrial]
    obtain ⟨p,h,_⟩ := exists_allowable_built (T := T)
      (good := SituatedSplitRow.allowed c s l (requests c s) (extra c s).toFinset)
      ∅ ∅ (by simp [SituatedSplitRow.allowed]) (by simp; omega)
    let rs := requests c s
    let ps := (extra c s).toFinset
    let q := SituatedChancesChoice.splitPrediction c l s used rs ps
    let good := SituatedSplitRow.allowed c s l rs ps
    let x := SituatedFitRow.buildTrial s q good ht
    exact fullWithReview ht s x (extendedAction l rs ps) (splitOrder c l s) good
      used.review q rfl rfl rfl (splitDistinct c l s) (splitAll c l s)
      (SituatedSplitRow.supported c s l rs ps ht) ⟨p,h⟩ n done

def count : ℕ :=
  if extra c s = [] then
    if requests c s = ∅ then
      (plans (SituatedMissionTrial.allowed c l s) T (catalogueOrder l)).length
    else
      (plans (SituatedFitRow.allowed c l s (requests c s)) T (ordinaryOrder c l s)).length
  else
    (plans (SituatedSplitRow.allowed c s l (requests c s) (extra c s).toFinset) T
      (splitOrder c l s)).length

theorem lengths (n : ℕ) :
    let r := scan ht c l s hand n
    r.count = count (T := T) c l s ∧
    (r.result.scan.left = [] ↔ count (T := T) c l s ≤ n) ∧
    r.result.label = if count (T := T) c l s ≤ n then .complete n (count (T := T) c l s)
      else if n = 0 then .nothingLookedAt n (count (T := T) c l s)
      else .bestFoundWithin n n (count (T := T) c l s - n) := by
  have one {B : Type} [Fintype B] [DecidableEq B] (x : ModelTrial V B T)
      (f : B → Action) (xs : List B) (g : Finset B → Finset Empty → Prop) :
      let r := compare ht s x f xs g n
      r.count = (plans g T xs).length ∧
      (r.result.scan.left = [] ↔ (plans g T xs).length ≤ n) ∧
      r.result.label = if (plans g T xs).length ≤ n then .complete n (plans g T xs).length
        else if n = 0 then .nothingLookedAt n (plans g T xs).length
        else .bestFoundWithin n n ((plans g T xs).length - n) := by
    have e := compared ht s x f xs g n
    dsimp only at e ⊢
    refine ⟨?_,?_,e.2.2⟩
    · exact (congrArg₂ (· + ·) (congrArg List.length e.1) (congrArg List.length e.2.1)).trans
        ((List.length_append ..).symm.trans (congrArg List.length (List.take_append_drop _ _)))
    · exact (iff_of_eq (congrArg (· = []) e.2.1)).trans List.drop_eq_nil_iff
  unfold scan count
  by_cases e : extra c s = []
  · by_cases req : requests c s = ∅
    · rw [if_pos e,if_pos req,if_pos e,if_pos req]; exact one _ _ _ _
    · rw [if_pos e,if_neg req,if_pos e,if_neg req]; exact one _ _ _ _
  · rw [if_neg e,if_neg e]; exact one _ _ _ _

theorem countBound (n : ℕ) : (scan ht c l s hand n).count ≤
    ceiling (scan ht c l s hand n).entries.length T := by
  rw [(lengths ht c l s hand n).1]
  have size {B : Type} [Fintype B] [DecidableEq B] (xs : List B) (nd : xs.Nodup)
      (all : ∀ i, i ∈ xs) (g : Finset B → Finset Empty → Prop) :
      (plans g T xs).length ≤ ceiling xs.length T := by
    have e : xs.toFinset = Finset.univ := by ext i; simp [all i]
    rw [← List.toFinset_card_of_nodup nd,e,Finset.card_univ]
    exact bound g xs nd all
  unfold scan count
  by_cases e : extra c s = []
  · by_cases req : requests c s = ∅
    · rw [if_pos e,if_pos req,if_pos e,if_pos req]
      exact size (catalogueOrder l) (List.nodup_finRange _) (fun i => List.mem_finRange i) _
    · rw [if_pos e,if_neg req,if_pos e,if_neg req]
      exact size _ (ordinaryDistinct _ _ _) (ordinaryAll _ _ _) _
  · rw [if_neg e,if_neg e]
    exact size _ (splitDistinct _ _ _) (splitAll _ _ _) _

theorem repeatable (other : InHand c l s) (n k : ℕ) :
    HEq ((scan ht c l s hand n).result.scan.looked ++ (scan ht c l s hand n).result.scan.left)
      ((scan ht c l s other k).result.scan.looked ++ (scan ht c l s other k).result.scan.left) := by
  have same : other = hand := Subsingleton.elim _ _
  subst other
  have sameList {B : Type} [Fintype B] [DecidableEq B] (x : ModelTrial V B T)
      (f : B → Action) (xs : List B) (g : Finset B → Finset Empty → Prop) (i : ℕ) :
      let r := compare ht s x f xs g i
      r.result.scan.looked ++ r.result.scan.left = plans g T xs :=
    (congrArg₂ List.append (compared ht s x f xs g i).1 (compared ht s x f xs g i).2.1).trans
      (List.take_append_drop _ _)
  unfold scan
  by_cases e : extra c s = []
  · by_cases req : requests c s = ∅
    · rw [if_pos e,if_pos req,if_pos e,if_pos req,sameList,sameList]; rfl
    · rw [if_pos e,if_neg req,if_pos e,if_neg req,sameList,sameList]; rfl
  · rw [if_neg e,if_neg e,sameList,sameList]; rfl

end Click

section Exit
variable (c : ViewOn V) (s : SavedOn V)

inductive Exit where
  | attempt (id : String) (ties : List Action)
  | returned (rows : LifecycleClick.ReturnReasons)
  deriving DecidableEq

def exit (attempts : Finset String := SituatedHandOver.attempts c s)
    (best : Finset Action := holeTies c s)
    (openRows : LifecycleClick.ReturnReasons := SituatedMove.reasons s) : Exit :=
  if attempts.Nonempty then
    match first (ordered c s) best with
    | some (.attemptFill id) => .attempt id (SituatedMove.ties (ordered c s ++ [.stop]) best)
    | _ => .returned openRows
  else .returned openRows

theorem winningAttempt (work : (SituatedHandOver.attempts c s).Nonempty) :
    ∃ id, first (ordered c s) (holeTies c s) = some (.attemptFill id) ∧
      Action.attemptFill id ∈ LifecycleClick.actions c s := by
  have stop : Action.stop ∉ holeTies c s := by
    intro h
    rw [SituatedNextMove.noAttempt c s h] at work
    exact Finset.not_nonempty_empty work
  have offered (a) (h : a ∈ holeTies c s) :
      ∃ id, a = .attemptFill id ∧ a ∈ LifecycleClick.actions c s := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨mem,kind⟩ := Finset.mem_filter.mp u.property
    rcases kind with eq|⟨id,e⟩
    · exact (stop (eq ▸ h)).elim
    · exact ⟨_,e,mem⟩
  cases e : first (ordered c s) (holeTies c s) with
  | none =>
    obtain ⟨a,ha⟩ := SituatedNextMove.holeNonempty c s
    obtain ⟨id,eq,mem⟩ := offered a ha
    exact (SituatedNextMove.firstMiss e (SituatedNextMove.covers c s mem (by simp [eq])) ha).elim
  | some a =>
    obtain ⟨id,rfl,mem⟩ := offered a (SituatedNextMove.member e)
    exact ⟨_,rfl,mem⟩

theorem exitAttempt (work : (SituatedHandOver.attempts c s).Nonempty) :
    ∃ id, exit c s = .attempt id (SituatedMove.ties (ordered c s ++ [.stop]) (holeTies c s)) ∧
      first (ordered c s) (holeTies c s) = some (.attemptFill id) ∧
      Action.attemptFill id ∈ LifecycleClick.actions c s := by
  obtain ⟨id,e,h⟩ := winningAttempt c s work
  exact ⟨id,by simp [exit,work,e],e,h⟩

theorem atBound (r : Record T) :
    PlanSearch.atBound (decide (SituatedHandOver.attempts c s).Nonempty) r.result.scan =
        .attempt ↔ ∃ id ts, exit c s = .attempt id ts := by
  rw [PlanSearch.attemptIff,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨id,e,_⟩ := exitAttempt c s h
    exact ⟨id,_,e⟩
  · rintro ⟨id,ts,e⟩
    by_contra h
    simp [exit,h] at e

theorem exitReturn : exit c s = .returned (SituatedMove.reasons s) ↔
    SituatedHandOver.attempts c s = ∅ := by
  constructor
  · intro h
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro work
    obtain ⟨_,a,_⟩ := exitAttempt c s work
    rw [a] at h
    contradiction
  · intro e; simp [exit,e]

theorem stopTie (h : Action.stop ∈ holeTies c s) :
    exit c s = .returned (SituatedMove.reasons s) :=
  (exitReturn c s).mpr (SituatedNextMove.noAttempt c s h)

def Exit.move : Exit → SituatedMove.Result
  | .attempt id ties => .act (.attemptFill id) [] ties
  | .returned rows => .returned rows

end Exit

/-- Only the complete constructor contains a planned action. The other
constructor can carry only the hole trial's attempt or the operator return.
Held and missing-pattern cases precede any search. -/
inductive Decision (T : ℕ) where
  | heldAlready
  | missingPattern (row : String) (key : String × String)
  | complete (r : Record T) (done : r.result.scan.left = []) (move : SituatedMove.Result)
  | exhausted (r : Record T) (left : r.result.scan.left ≠ []) (exit : Exit)

def Decision.move : Decision T → SituatedMove.Result
  | .heldAlready => .heldAlready
  | .missingPattern id k => .missingPattern id k
  | .complete _ _ m => m
  | .exhausted _ _ b => b.move

def Decision.record : Decision T → Option (Record T)
  | .complete r .. | .exhausted r .. => some r
  | _ => none

section Choose
variable (c : ViewOn V) (l : Catalogue V) (s : SavedOn V)

def attemptsFor (chances : Option (SituatedChancesChoice.Chances l)) :=
  (chances.map fun ch => SituatedChancesChoice.attempts c l s (SituatedChancesChoice.onSave l s ch)).getD
    (SituatedHandOver.attempts c s)

def holesFor (chances : Option (SituatedChancesChoice.Chances l)) :=
  (chances.map fun ch => SituatedChancesChoice.holeTies c l s ch).getD (holeTies c s)

def handOverFor (chances : Option (SituatedChancesChoice.Chances l)) :=
  (chances.map fun ch => SituatedChancesChoice.handOver c l s ch).getD (SituatedNextMove.handOver c s)

@[simp] theorem exitForNone :
    exit c s (attemptsFor c l s none) (holesFor c l s none) (SituatedMove.reasonsFor s (l := l) none) =
      exit c s := rfl

theorem attemptsForToday :
    attemptsFor c l s (some (SituatedChancesChoice.today l s)) = attemptsFor c l s none := by
  simp only [attemptsFor, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    SituatedChancesChoice.onSave_today]
  rfl

theorem holesForToday :
    holesFor c l s (some (SituatedChancesChoice.today l s)) = holesFor c l s none := by
  change SituatedChancesChoice.holeTies c l s (SituatedChancesChoice.today l s) = holeTies c s
  unfold SituatedChancesChoice.holeTies
  rw [SituatedChancesChoice.onSave_today]
  rfl

theorem handOverForToday :
    handOverFor c l s (some (SituatedChancesChoice.today l s)) = handOverFor c l s none := by
  change SituatedChancesChoice.handOver c l s (SituatedChancesChoice.today l s) =
    SituatedNextMove.handOver c s
  have eq := holesForToday c l s
  change SituatedChancesChoice.holeTies c l s (SituatedChancesChoice.today l s) = holeTies c s at eq
  rw [SituatedChancesChoice.handOver, eq, SituatedNextMove.handOver]

/-- SituatedNextMove.additions and choose on the completed comparison.
The hole trial is read only on hand-over. -/
def completeMove (r : Record T) (_done : r.result.scan.left = [])
    (fallback : Action := SituatedNextMove.handOver c s)
    (bestHoles : Finset Action := holeTies c s)
    (openRows : LifecycleClick.ReturnReasons := SituatedMove.reasons s) : SituatedMove.Result :=
  let add := r.winners.biUnion fun u => match u with | none => ∅ | some a => {a}
  let a := if delivered s then .done else (first (ordered c s) add).getD fallback
  if a = .stop then .returned openRows else
  .act a (SituatedMove.ties ((ordered c s).map some ++ [none]) r.winners)
    (if first (ordered c s) add = none then SituatedMove.ties (ordered c s ++ [.stop]) bestHoles
      else [])

def decide (hand : InHand c l s) (n : ℕ)
    (chances : Option (SituatedChancesChoice.Chances l) := none) : Decision T :=
  let r := scan ht c l s hand n chances
  let holes := holesFor c l s chances
  let openRows := SituatedMove.reasonsFor s chances
  if done : r.result.scan.left = [] then
    .complete r done (completeMove c s r done (handOverFor c l s chances) holes openRows)
  else .exhausted r done (exit c s (attemptsFor c l s chances) holes openRows)

theorem decideAtToday (hand : InHand c l s) (n : ℕ) :
    decide ht c l s hand n (some (SituatedChancesChoice.today l s)) =
      decide ht c l s hand n := by
  unfold decide
  generalize e : scan ht c l s hand n (some (SituatedChancesChoice.today l s)) = r
  rw [scanAtToday] at e
  subst r
  simp only [attemptsForToday, holesForToday, handOverForToday, SituatedMove.reasonsForToday]
  rfl

theorem completeChoice (hand : InHand c l s) (n : ℕ)
    (h : count (T := T) c l s ≤ n) :
    (decide ht c l s hand n).move = SituatedMove.move c s ht hand := by
  have done := (lengths ht c l s hand n).2.1.mpr h
  unfold decide
  dsimp only
  rw [dif_pos done,Decision.move]
  unfold completeMove
  rw [winners ht c l s hand n done]
  rfl

theorem learnedCompleteChoice (hand : InHand c l s) (ch : SituatedChancesChoice.Chances l)
    (n : ℕ) (done : (scan ht c l s hand n (some ch)).result.scan.left = []) :
    (decide ht c l s hand n (some ch)).move = SituatedMove.move c s ht hand (some ch) := by
  unfold decide
  dsimp only
  rw [dif_pos done, Decision.move]
  unfold completeMove
  rw [learnedWinners ht c l s hand ch n done]
  rfl

theorem exhaustion (hand : InHand c l s) (n : ℕ) (h : n < count (T := T) c l s) :
    (decide ht c l s hand n).move = (exit c s).move ∧
    (decide ht c l s hand n).record = some (scan ht c l s hand n) := by
  have left := mt (lengths ht c l s hand n).2.1.mp h.not_ge
  simp [decide,left,Decision.move,Decision.record]
  rfl

theorem kept (hand : InHand c l s) (n : ℕ) :
    (decide ht c l s hand n).record = some (scan ht c l s hand n) := by
  unfold decide
  dsimp only
  split <;> rfl

variable (ps : List (LifecyclePatternInput.FittedPattern V))

def resolve (n : ℕ) (u : SituatedMove.Name ⊕ Catalogue V)
    (ok : ∀ fits, u = .inr fits → InHand c fits s)
    (chances : Option (SituatedChancesChoice.Source V) := none) : Decision T :=
  match u with
  | .inl k => .missingPattern k.1 k.2
  | .inr fits => decide ht c fits s (ok fits rfl) n (chances.map fun read => read fits)

def decideMove (n : ℕ) (chances : Option (SituatedChancesChoice.Source V) := none) : Decision T :=
  if delivered s then .heldAlready else
    resolve ht c s n (SituatedMove.catalogue c s ps) (SituatedMove.inHand c s ps) chances

theorem decideMoveAtToday (n : ℕ) :
    decideMove ht c s ps n (some (fun l => SituatedChancesChoice.today l s)) =
      decideMove ht c s ps n := by
  unfold decideMove
  split
  · rfl
  unfold resolve
  split
  · rfl
  exact decideAtToday ht c _ s _ n

theorem enough (n : ℕ)
    (h : ∀ fits, SituatedMove.catalogue c s ps = .inr fits → count (T := T) c fits s ≤ n) :
    (decideMove ht c s ps n).move = SituatedMove.decideMove c s ps ht := by
  unfold decideMove SituatedMove.decideMove
  split
  · rfl
  · suffices ∀ (u : SituatedMove.Name ⊕ Catalogue V) (ok : ∀ fits, u = .inr fits → InHand c fits s),
        (∀ fits, u = .inr fits → count (T := T) c fits s ≤ n) →
        (resolve ht c s n u ok).move = SituatedMove.finish c s ht u ok from
      this _ _ h
    intro u ok h
    cases u with
    | inl k => rfl
    | inr fits => exact completeChoice _ _ _ _ _ _ (h fits rfl)

theorem short (n : ℕ) (openRow : delivered s = false)
    (ok : SituatedMove.catalogue c s ps = .inr l) (h : n < count (T := T) c l s) :
    (decideMove ht c s ps n).move = (exit c s).move ∧
    (decideMove ht c s ps n).record = some (scan ht c l s (SituatedMove.inHand c s ps l ok) n) := by
  rw [decideMove,if_neg (by simp [openRow])]
  have r : resolve ht c s n (SituatedMove.catalogue c s ps) (SituatedMove.inHand c s ps) =
      decide ht c l s (SituatedMove.inHand c s ps l ok) n := by
    suffices ∀ (u : SituatedMove.Name ⊕ Catalogue V) (f : ∀ fits, u = .inr fits → InHand c fits s)
        (eq : u = .inr l), resolve ht c s n u f = decide ht c l s (f l eq) n from this _ _ ok
    intro u f eq
    subst u
    rfl
  rw [r]
  exact exhaustion _ _ _ _ _ _ h

end Choose

namespace Example
open SituatedFitRow.Example (view mixed catalogue mixedFits mixedMenu twoEntries noFills
  fresh freshFits freshRequest noneYet)
open SituatedAllowedPlans.Example (a b both x MixedRequests)
open SituatedNoReturn (seen G weight)

abbrev Two := SituatedAllowedPlans.Example.A
abbrev allowed := SituatedFitRow.allowed view catalogue mixed MixedRequests
abbrev h3 : 2 ≤ 3 := by decide
abbrev h4 : 2 ≤ 4 := by decide

theorem lengthsAtFour :
    ceiling 1 4 = 2 ∧ ceiling 2 4 = 5 ∧ ceiling 3 4 = 16 ∧ ceiling 7 4 = 260 := by
  decide

theorem single {B : Type} {xs : List B} (nd : xs.Nodup) (i : B)
    (all : ∀ j ∈ xs, j = i) (mem : i ∈ xs) : xs = [i] := by
  cases xs with
  | nil => simp at mem
  | cons j ys =>
    have e := all j (by simp)
    subst j
    cases ys with
    | nil => rfl
    | cons k ys =>
      have e := all k (by simp)
      subst k
      simp at nd

theorem noExtra : extra view mixed = [] := by
  apply SituatedNextMove.noTextList
  intro r hr
  refine ⟨by simp [LifecycleSplit.parentStatement,mixed],?_⟩
  intro h
  have m : Action.attemptFill r.hole.id ∈ LifecycleClick.actions view mixed := by
    simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
    exact .inr ⟨r,hr,by simp [h.2.1,h.1]⟩
  simp [mixedMenu] at m

theorem entryOrder : ordinaryOrder view catalogue mixed = [a,b] := by
  have req : requestOrder view mixed = [⟨"other",by simp [twoEntries.1]⟩] := by
    apply single (List.nodup_reverse.mpr (List.nodup_dedup _))
    · intro j _
      apply Subtype.ext
      exact Finset.mem_singleton.mp (twoEntries.1 ▸ j.property)
    exact requestHere _ _ _
  rw [ordinaryOrder,req]
  rfl

def five : List (Plan Two 3) :=
  [padded 3 [],padded 3 [a],padded 3 [b],padded 3 [a,b],padded 3 [b,a]]

theorem fivePlans : plans allowed 3 [a,b] = five := by
  have sub : [a,b].sublists = [[],[a],[b],[a,b]] := by
    rw [List.sublists_cons,List.sublists_singleton]
    rfl
  have raw : sequences allowed 3 [a,b] = [[],[a],[b],[a,b],[b,a]] := by
    unfold sequences
    rw [sub]
    simp only [List.filter_cons,List.filter_nil,List.length_cons,List.length_nil,
      show ∀ s j, allowed s j from both, and_true,decide_eq_true_eq]
    norm_num
    simp [List.permutations,List.permutationsAux2]
  rw [plans,raw,List.dedup_eq_self.mpr]
  · rfl
  have ne : a ≠ b := by simp [a,b]
  apply List.Nodup.map_on
  · intro l hl k hk eq
    have short : ∀ t ∈ [[],[a],[b],[a,b],[b,a]], List.length t < 3 := by
      intro t ht
      simp at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> decide
    exact unpad l k ((padding l (short l hl)).symm.trans
      ((congrArg List.ofFn eq).trans (padding k (short k hk))))
  · simp [ne,Ne.symm ne]

def mixedScan (n : ℕ) := compare h3 mixed x
  (Sum.elim (typing catalogue) (fun i => .fitRow i.val)) [a,b] allowed n

theorem mixedRun (n : ℕ) : scan h3 view catalogue mixed mixedFits n = mixedScan n := by
  rw [scan,if_pos noExtra,if_neg (by simp [twoEntries.1]),entryOrder]
  rfl

theorem fiveCount : count (T := 3) view catalogue mixed = 5 := by
  rw [count,if_pos noExtra,if_neg (by simp [twoEntries.1]),entryOrder,fivePlans]
  rfl

theorem labels :
    (mixedScan 0).result.label = .nothingLookedAt 0 5 ∧
    (mixedScan 2).result.label = .bestFoundWithin 2 2 3 ∧
    (mixedScan 4).result.label = .bestFoundWithin 4 4 1 ∧
    (mixedScan 5).result.label = .complete 5 5 ∧
    (mixedScan 6).result.label = .complete 6 5 := by
  have lab (n : ℕ) : (mixedScan n).result.label =
      if 5 ≤ n then .complete n 5 else if n = 0 then .nothingLookedAt n 5
      else .bestFoundWithin n n (5-n) := by
    rw [← mixedRun,(lengths h3 view catalogue mixed mixedFits n).2.2,fiveCount]
  rw [lab,lab,lab,lab,lab]
  decide

theorem movesAtFuel :
    (decide h3 view catalogue mixed mixedFits 0).move = .returned (SituatedMove.reasons mixed) ∧
    (decide h3 view catalogue mixed mixedFits 2).move = .returned (SituatedMove.reasons mixed) ∧
    (decide h3 view catalogue mixed mixedFits 4).move = .returned (SituatedMove.reasons mixed) ∧
    (decide h3 view catalogue mixed mixedFits 5).move = SituatedMove.move view mixed h3 mixedFits ∧
    (decide h3 view catalogue mixed mixedFits 6).move = SituatedMove.move view mixed h3 mixedFits := by
  have low (n : ℕ) (h : n < 5) :
      (decide h3 view catalogue mixed mixedFits n).move = .returned (SituatedMove.reasons mixed) := by
    rw [(exhaustion _ _ _ _ _ _ (fiveCount.symm ▸ h)).1,(exitReturn _ _).mpr noFills.2]
    rfl
  exact ⟨low 0 (by decide),low 2 (by decide),low 4 (by decide),
    completeChoice _ _ _ _ _ _ fiveCount.le,
    completeChoice _ _ _ _ _ _ (fiveCount.le.trans (by decide))⟩

theorem atZero (c : ViewOn V) (s : SavedOn V) (ps : List (LifecyclePatternInput.FittedPattern V))
    (openRow : delivered s = false) (menu : ∀ i k, Action.typeHole i k ∉ LifecycleClick.actions c s)
    (plain : extra c s = []) (no : requests c s = ∅) :
    (decideMove h4 c s ps 0).move = (exit c s).move := by
  have names : SituatedMove.names c s = [] := by
    cases e : SituatedMove.names c s with
    | nil => rfl
    | cons k ks =>
      exact (menu _ _ ((SituatedMove.needed c s k).mp (by rw [e]; simp))).elim
  have ok : SituatedMove.catalogue c s ps = .inr [] := by
    rw [SituatedMove.catalogue,names]
    rfl
  apply (short h4 c [] s ps 0 openRow ok ?_).1
  rw [count,if_pos plain,if_pos no]
  apply List.length_pos_of_mem
  apply (exactPlans _ _ (List.nodup_finRange _) (fun i => List.mem_finRange i) _).mpr
  exact SituatedMissionTrial.handAllowed c [] s h4

theorem typed (i : LifecycleStart.StartInput) (q : String) (b : ℚ)
    (t : List LifecycleClick.Entry) (quiet : ∀ r ∈ (LifecycleClick.state i (.typed q) b t).mission.rows,
      ¬ LifecycleClick.reported (LifecycleClick.seen i) (LifecycleClick.state i (.typed q) b t) r) :
    let s := LifecycleClick.state i (.typed q) b t
    let c := LifecycleClick.seen i
    (decideMove h4 c s [LifecycleClick.pattern i] 0).move = (exit c s).move := by
  have m := SituatedMove.Example.typedMenu i q b t
  apply atZero
  · simp [delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  · intro j k
    simp [SituatedMove.Example.v] at m
    rw [m]; simp
  · exact SituatedNextMove.noExtra _ _ fun r hr => SituatedNextMove.singleFact _ _ _ (quiet r hr)
      (by simp [LifecycleClick.state] at hr; subst r; exact .inl (by simp))
  · simp [SituatedMove.Example.v] at m
    rw [requests,m]; simp

theorem atHalf (i : LifecycleStart.StartInput) (q : String) :
    let c := LifecycleClick.seen i
    let s := LifecycleClick.first i q
    (decideMove h4 c s [LifecycleClick.pattern i] 0).move =
      .act (.attemptFill "initial") [] (SituatedMove.ties (ordered c s ++ [.stop]) (holeTies c s)) := by
  dsimp only
  rw [(LifecycleClick.run_two i q).2.1,typed i q _ _ (by
    simp [LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.state,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleStart.row,LifecycleStart.start])]
  let t := [.fitted (LifecycleClick.note (LifecycleClick.pattern i) q) .fits (some ∅),
    LifecycleClick.EntryOn.typing (LifecycleClick.judge i q .adequate)]
  have menu := SituatedMove.Example.typedMenu i q (1/2) t
  unfold SituatedMove.Example.v at menu
  have mem0 := SituatedHandOver.halfIn (LifecycleClick.seen i)
    (LifecycleClick.state i (.typed q) (1/2) t) "initial" (by rw [menu]; simp) rfl rfl
  obtain ⟨id,e,_,mem⟩ := exitAttempt _ _ ⟨_,mem0⟩
  rw [menu] at mem
  simp at mem
  subst id
  rw [e]
  rfl

theorem atTenth (i : LifecycleStart.StartInput) (q : String) :
    (decideMove h4 (LifecycleClick.seen i) (SituatedMove.Example.bad i q)
      [LifecycleClick.pattern i] 0).move = .returned [("initial",[.notBetter])] := by
  have result := SituatedMove.Example.failed i q h4
  have why := SituatedMove.returned _ _ _ _ _ result
  rw [SituatedMove.Example.bad,SituatedMove.Example.v,(LifecycleClick.run_failed_fill i q).1] at why ⊢
  rw [typed i q _ _ (by
    simp [LifecycleClick.state,LifecycleClick.workerHistory,LifecycleClick.reported,
      LifecycleStart.row,LifecycleStart.start,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]),(exitReturn _ _).mpr why.2.2.1,
      ← why.2.2.2.1]
  rfl

theorem freshLeaders :
    (scan h4 view noneYet fresh freshFits 1).leaders = [none] ∧
    none ∉ (scan h4 view noneYet fresh freshFits 2).winners ∧
    (decide h4 view noneYet fresh freshFits 1).move = .returned (SituatedMove.reasons fresh) := by
  let i := SituatedFitRow.Example.only
  let g := SituatedFitRow.allowed view noneYet fresh (requests view fresh)
  have entries : ordinaryOrder view noneYet fresh = [i] :=
    single (ordinaryDistinct _ _ _) i (fun j _ => SituatedFitRow.Example.onlyEntry j)
      (ordinaryAll _ _ _ i)
  have ok : ∀ s j, g s j := fun _ _ =>
    ⟨fun i => Fin.elim0 i,fun i _ j _ _ =>
      (SituatedFitRow.Example.onlyEntry i).trans (SituatedFitRow.Example.onlyEntry j).symm⟩
  have two : plans g 4 [i] = [padded 4 [],padded 4 [i]] := by
    have seq : sequences g 4 [i] = [[],[i]] := by
      unfold sequences
      rw [List.sublists_singleton]
      simp only [List.filter_cons,List.filter_nil,List.length_cons,List.length_nil,ok,and_true,decide_eq_true_eq]
      norm_num
      simp [List.permutations]
    rw [plans,seq,List.dedup_eq_self.mpr]
    · rfl
    · simp [show padded 4 [] ≠ padded 4 [i] from fun h =>
        (show (Move.handOver : Move _ Empty) ≠ .addSquare i by simp) (congrFun h 0)]
  have plain : extra view fresh = [] :=
    SituatedNextMove.noExtra _ _ fun r _ => LifecycleSplit.noEarlyAsk _ _ _ _
  have req : requests view fresh ≠ ∅ := by simp [freshRequest]
  have size : count (T := 4) view noneYet fresh = 2 := by
    rw [count,if_pos plain,if_neg req,entries,two]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [scan,if_pos plain,if_neg req,entries]
    unfold Record.leaders compare
    dsimp only
    rw [two]
    simp [PlanSearch.search,PlanSearch.leaders,PlanSearch.run,padded,moves,show
      ∀ (a : ENNReal) (u : Move (SituatedFitRow.Entry noneYet (requests view fresh)) Empty),
        (if Move.handOver = u then a else 0) ≤ a from by intros; split <;> simp]
    rfl
  · rw [winners _ _ _ _ _ _ ((lengths _ _ _ _ _ _).2.1.mpr size.le)]
    exact SituatedNoReturn.noHand _ _ _ _ _ noFills.1 (.inr (Finset.nonempty_iff_ne_empty.mpr req))
  · rw [(exhaustion _ _ _ _ _ _ (by rw [size]; decide)).1,(exitReturn _ _).mpr noFills.1]
    rfl

/-! The two orders of the pair have the same score. Compare only the
weights already used by PlanSearch, with the original start observation. -/
open SituatedNoReturn (model law point visibleCost price evaluated)
open SituatedTypingChoice (preference entropy)

local instance : DecidableEq Two := inferInstanceAs (DecidableEq (SituatedFitRow.Entry catalogue MixedRequests))

abbrev forecast := SituatedFitRow.prediction view catalogue mixed MixedRequests
abbrev wish := SituatedMissionTrial.wanted mixed
section Symmetry
variable (xx : ModelTrial V A 3) (z : Finset V) (q : EndPrediction V A Empty)
  (w : Finset V) (idle : ∀ p y t, p.phase ≠ .justHanded → q.mass p y t = if t = y then 1 else 0)
  (hm : xx.gen.model = model z q)
  (hc : xx.gen.C = preference w) (hn : xx.novelty = fun _ _ => 0)
abbrev firstCost (n : ℕ) :=
  (↑(Real.log (1/2 / price (A := A) w z n)) : EReal) + ↑entropy
abbrev position (i : A) := step (Move.addSquare i) (start (J := Empty))
abbrev goal (i : A) := step .handOver (position i)
abbrev pairGoal (i j : A) := step .handOver (step (.addSquare j) (position i))
abbrev endCost (p : Partial A Empty) (n : ℕ) :=
  (↑(visibleCost w (q.mass p (z)) +
    Real.log (1 / price (A := A) w ∅ n)) : EReal)

set_option maxHeartbeats 800000 in
include idle hm hc hn in
theorem singleG (h : z = ∅) (i : A) : G xx z (padded 3 [i]) =
    firstCost (A := A) z w 1 + (↑(Real.log (1 / price (A := A) w z 2)) : EReal) + endCost z q w (goal i) 3 := by
  rw [evaluated _ _ q hm hn,Preference.shift,hc,hm,horizonEFE,Fin.sum_univ_three]
  let σ := policySeq xx.horizon_pos (padded 3 [i])
  have first : σ 0 = .addSquare i := rfl
  have rest : ∀ k, σ (k+1) = .handOver := by
    intro k
    simp [σ,policySeq,padded,moves]
    intro h
    have : k < 2 := by omega
    interval_cases k <;> rfl
  have r := SituatedNoReturn.addRoll z q idle σ i first rest 1
  obtain ⟨p,_,_,hp,_,roll⟩ := r
  rw [hp rfl,if_pos (by decide : 1 ≤ 1)] at roll
  have e := SituatedNoReturn.advance _ _ _ _ _ _ roll
  rw [rest,show (fun y => ∑ t, point z t * q.mass (goal i) t y) =
      q.mass (goal i) z from by funext y; simp [point]] at e
  have at3 := SituatedNoReturn.finalValue z q w σ 3
    (step .handOver (goal i)) (q.mass (goal i) (z)) e rfl
    (q.nonneg _ _) (q.rowsum _ _)
  have at2 := SituatedNoReturn.finalValue z q w σ 2
    (goal i) (point (z)) roll rfl (by intro z; unfold point; split <;> norm_num)
    (by simp [point])
  change stepTerm (model z q) σ 1 (preference w).mass +
    stepTerm (model z q) σ 2 (preference w).mass +
    stepTerm (model z q) σ 3 (preference w).mass = _
  rw [SituatedNoReturn.firstValue z q idle w i σ first rest,at2,at3]

  have v : visibleCost w (point z) = 0 := by
    simp [SituatedNoReturn.visibleCost,point,h,factWeight]
  rw [v,zero_add]
  unfold firstCost endCost
  rw [h]

set_option maxHeartbeats 800000 in
include idle hm hc hn in
theorem pairG (i j : A) : G xx z (padded 3 [i,j]) =
    firstCost (A := A) z w 1 + firstCost (A := A) z w 2 + (↑(Real.log (1 / price (A := A) w z 3)) : EReal) := by
  rw [evaluated _ _ q hm hn,Preference.shift,hc,hm,horizonEFE,Fin.sum_univ_three]
  let σ := policySeq xx.horizon_pos (padded 3 [i,j])
  let a := policySeq xx.horizon_pos (padded 3 [i])
  have first : a 0 = .addSquare i := rfl
  have rest : ∀ k, a (k+1) = .handOver := by
    intro k
    simp [a,policySeq,padded,moves]
    intro h
    have : k < 2 := by omega
    interval_cases k <;> rfl
  have e1 := SituatedNoReturn.advance _ _ _ _ _ _ (SituatedNoReturn.initialRoll z q idle σ)
  rw [SituatedNoReturn.stationary _ idle _ (by simp [start])] at e1
  have e2 := SituatedNoReturn.advance _ _ _ _ _ _ e1
  rw [SituatedNoReturn.stationary _ idle _ (by simp [σ,policySeq,padded,moves,step,start])] at e2
  rw [show σ 0 = .addSquare i from rfl,show σ 1 = .addSquare j from rfl] at e2
  change rolloutState (model z q) σ 2 = law q (step (.addSquare j) (position i)) (point (z)) at e2
  have e3 := SituatedNoReturn.advance _ _ _ _ _ _ e2
  rw [SituatedNoReturn.stationary _ idle _ (by simp [position,step,start])] at e3
  rw [show σ 2 = .handOver from rfl] at e3
  change rolloutState (model z q) σ 3 = law q (pairGoal i j) (point (z)) at e3
  change stepTerm (model z q) σ 1 (preference w).mass +
    stepTerm (model z q) σ 2 (preference w).mass +
    stepTerm (model z q) σ 3 (preference w).mass = _
  have one : stepTerm (model z q) σ 1 (preference w).mass = firstCost (A := A) z w 1 := by
    refine (stepTerm_congr _ 1 _ (σ' := a) ?_).trans (SituatedNoReturn.firstValue _ _ idle w i a first rest)
    intro m hm
    obtain rfl : m = 0 := by omega
    rfl
  rw [one]
  have v := (SituatedNoReturn.stepBound _ _ w σ 3 _ _ e3
    (by intro z h; simp [point] at h; rw [h])
    (by intro z; unfold point; split <;> norm_num)).2 rfl rfl
  rw [v]
  have eq : stepTerm (model z q) σ 2 (preference w).mass = firstCost (A := A) z w 2 := by
    let p := step (.addSquare j) (position i)
    have hp : p.last ≠ none := by simp [p,position,step,start]
    change rolloutState (model z q) σ 2 = law q p (point z) at e2
    let C := (preference (I := A) (J := Empty) w).mass 2
    let f := predictedOutcome (model z q) σ 2
    have pos (o : SituatedTypingChoice.O V A Empty) : 0 < C o :=
      div_pos (canonicalPlan_pos _ _ _) (by norm_num)
    have no : ¬ ∃ o, 0 < f o ∧ C o = 0 := fun ⟨o,_,e⟩ => (pos o).ne' e
    rw [stepTerm,SituatedNoReturn.ambiguity _ _ _ _ _ _ e2,if_neg hp,stepRisk,if_neg no]
    congr 1
    apply congrArg
    let u : SituatedTypingChoice.O V A Empty :=
      (SituatedNoReturn.reading p (z),some LifecycleHole.TypingVerdict.adequate)
    let v : SituatedTypingChoice.O V A Empty :=
      (SituatedNoReturn.reading p (z),some LifecycleHole.TypingVerdict.inadequate)
    rw [← Finset.sum_sdiff (show ({u,v} : Finset (SituatedTypingChoice.O V A Empty)) ⊆ Finset.univ by simp)]
    have diff : ∑ o ∈ Finset.univ \ {u,v}, (if 0 < f o then f o * Real.log (f o / C o) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro o ho
      have ne := (Finset.mem_sdiff.mp ho).2
      have zero : f o = 0 := by
        unfold f
        rw [SituatedNoReturn.projected _ _ _ _ _ _ e2]
        split
        · rename_i h
          by_cases eq : o.1.1.1 = z
          · rw [eq] at h
            cases d : o.2
            · simp [SituatedNoReturn.verdict,hp]
            · rename_i t
              cases t
              · exact (ne (Finset.mem_insert.mpr (.inl (Prod.ext h d)))).elim
              · exact (ne (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Prod.ext h d))))).elim
          · simp [point,eq]
        · rfl
      simp [zero]
    rw [diff,zero_add,Finset.sum_pair (show u ≠ v by simp [u,v])]
    have ea : f u = 1/2 := by simp [f,SituatedNoReturn.projected _ _ _ _ _ _ e2,u,
      SituatedNoReturn.reading,point,SituatedNoReturn.verdict,hp]
    have eb : f v = 1/2 := by simp [f,SituatedNoReturn.projected _ _ _ _ _ _ e2,v,
      SituatedNoReturn.reading,point,SituatedNoReturn.verdict,hp]
    dsimp only [f,C] at ea eb
    rw [ea,eb,if_pos (by norm_num),if_pos (by norm_num)]
    change 1/2 * Real.log (1/2 / price (A := A) w z 2) +
      1/2 * Real.log (1/2 / price (A := A) w z 2) = _
    ring
  rw [eq]
end Symmetry

theorem atStart : finish mixed = ∅ := by
  simp [finish,mixed,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,LifecycleFirstFit.Example.two,
    LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
    LifecycleFirstFit.Example.other,LifecycleStart.row]

theorem draw (i : Two) :
    forecast.mass (goal i) (finish mixed) =
      SituatedTypingChoice.Forecast.mix (1/4) ∅ (SituatedFitRow.yields catalogue mixed MixedRequests i) := by
  have free : SituatedHandOver.free mixed := by
    apply SituatedHandOver.noNeeds
    intro r hr
    change r ∈ [LifecycleStart.row LifecycleFirstFit.Example.input,LifecycleFirstFit.Example.other] at hr
    simp at hr
    rcases hr with rfl|rfl <;> rfl
  have ch (j : String) : SituatedFitRow.requestChance mixed j = 1/4 :=
    (SituatedFitRow.freshRequestChance mixed j (by simp [mixed]) (by simp [mixed])).trans
      SituatedTypingChoice.Forecast.fresh
  have ci : SituatedFitRow.chanceOf catalogue mixed MixedRequests i = 1/4 := by
    cases i <;> exact ch _
  funext z
  simp only [forecast,SituatedFitRow.prediction,SituatedHandOver.contextFree _ _ free,
    SituatedHandOver.predict,if_pos (show (goal i).phase = .justHanded from rfl),
    SituatedHandOver.units,noFills.2,show (goal i).squares = {i} from rfl,Finset.image_empty,
    Finset.empty_union,Finset.image_singleton,SituatedHandOver.one,Sum.elim_inr,ci,atStart]

theorem cost (i : Fin 3) (mem : i ∈ wish) :
    visibleCost wish (SituatedTypingChoice.Forecast.mix (1/4) ∅ {i}) =
      3/4 * Real.log (3/4) + 1/4 * Real.log (1/4 / 3) := by
  unfold visibleCost
  rw [← Finset.sum_sdiff (show ({∅,{i}} : Finset (Finset (Fin 3))) ⊆ Finset.univ by simp)]
  have zero : ∑ z ∈ Finset.univ \ {∅,{i}},
       SituatedTypingChoice.Forecast.mix (1/4) ∅ {i} z *
       Real.log (SituatedTypingChoice.Forecast.mix (1/4) ∅ {i} z / factWeight wish z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨a,b⟩ : z ≠ ∅ ∧ z ≠ {i} := by simpa using (Finset.mem_sdiff.mp hz).2
    simp [SituatedTypingChoice.Forecast.mix,a,b]
  rw [zero,zero_add,Finset.sum_pair (by simp)]
  norm_num [SituatedTypingChoice.Forecast.mix,factWeight,Finset.inter_eq_right.mpr
    (Finset.singleton_subset_iff.mpr mem),factBase]

theorem equalG :
    G x (finish mixed) (padded 3 [a]) = G x (finish mixed) (padded 3 [b]) ∧
    G x (finish mixed) (padded 3 [a,b]) = G x (finish mixed) (padded 3 [b,a]) := by
  have idle (p : Partial Two Empty) (y z : Finset (Fin 3)) (h : p.phase ≠ .justHanded) :
      forecast.mass p y z = if z = y then 1 else 0 := by
    simp [forecast,SituatedFitRow.prediction,SituatedHandOver.predict,h]
  have v : (1 : Fin 3) ∈ wish ∧ (2 : Fin 3) ∈ wish := by
    simp [wish,SituatedMissionTrial.wanted,mixed,LifecycleFirstFit.Example.two,
      LifecycleFirstFit.Example.other,LifecycleStart.row]
  constructor
  · rw [singleG x _ forecast wish idle rfl rfl rfl atStart a,
      singleG x _ forecast wish idle rfl rfl rfl atStart b]
    unfold endCost
    rw [draw,draw,SituatedAllowedPlans.Example.valueA,
      show SituatedFitRow.yields catalogue mixed MixedRequests b = {1} from rfl,cost _ v.1,cost _ v.2]
  · rw [pairG x _ forecast wish idle rfl rfl rfl a b,pairG x _ forecast wish idle rfl rfl rfl b a]


abbrev w := weight x (finish mixed)
abbrev ra := Action.typeHole "initial" (LifecycleClick.key LifecycleFirstFit.Example.alt)
abbrev rb := Action.fitRow "other"

theorem weights :
    w (padded 3 []) < w (padded 3 [a]) ∧
    w (padded 3 [a]) = w (padded 3 [b]) ∧
    w (padded 3 [a,b]) = w (padded 3 [b,a]) ∧
    0 < w (padded 3 [a,b]) := by
  have ok (p : Plan Two 3) (mem : p ∈ five) : Allowable allowed p := by
    rw [← fivePlans] at mem
    exact (exactPlans _ _ (by simp [a,b]) (fun i => by
      rcases SituatedAllowedPlans.Example.entries i with rfl|rfl <;> simp) _).mp mem
  have val (p : Plan Two 3) (mem : p ∈ five) : w p = EReal.exp (-G x (finish mixed) p) :=
    SituatedNoReturn.weightValue _ _ allowed rfl rfl (SituatedNoReturn.zeroF _ _ forecast rfl) _ (ok p mem)
  have idle (p : Partial Two Empty) (y z : Finset (Fin 3))
      (h : p.phase ≠ .justHanded ∨ p.squares = ∅) : forecast.mass p y z = if z = y then 1 else 0 := by
    rcases h with e|e
    · simp [forecast,SituatedFitRow.prediction,SituatedHandOver.predict,e]
    · simp [forecast,SituatedFitRow.prediction,SituatedHandOver.predict,noFills.2,e,
        SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,SituatedHandOver.context,
        SituatedHandOver.massBy,SituatedHandOver.emptyEndpoint]
      split <;> simp
  have better := SituatedNoReturn.ScoreOrder h3 mixed allowed forecast idle
    (SituatedNoReturn.preserves _ _ _ _ _ _ _) a
  have ha : padded 3 [a] = SituatedNoReturn.add a := by
    funext j
    fin_cases j <;> rfl
  have hh : padded 3 ([] : List Two) = SituatedNoReturn.hand := by
    funext j
    fin_cases j <;> rfl
  have finiteG := (finite mixed x forecast rfl rfl rfl (padded 3 [a,b])).2
  rw [val _ (by simp [five]),val _ (by simp [five]),val _ (by simp [five]),
    val _ (by simp [five]),val _ (by simp [five])]
  refine ⟨?_,by rw [equalG.1],by rw [equalG.2],?_⟩
  · rw [ha,hh]
    exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr better)
  · have h := EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (lt_top_iff_ne_top.mpr finiteG))
    simpa using h

/-- The scan's actual sums for the three possible heads. The second order
of the pair arrives only on the fifth comparison. -/
theorem mixedLeaders :
    (mixedScan 0).leaders = [] ∧ (mixedScan 2).leaders = [some ra] ∧
    (mixedScan 4).leaders = [some ra] ∧
    (mixedScan 5).leaders = [some ra,some rb] ∧
    (mixedScan 6).leaders = [some ra,some rb] := by
  let h := w (padded 3 [])
  let u := w (padded 3 [a])
  let v := w (padded 3 [a,b])
  have lt : h < u := weights.1
  have pos : 0 < v := weights.2.2.2
  have top : h < u + v := lt.trans_le le_self_add
  have more : u < u + v := by
    have finiteW : u ≠ ⊤ := by
      intro e
      have up := (requestTotal h3 mixed view catalogue MixedRequests).2
      exact up (top_unique (e ▸ Finset.single_le_sum (f := w) (fun _ _ => zero_le)
        (Finset.mem_univ (padded 3 [a]))))
    exact ENNReal.lt_add_right finiteW pos.ne'
  have diff : a ≠ b := by simp [a,b]
  have all (m : Move Two Empty) : m = .handOver ∨ m = .addSquare a ∨ m = .addSquare b := by
    cases m with
    | handOver => exact .inl rfl
    | addJoining j => exact j.elim
    | addSquare i =>
      rcases SituatedAllowedPlans.Example.entries i with rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  have best (f : Move Two Empty → ENNReal) (m : Move Two Empty) :
      (∀ j, f j ≤ f m) ↔ f .handOver ≤ f m ∧ f (.addSquare a) ≤ f m ∧ f (.addSquare b) ≤ f m := by
    refine ⟨fun h => ⟨h _,h _,h _⟩,?_⟩
    rintro ⟨h,j,k⟩ l
    rcases all l with rfl|rfl|rfl
    · exact h
    · exact j
    · exact k
  let f := Sum.elim (typing catalogue) (fun i : ↥MixedRequests => Action.fitRow i.val)
  have lead (n : ℕ) : (mixedScan n).leaders =
      ((PlanSearch.leaders (fun p : Plan Two 3 => p 0) (PlanSearch.run (fun p => p 0) w n five)).map
        (SituatedNextMove.translate f)).reverse.dedup.reverse := by
    unfold mixedScan compare
    rw [fivePlans]
    rfl
  rw [lead,lead,lead,lead,lead]
  have aa : (padded 3 [a]) (0 : Fin 3) = .addSquare a := rfl
  have ab : (padded 3 [a,b]) (0 : Fin 3) = .addSquare a := rfl
  have bb : (padded 3 [b]) (0 : Fin 3) = .addSquare b := rfl
  have ba : (padded 3 [b,a]) (0 : Fin 3) = .addSquare b := rfl
  have zero : (padded 3 ([] : List Two)) (0 : Fin 3) = .handOver := rfl
  simp only [PlanSearch.leaders,PlanSearch.run,five,List.map_cons,List.map_nil,zero,aa,ab,bb,ba,
    ← weights.2.1,← weights.2.2.1,← show h = w (padded 3 []) from rfl,
    ← show u = w (padded 3 [a]) from rfl,← show v = w (padded 3 [a,b]) from rfl]
  simp [diff,Ne.symm diff,best,lt.not_ge,lt.le,top.not_ge,top.le,more.not_ge,more.le]
  rw [show SituatedNextMove.translate f (.addSquare a) = some ra from rfl,
    show SituatedNextMove.translate f (.addSquare b) = some rb from rfl]
  simp [ra,rb]


open LifecycleFirstFit.Example (input alt other two)
open LifecycleStart (row)

theorem mixedOrder : ordered view mixed = [ra,rb] := by
  have named : LifecycleClick.fitsInHand view mixed (row input) = [LifecycleClick.key alt] := by
    unfold LifecycleClick.fitsInHand
    rw [show mixed.trail = [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅)] from rfl]
    simp only [List.filterMap_cons,List.filterMap_nil]
    rw [if_pos]
    · rfl
    exact ⟨alt,rfl,⟨rfl,rfl,by simp [view,LifecycleClick.key]⟩,by simp [LifecycleClick.refused,mixed],
      SituatedFitRow.Example.mixedEligible⟩
  have otherNone : LifecycleClick.fitsInHand view mixed other = [] := by
    simp [LifecycleClick.fitsInHand,mixed,LifecycleClick.listedPattern,other,row,LifecycleClick.note,
      LifecycleClick.citation,alt,LifecycleFirstFit.Example.pattern]
    grind
  have full : LifecycleClick.fullInHand view mixed (row input) :=
    ⟨_,_,List.mem_singleton_self _,by rw [named]; exact List.mem_singleton_self _,rfl,rfl,⟨rfl,rfl⟩,by
      simp [LifecycleClick.owed,finish,mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,
        LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,LifecycleClick.note,alt,LifecycleFirstFit.Example.pattern]⟩
  have one := LifecycleClick.oneKey _ _ _ _ named full
  rw [ordered,noExtra]
  simp only [List.map_nil,SituatedNextMove.beforeFit_nil,show mixed.mission.rows = [row input,other] from rfl,
    List.flatMap_cons,List.flatMap_nil,LifecycleClick.offer,one,if_neg (LifecycleClick.noFull _ _ _ otherNone),
    if_pos full,show LifecycleClick.typingKeys view mixed other = [] by simp [LifecycleClick.typingKeys,otherNone]]
  simp [LifecycleClick.needsWrite,LifecycleClick.canFill,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,mixed,two,LifecycleFirstFit.Example.mission,
    LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,ra,rb]

theorem selected : SituatedMove.move view mixed h3 mixedFits =
    .act ra [some ra,some rb] [] := by
  have best : SituatedNextMove.winners view catalogue mixed h3 mixedFits = {some ra,some rb} := by
    rw [← winners _ _ _ _ _ 5 ((lengths _ _ _ _ _ _).2.1.mpr fiveCount.le),
      mixedRun,Record.winners,mixedLeaders.2.2.2.1]
    simp
  have add : first (ordered view mixed) (SituatedNextMove.additions view catalogue mixed h3 mixedFits) =
      some ra := by
    rw [mixedOrder,first,List.find?_cons,decide_eq_true (by
      rw [SituatedNextMove.addition,best]; simp)]
  have openRow : delivered mixed = false := by
    simp [delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,mixed,two,
      LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row]
  unfold SituatedMove.move SituatedNextMove.choose
  simp only [openRow,Bool.false_eq_true,if_false,add,Option.map_none,Option.getD_none,Option.getD_some]
  have add' : first (ordered view mixed)
      (SituatedChancesChoice.additions (SituatedNextMove.winners view catalogue mixed h3 mixedFits)) =
        some ra := add
  rw [add']
  simp [SituatedMove.ties,ra,rb,best,mixedOrder]

theorem noReason : SituatedMove.reasons mixed = [("initial",[]),("other",[])] := by
  simp [SituatedMove.reasons,SituatedMove.why,SituatedMove.given,SituatedMove.lackingList,
    LifecycleSplit.parentStatement,LifecycleClick.maySplit,LifecycleClick.narrow,LifecycleClick.settled,
    LifecycleClick.inHandParts,LifecycleClick.owed,LifecycleClick.note,LifecycleClick.citation,
    alt,LifecycleFirstFit.Example.pattern,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    LifecycleClick.canFill,LifecycleClick.waitingNeed,LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,
    mixed,two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff]

theorem mixedChoices :
    (decide h3 view catalogue mixed mixedFits 0).move = .returned [("initial",[]),("other",[])] ∧
    (decide h3 view catalogue mixed mixedFits 2).move = .returned [("initial",[]),("other",[])] ∧
    (decide h3 view catalogue mixed mixedFits 4).move = .returned [("initial",[]),("other",[])] ∧
    (decide h3 view catalogue mixed mixedFits 5).move = .act ra [some ra,some rb] [] ∧
    (decide h3 view catalogue mixed mixedFits 6).move = .act ra [some ra,some rb] [] := by
  simpa only [selected,noReason] using movesAtFuel

end Example
end
end DarkTower.WarMachine.SituatedPlanFuel
