import DarkTower.WarMachine.SituatedFitRow
import DarkTower.WarMachine.SituatedNeedsProduct
import DarkTower.WarMachine.LifecycleSplit

/-! # Named split forecasts (provisional on V-LEAN-78 and V-LEAN-80)

A proposal stands for one entry, with one adequacy reading. The parts are
credited by LifecyclePlanBoundary.credited. Item 78(a) models each chance
as conditional on its needs being done, independent given that condition.
This counts a common cause of two passes twice. Feasibility comes first.
A built part is already filled on acceptance and has no further draw.
This forecasts later work, without testing a parent statement or enacting a
split. A fit request reads the saved typing belief just as a typing does.
-/
namespace DarkTower.WarMachine.SituatedSplitRow
open DarkTower.AIF DarkTower.AIF.CascadeBuild
open LifecycleClick (ViewOn SavedOn prior typingBelief direct update)
open LifecycleFirstStep (obs)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleTurnEFE (attemptPolicy returnPolicy)
open LifecycleSplit (Proposal)
open SituatedTypingChoice.Forecast (chance passing pass adequateValue)
open SituatedHandOver (attempts rate bound added mass weight)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  (c : ViewOn V) (s : SavedOn V) (p : Proposal V)

abbrev wins := LifecycleClick.wins

theorem sameTest (i : String) : LifecycleClick.liveWins s.current (prior s (.attemptFill i)) ↔ SituatedHandOver.beats s i := Iff.rfl

def prob (b : ℚ) := pass (bound b)
theorem bounds (b : ℚ) : 0 ≤ prob b ∧ prob b ≤ 1 := by
  have lo : (0:ℝ) ≤ bound b := by exact_mod_cast le_max_left (0:ℚ) (min 1 b)
  have hi : (bound b : ℝ) ≤ 1 := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 b)
  rw [prob, passing]
  constructor <;> linarith

def post (a : LifecycleSplit.Part V) := update a.share .passingWitness
def fillChance (a : LifecycleSplit.Part V) (current : Option LifecyclePreferenceTable.Readout := none) :=
  if LifecycleClick.liveWins current (post a) then prob (post a) else 0
def approval := (LifecycleFirstStep.Defaults.proposalAdequacy : ℝ) * ∏ i : Fin p.parts.length, prob (p.parts.get i).share
theorem approvalBounds : 0 ≤ approval p ∧ approval p ≤ 1 := by
  have lo : (0:ℝ) ≤ LifecycleFirstStep.Defaults.proposalAdequacy := by norm_num [LifecycleFirstStep.Defaults.proposalAdequacy]
  have hi : (LifecycleFirstStep.Defaults.proposalAdequacy : ℝ) ≤ 1 := by norm_num [LifecycleFirstStep.Defaults.proposalAdequacy]
  exact ⟨mul_nonneg lo (Finset.prod_nonneg fun i _ => (bounds _).1),
    mul_le_one₀ hi (Finset.prod_nonneg fun i _ => (bounds _).1)
      (Finset.prod_le_one (fun i _ => (bounds _).1) (fun i _ => (bounds _).2))⟩

def parent := p.parent.hole.id
def fallback := if parent p ∈ attempts c s then {parent p} else (∅ : Finset String)
open SituatedHandOver (massBy massByTotal massByPositive result SameTable)
open LifecycleSplit (install)

def flatPart (p : Proposal V) :=
  p.parent.needs.getD [] = [] ∧ ∀ a ∈ p.parts, a.needs = [] ∧ a.built = none

def freshParts (p : Proposal V) :=
  (Finset.univ : Finset (Fin p.parts.length)).filter fun i => (p.parts.get i).built.isNone

omit [Fintype V] [DecidableEq V] in
theorem freshBounds (a : LifecycleSplit.Part V) (current : Option LifecyclePreferenceTable.Readout := none) :
    0 ≤ fillChance a current ∧ fillChance a current ≤ 1 := by
  unfold fillChance
  split
  · exact bounds _
  · simp

/-- The stand-alone accepted law covers the proposal's own parts.
The independent draw is the simple branch. For credit released outside
the proposal, including dependent work, use the joint result of prediction. -/
def accepted :=
  if flatPart p then
    mass (fun i => (p.parts.get i).goal) (fun i => fillChance (p.parts.get i) s.current) Finset.univ ∅
  else massBy (fun i => fillChance (p.parts.get i) s.current) (freshParts p)
    (fun u => result s (install s p) (u.image fun i => (p.parts.get i).id) (fun _ => none) ∅)

def refused :=
  if SituatedHandOver.free s then mass s.mission.wantOf (rate s) (fallback c s p) ∅
  else massBy (rate s) (fallback c s p) (fun u => result s s u (fun _ => none) ∅)

/-- A proposal in isolation. For simultaneous hand-over, prediction draws
its approval and the outside work together before looking at credit. -/
def forecast (z : Finset V) :=
  approval p * accepted s p z + (1 - approval p) * refused c s p z

theorem nonneg (z : Finset V) : 0 ≤ forecast c s p z := by
  have pos {K : Type} [DecidableEq K] (y : K → Finset V) (q : K → ℝ) (d : Finset K)
      (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : 0 ≤ mass y q d ∅ z := by
    exact massByPositive q d (fun u => ∅ ∪ u.biUnion y) h z
  refine add_nonneg (mul_nonneg (approvalBounds p).1 ?_)
    (mul_nonneg (sub_nonneg.mpr (approvalBounds p).2) ?_)
  · unfold accepted
    split
    · exact pos _ _ _ (fun _ => freshBounds _ _)
    · exact massByPositive _ _ _ (fun _ => freshBounds _ _) _
  · unfold refused
    split
    · exact pos _ _ _ (SituatedHandOver.rateBounds s)
    · exact massByPositive _ _ _ (SituatedHandOver.rateBounds s) _

theorem total : ∑ z, forecast c s p z = 1 := by
  have sum {K : Type} [DecidableEq K] (y : K → Finset V) (q : K → ℝ) (d : Finset K) :
      ∑ z, mass y q d ∅ z = 1 := massByTotal q d (fun u => ∅ ∪ u.biUnion y)
  have a : ∑ z, accepted s p z = 1 := by
    unfold accepted
    split
    · exact sum _ _ _
    · exact massByTotal _ _ _
  have b : ∑ z, refused c s p z = 1 := by
    unfold refused
    split
    · exact sum _ _ _
    · exact massByTotal _ _ _
  simp only [forecast,Finset.sum_add_distrib,← Finset.mul_sum,a,b]
  ring

open LifecycleTurn LifecycleTurnModel LifecycleTurnEFE PolicyHorizon PolicyRollout

theorem score (b : ℚ) :
    (direct b).expectedFreeEnergy obs attemptPolicy 0 =
      ↑(let q := prob b
        q * Real.log (q * (33/8)) + (1-q) * Real.log ((1-q) * 33) -
          (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10)) : ℝ) :=
  LifecycleClick.attemptScore b

theorem monotoneWin {x y : ℚ} (le : x ≤ y) (ok : wins x) : wins y :=
  LifecycleClick.monotoneWin le ok

/-- The shares come from this row, regardless of its typing. -/
abbrev sharesMatch := LifecycleSplit.sharesMatch s p

theorem below (base : (s.current.getD LifecyclePreferenceTable.startReadout).learned = none)
    (plain : LifecycleClick.chanceReading s = none)
    (ok : sharesMatch s p) (h : ∀ a ∈ p.parts, ¬ LifecycleClick.liveWins s.current (post a))
    (free : flatPart p) :
    forecast c s p = refused c s p := by
  have zero {K : Type} [DecidableEq K] (y : K → Finset V) (q : K → ℝ) (d : Finset K)
      (off : ∀ i ∈ d, q i = 0) (z : Finset V) :
      mass y q d ∅ z = if z = ∅ then 1 else 0 := by
    unfold mass
    rw [Finset.sum_eq_single ∅]
    · have eq : ∏ i ∈ d, (1-q i) = 1 := Finset.prod_eq_one fun i hi => by rw [off i hi,sub_zero]
      simp [weight,eq]
    · intro u hu ne
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      have eq := off i (Finset.mem_powerset.mp hu hi)
      simp [weight,Finset.prod_eq_zero hi eq]
    · simp
  have decline : parent p ∉ attempts c s := by
    intro mem
    have win := (sameTest s _).mpr ((SituatedHandOver.offered c s _).mp mem).2
    unfold parent at win
    rw [LifecycleClick.priorWithoutReading _ _ plain,← ok.2.1] at win
    obtain ⟨a,rest,eq⟩ := List.exists_cons_of_ne_nil ok.1
    have ah := ok.2.2 a (by simp [eq])
    have restBound : (rest.map LifecycleSplit.Part.share).prod ≤ 1 := by
      have hr : ∀ x ∈ rest, 0 ≤ x.share ∧ x.share ≤ 1 :=
        fun x hx => ok.2.2 x (by simp [eq,hx])
      clear eq win ok h
      induction rest with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons,List.prod_cons]
        exact mul_le_one₀ (hr x (by simp)).2 (List.prod_nonneg (by simpa using
          (show ∀ y ∈ xs, 0 ≤ y.share from fun y hy => (hr y (by simp [hy])).1)))
          (ih fun y hy => hr y (by simp [hy]))
    apply h a (by simp [eq])
    apply LifecycleClick.liveMonotone _ base _ win
    rw [LifecycleSplit.before,eq,List.map_cons,List.prod_cons]
    apply le_trans (mul_le_of_le_one_right ah.1 restBound)
    simp [post,update,provisional,LifecycleTurn.Examples.instrument]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg ah.1 (sub_nonneg.mpr ah.2)]
  funext z
  have no : fallback c s p = ∅ := if_neg decline
  have empty : refused c s p z = if z = ∅ then 1 else 0 := by
    unfold refused
    split <;> simp [no,mass,massBy,weight,SituatedHandOver.idleResult]
  rw [forecast,accepted,if_pos free,empty,zero]
  · ring
  · intro i _
    exact if_neg (h _ (List.get_mem _ _))

open LifecycleFirstFit (Catalogue)
open SituatedMissionTrial (I eligible)
open SituatedFitRow (requests)
/-- The extra entries are a question about a row or a named answer awaiting
review. A question uses the starting chance for typing this row. -/
abbrev Candidate (V : Type) [Fintype V] [DecidableEq V] := String ⊕ Proposal V
def rowId : Candidate V → String := Sum.elim id parent
def chanceFor : Candidate V → Finset V → ℝ
  | .inl id => SituatedTypingChoice.Forecast.mix added ∅ (s.mission.wantOf id)
  | .inr p => forecast c s p

theorem chancePositive (i : Candidate V) (z : Finset V) : 0 ≤ chanceFor c s i z := by
  cases i with
  | inl id =>
    simp only [chanceFor,SituatedTypingChoice.Forecast.mix]
    split <;> split <;> norm_num [added,SituatedTypingChoice.Forecast.fresh]
  | inr p => exact nonneg c s p z

theorem chanceTotal (i : Candidate V) : ∑ z, chanceFor c s i z = 1 := by
  cases i with
  | inl id =>
    simp [chanceFor,SituatedTypingChoice.Forecast.mix,Finset.sum_add_distrib]
  | inr p => exact total c s p

def readyEntry (s : SavedOn V) : Candidate V → Prop
  | .inl _ => True
  | .inr p => sharesMatch s p

variable (fits : Catalogue V) (rs : Finset String) (ps : Finset (Candidate V))
abbrev Base := SituatedFitRow.Entry fits rs
abbrev Entry := Base fits rs ⊕ ↥ps

def typingChance (i : String) := SituatedFitRow.requestChance s i
theorem fresh (i : String)
    (noFault : ∀ q o p b ids a, LifecycleClick.EntryOn.fill q o p b ids (some a) ∈ s.trail →
      o.holeId = i → a.typingAfter = none)
    (h : ∀ b omitted said found covered words reviewer, LifecycleClick.EntryOn.typing b omitted said found covered words reviewer ∈ s.trail → b.before.id ≠ i) :
    typingChance s i = added :=
  SituatedFitRow.freshRequestChance s i noFault h

def q : Base fits rs → ℝ :=
  Sum.elim (fun i => typingChance s (fits.get i).1.rowId) (fun i => typingChance s i.val)
theorem qBounds (i : Base fits rs) : 0 ≤ q s fits rs i ∧ q s fits rs i ≤ 1 := by
  cases i with
  | inr i => exact SituatedFitRow.requestBounds s i.val
  | inl i => exact SituatedFitRow.requestBounds s (fits.get i).1.rowId

def ordinary (rows : Finset String) :=
  SituatedHandOver.predict rows s.mission.wantOf (rate s)
    (SituatedFitRow.yields fits s rs) (q s fits rs) (SituatedHandOver.rateBounds s) (qBounds s fits rs)
    (SituatedHandOver.context s (SituatedFitRow.owner fits rs))

def project (d : Partial (Entry fits rs ps) Empty) : Partial (Base fits rs) Empty :=
  ⟨Finset.univ.filter (fun i => .inl i ∈ d.squares),d.joinings,d.phase,d.last.bind (Sum.elim some (fun _ => none))⟩
def active (d : Partial (Entry fits rs ps) Empty) := Finset.univ.filter (fun i : ↥ps => .inr i ∈ d.squares)
def remaining (d : Partial (Entry fits rs ps) Empty) :=
  attempts c s \ (active fits rs ps d).image (fun i => rowId i.val)

theorem replaces (d : Partial (Entry fits rs ps) Empty) (i : ↥ps) (h : Sum.inr i ∈ d.squares) :
    rowId i.val ∉ remaining c s fits rs ps d :=
  fun m => (Finset.mem_sdiff.mp m).2 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

/-- Actual approvals install their parts, including the inherited needs.
A declined split leaves its parent available for ordinary work. The
question itself stands for one typing and a later fill, as before. -/
def success : Candidate V → ℝ
  | .inl _ => added
  | .inr p => approval p

theorem successBounds (k : Candidate V) : 0 ≤ success k ∧ success k ≤ 1 := by
  cases k with
  | inl i => norm_num [success,added,SituatedTypingChoice.Forecast.fresh]
  | inr p => exact approvalBounds p

def simple (s : SavedOn V) (ks : Finset (Candidate V)) :=
  SituatedHandOver.free s ∧ ∀ k ∈ ks, match k with
    | .inl _ => True
    | .inr p => flatPart p

def installAll (s : SavedOn V) (ks : List (Candidate V)) :=
  ks.foldl (fun t k => match k with
    | .inl _ => t
    | .inr p => install t p) s

theorem installSame {s t : SavedOn V} (h : SameTable s t) (ks : List (Candidate V)) :
    SameTable (installAll s ks) (installAll t ks) := by
  induction ks generalizing s t with
  | nil => exact h
  | cons k ks ih =>
    cases k with
    | inl i => exact ih h
    | inr p =>
      apply ih
      refine ⟨?_,?_,h.2.2⟩
      · exact h.1.flatMap (fun _ _ => List.Perm.refl _)
      · funext i
        simp [install,LifecycleSplit.goals,h.2.1]

def freshWork (ks : Finset (Candidate V)) :=
  ks.biUnion fun k => match k with
    | .inl _ => ∅
    | .inr p => (p.parts.toFinset.filter fun a => a.built.isNone).image LifecycleSplit.Part.id

/-- Fresh slots take the supplied part's conditional chance directly. No
lookup by row position or second pass for a built part. -/
def partRate (s : SavedOn V) (ks : Finset (Candidate V)) (i : String) : ℝ :=
  let parts := ks.toList.flatMap fun k => match k with
    | .inl _ => []
    | .inr p => p.parts
  ((parts.find? fun a => a.id == i).map (fun a => fillChance a s.current)).getD 0

theorem partBounds (s : SavedOn V) (ks : Finset (Candidate V)) (i : String) :
    0 ≤ partRate s ks i ∧ partRate s ks i ≤ 1 := by
  unfold partRate
  dsimp only
  cases List.find? _ _ with
  | none => simp
  | some a => exact freshBounds a _

def selectedRows (ks : Finset (Candidate V)) :=
  ks.biUnion fun k => match k with
    | .inl i => {i}
    | .inr _ => ∅

def work (rows : Finset String) (ks yes : Finset (Candidate V)) :=
  (rows \ (yes.image rowId ∪ selectedRows ks)) ∪ freshWork yes

def grants (s : SavedOn V) (yes : Finset (Candidate V)) (u : Finset (Base fits rs)) (i : String) :=
  if i ∈ selectedRows yes then some (s.mission.wantOf i)
  else (u.toList.find? fun j => SituatedFitRow.owner fits rs j == i).map (SituatedFitRow.yields fits s rs)

def branch (s : SavedOn V) (rows : Finset String) (ordinary : Finset (Base fits rs))
    (ks yes : Finset (Candidate V)) (x : Finset V) :=
  let t := installAll s yes.toList
  massBy (Sum.elim (fun i => if i ∈ freshWork yes then partRate s yes i else rate s i) (q s fits rs))
    ((work rows ks yes).image Sum.inl ∪ ordinary.image Sum.inr)
    (fun u => result s t (u.biUnion fun k => Sum.elim (fun i => {i}) (fun _ => ∅) k)
      (grants fits rs s yes (u.biUnion fun k => Sum.elim (fun _ => ∅) (fun j => {j}) k)) x)

def joint (s : SavedOn V) (rows : Finset String) (ordinary : Finset (Base fits rs))
    (ks : Finset (Candidate V)) (x z : Finset V) :=
  ∑ yes ∈ ks.powerset, weight success ks yes * branch fits rs s rows ordinary ks yes x z

theorem jointPositive (rows : Finset String) (o : Finset (Base fits rs))
    (ks : Finset (Candidate V)) (x z : Finset V) : 0 ≤ joint fits rs s rows o ks x z := by
  refine Finset.sum_nonneg fun yes _ => mul_nonneg (SituatedHandOver.nonnegative _ _ successBounds _) ?_
  apply massByPositive
  rintro (i|i)
  · simp only [Sum.elim_inl]
    split
    · exact partBounds _ _ _
    · exact SituatedHandOver.rateBounds _ _
  · exact qBounds s fits rs i

theorem jointTotal (rows : Finset String) (o : Finset (Base fits rs))
    (ks : Finset (Candidate V)) (x : Finset V) : ∑ z, joint fits rs s rows o ks x z = 1 := by
  unfold joint
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,branch,massByTotal,mul_one]
  exact SituatedHandOver.total _ _

theorem jointPreserves (rows : Finset String) (o : Finset (Base fits rs))
    (ks : Finset (Candidate V)) (x z : Finset V)
    (pos : 0 < joint fits rs s rows o ks x z) : x ⊆ z := by
  by_contra no
  apply lt_irrefl (0:ℝ)
  apply pos.trans_le
  apply le_of_eq
  refine Finset.sum_eq_zero fun yes _ => mul_eq_zero_of_right _ ?_
  apply le_antisymm _ (by
    apply massByPositive
    rintro (i|i)
    · simp only [Sum.elim_inl]
      split
      · exact partBounds _ _ _
      · exact SituatedHandOver.rateBounds _ _
    · exact qBounds s fits rs i)
  apply le_of_not_gt
  exact fun h => no (SituatedHandOver.massByPreserves _ _ _ _ _ (fun _ => Finset.subset_union_left) h)

def choices (d : Partial (Entry fits rs ps) Empty) :=
  (active fits rs ps d).image (fun i => i.val)

/-- A replacement takes the place of the old attempt. Only the combined
trial supplies a displacement function. The split's declined branch still
keeps the ordinary parent draw. -/
abbrev retain {fits : Catalogue V} {rs : Finset String} (rows : Finset String) (hide : Option (Finset (Base fits rs) → Finset String))
    (sq : Finset (Base fits rs)) :=
  match hide with
  | none => rows
  | some f => rows \ f sq

/-- Without a need or a built part the original independent union applies.
Otherwise the draws share one table, including outside rows and their fills. -/
def prediction (hide : Option (Finset (Base fits rs) → Finset String) := none) :
    EndPrediction V (Entry fits rs ps) Empty where
  mass d x z :=
    let a := active fits rs ps d
    let b := project fits rs ps d
    let m := ordinary s fits rs (retain (remaining c s fits rs ps d) hide b.squares)
    if a = ∅ ∨ d.phase ≠ .justHanded then m.mass b x z else
    if ¬simple s (choices fits rs ps d) then
      joint fits rs s (retain (attempts c s) hide b.squares) b.squares (choices fits rs ps d) x z else
      ∑ y : ↥a → Finset V, (∏ i, chanceFor c s i.val.val (y i)) *
        m.mass b (x ∪ Finset.univ.biUnion y) z
  nonneg d x z := by
    dsimp only
    split
    · exact EndPrediction.nonneg _ _ _ _
    · split
      · exact jointPositive _ _ _ _ _ _ _ _
      exact Finset.sum_nonneg fun y _ =>
        mul_nonneg (Finset.prod_nonneg fun i _ => chancePositive c s _ _) (EndPrediction.nonneg _ _ _ _)
  rowsum d x := by
    dsimp only
    split
    · exact EndPrediction.rowsum _ _ _
    · split
      · exact jointTotal _ _ _ _ _ _ _
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,EndPrediction.rowsum,mul_one]
      rw [← Fintype.prod_sum (fun (i : ↥(active fits rs ps d)) z => chanceFor c s i.val.val z)]
      simp [chanceTotal]

theorem noProposals (d : Partial (Entry fits rs ∅) Empty) (x z : Finset V) :
    (prediction c s fits rs ∅).mass d x z =
      (ordinary s fits rs (attempts c s)).mass (project fits rs ∅ d) x z := by
  have empty : active fits rs ∅ d = ∅ := by ext i; exact (Finset.notMem_empty _ i.property).elim
  simp [prediction,remaining,empty,retain]

theorem unchanged :
    ordinary s fits rs (attempts c s) = SituatedFitRow.prediction c fits s rs := by
  have eq : q s fits rs = SituatedFitRow.chanceOf fits s rs := by
    funext i
    cases i with
    | inr i => rfl
    | inl i => rfl
  have changeQ (f g : Base fits rs → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
      (e : f = g) : SituatedHandOver.predict (attempts c s) s.mission.wantOf (rate s)
        (SituatedFitRow.yields fits s rs) f (SituatedHandOver.rateBounds s) hf (SituatedHandOver.context s (SituatedFitRow.owner fits rs)) =
        SituatedHandOver.predict (attempts c s) s.mission.wantOf (rate s)
        (SituatedFitRow.yields fits s rs) g (SituatedHandOver.rateBounds s) hg (SituatedHandOver.context s (SituatedFitRow.owner fits rs)) := by subst g; rfl
  exact changeQ _ _ _ _ eq

def owner : Entry fits rs ps → String :=
  Sum.elim (SituatedFitRow.owner fits rs) (fun i => rowId i.val)
def yields : Entry fits rs ps → Finset V :=
  Sum.elim (SituatedFitRow.yields fits s rs) (fun i => s.mission.wantOf (rowId i.val))
def partNames : Candidate V → Finset String
  | .inl _ => ∅
  | .inr p => (p.parts.map LifecycleSplit.Part.id).toFinset

def namedIds : Entry fits rs ps → Finset String :=
  Sum.elim (fun _ => ∅) fun i => partNames i.val

/-- Installation redirects live needs, but reads each draft's original
parent. Two reviews with a dependency must wait for separate choices. -/
def dependsOn : Candidate V → Candidate V → Prop
  | .inr a, .inr b => b.parent.hole.id ∈ a.parent.needs.getD []
  | _, _ => False

def related : Entry fits rs ps → Entry fits rs ps → Prop
  | .inr i, .inr j => dependsOn i.val j.val
  | _, _ => False

/-- Two reviews may be offered separately. They cannot both succeed in
one plan if they share a part id: the first puts it in used, and Valid.parts
forbids the second. draftBatch already separates names within one batch. -/
def allowed (sq : Finset (Entry fits rs ps)) (_ : Finset Empty) :=
  (∀ i, Sum.inl (Sum.inl i) ∈ sq → ∃ r, eligible c fits s i r) ∧
  (∀ i : ↥ps, Sum.inr i ∈ sq → readyEntry s i.val) ∧
  ∀ i ∈ sq, ∀ j ∈ sq, owner fits rs ps i = owner fits rs ps j ∨
    yields s fits rs ps i = yields s fits rs ps j ∨
    (¬ Disjoint (namedIds fits rs ps i) (namedIds fits rs ps j) ∨ related fits rs ps i j) → i = j

def oldAllowed (sq : Finset (Entry fits rs ps)) (_ : Finset Empty) :=
  (∀ i, Sum.inl (Sum.inl i) ∈ sq → ∃ r, eligible c fits s i r) ∧
  (∀ i : ↥ps, Sum.inr i ∈ sq → readyEntry s i.val) ∧
  ∀ i ∈ sq, ∀ j ∈ sq, owner fits rs ps i = owner fits rs ps j ∨
    yields s fits rs ps i = yields s fits rs ps j → i = j

def separate (ps : Finset (Candidate V)) :=
  ∀ i ∈ ps, ∀ j ∈ ps, i ≠ j → Disjoint (partNames i) (partNames j) ∧ ¬ dependsOn i j

theorem sameAllowed (h : separate ps) :
    allowed c s fits rs ps = oldAllowed c s fits rs ps := by
  funext sq empty
  apply propext
  constructor
  · intro ok
    exact ⟨ok.1,ok.2.1,fun i hi j hj e => ok.2.2 i hi j hj (e.imp id Or.inl)⟩
  · intro ok
    refine ⟨ok.1,ok.2.1,fun i hi j hj e => ?_⟩
    rcases e with own|yield|overlap
    · exact ok.2.2 i hi j hj (.inl own)
    · exact ok.2.2 i hi j hj (.inr yield)
    · cases i <;> cases j <;> simp [namedIds,related] at overlap
      rename_i a b
      exact congrArg Sum.inr (Subtype.ext (by_contra fun ne =>
        let apart := h a.val a.property b.val b.property ne
        overlap.elim (fun hd => hd apart.1) apart.2))

theorem onePerName {sq : Finset (Entry fits rs ps)} (ok : allowed c s fits rs ps sq ∅)
    {i j : ↥ps} (hi : Sum.inr i ∈ sq) (hj : Sum.inr j ∈ sq)
    {x : String} (a : x ∈ partNames i.val) (b : x ∈ partNames j.val) : i = j :=
  Sum.inr.inj (ok.2.2 _ hi _ hj (.inr (.inr (.inl (fun dis => Finset.disjoint_left.mp dis a b)))))

theorem uniqueName {d : Partial (Entry fits rs ps) Empty} (ok : allowed c s fits rs ps d.squares ∅)
    {ks : Finset (Candidate V)} (sub : ks ⊆ choices fits rs ps d)
    {a b : Proposal V} (ha : Sum.inr a ∈ ks) (hb : Sum.inr b ∈ ks)
    {x : String} (xa : x ∈ a.parts.map LifecycleSplit.Part.id)
    (xb : x ∈ b.parts.map LifecycleSplit.Part.id) : a = b := by
  obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp (sub ha)
  obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp (sub hb)
  have both := onePerName c s fits rs ps ok (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    (x := x) (by simp [ei,partNames,xa]) (by simp [ej,partNames,xb])
  exact Sum.inr.inj (ei.symm.trans ((congrArg Subtype.val both).trans ej))

/-- The approved subset of a plan inherits its name separation. The
draft's own Valid.ids supplies uniqueness within each proposal. -/
theorem ownRate {d : Partial (Entry fits rs ps) Empty} (ok : allowed c s fits rs ps d.squares ∅)
    {ks : Finset (Candidate V)} (sub : ks ⊆ choices fits rs ps d)
    (ids : ∀ a : Proposal V, Sum.inr a ∈ ks → (a.parts.map LifecycleSplit.Part.id).Nodup)
    {a : Proposal V} (ha : Sum.inr a ∈ ks) {u : LifecycleSplit.Part V} (hu : u ∈ a.parts) :
    partRate s ks u.id = fillChance u s.current := by
  unfold partRate
  dsimp only
  have found : ∀ v, v ∈ ks.toList.flatMap (fun k => match k with
      | .inl _ => [] | .inr p => p.parts) → v.id = u.id → v = u := by
    intro v hv eq
    obtain ⟨k,hk,hv⟩ := List.mem_flatMap.mp hv
    cases k with
    | inl => simp at hv
    | inr b =>
      have same := uniqueName c s fits rs ps ok sub (Finset.mem_toList.mp hk) ha
        (List.mem_map.mpr ⟨v,hv,eq⟩) (List.mem_map.mpr ⟨u,hu,rfl⟩)
      subst b
      exact List.inj_on_of_nodup_map (ids a ha) hv hu eq
  cases h : List.find? _ _ with
  | none =>
    have bad := List.find?_eq_none.mp h u (List.mem_flatMap.mpr ⟨.inr a,Finset.mem_toList.mpr ha,hu⟩)
    simp at bad
  | some v =>
    have id : v.id = u.id := by simpa using List.find?_some h
    rw [found v (List.mem_of_find?_eq_some h) id]
    rfl

theorem supported {T : ℕ} (ht : 2 ≤ T) (π : Policy (Move (Entry fits rs ps) Empty) T) :
    0 < SituatedFitRow.weights
      (SituatedFitRow.buildTrial s (prediction c s fits rs ps) (allowed c s fits rs ps) ht) π ↔
      Allowable (allowed c s fits rs ps) π := by
  change 0 < (buildHabit (allowed c s fits rs ps) (Habit.uniform _) |>.weight π) ↔ _
  by_cases ok : Allowable (allowed c s fits rs ps) π <;> simp [buildHabit,Habit.uniform,ok]

theorem onePerRow {sq : Finset (Entry fits rs ps)} (ok : allowed c s fits rs ps sq ∅)
    {i j} (hi : i ∈ sq) (hj : j ∈ sq) (eq : owner fits rs ps i = owner fits rs ps j) : i = j :=
  ok.2.2 i hi j hj (.inl eq)

section Installation
open LifecycleSplit (child route replace goals Valid Part)
open LifecycleHoleRows (Row)

theorem routeFixed (r : Row) (h : p.parent.hole.id ∉ r.needs.getD []) : route p r = r := by
  cases eq : r.needs with
  | none => cases r; simp_all [route]
  | some xs =>
    simp [eq] at h
    have same : xs.flatMap (fun i => if i = p.parent.hole.id then p.parts.map Part.id else [i]) = xs := by
      clear eq
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        simp only [List.mem_cons,not_or] at h
        simp [Ne.symm h.1,ih h.2]
    cases r; simp_all [route]

theorem routeOrder (q : Proposal V) (ne : p.parent.hole.id ≠ q.parent.hole.id)
    (pq : q.parent.hole.id ∉ p.parts.map Part.id)
    (qp : p.parent.hole.id ∉ q.parts.map Part.id) (r : Row) :
    route q (route p r) = route p (route q r) := by
  cases eq : r.needs with
  | none => simp [route,eq]
  | some xs =>
    simp only [route,eq,Option.map_some,List.flatMap_assoc]
    congr 2
    apply List.flatMap_congr
    intro i _
    by_cases a : i = p.parent.hole.id
    · subst i
      have fix := congrArg Row.needs (routeFixed q {r with needs := some (p.parts.map Part.id)} pq)
      simpa [route,ne] using fix
    by_cases b : i = q.parent.hole.id
    · subst i
      have fix := congrArg Row.needs (routeFixed p {r with needs := some (q.parts.map Part.id)} qp)
      simpa [route,Ne.symm ne] using fix.symm
    simp [a,b]

theorem untouchedChildren (q : Proposal V) (ok : Valid ⟨s⟩ p)
    (pq : q.parent.hole.id ∉ p.parts.map Part.id)
    (needs : q.parent.hole.id ∉ p.parent.needs.getD []) :
    (p.parts.map (child p)).flatMap (replace q) = p.parts.map (child p) := by
  rw [List.flatMap_map]
  have fixed : ∀ a ∈ p.parts, replace q (child p a) = [child p a] := by
    intro a ha
    have diff : a.id ≠ q.parent.hole.id := fun eq => pq (List.mem_map.mpr ⟨a,ha,eq⟩)
    have h : q.parent.hole.id ∉ (child p a).needs.getD [] := by
      change q.parent.hole.id ∉ p.parent.needs.getD [] ++ a.needs
      exact fun m => (List.mem_append.mp m).elim needs fun n => pq (ok.earlier a ha _ n).1
    rw [replace,if_neg (show (child p a).hole.id ≠ q.parent.hole.id from diff),routeFixed q _ h]
  calc
    _ = p.parts.flatMap (fun a => [child p a]) := List.flatMap_congr fixed
    _ = _ := by rw [← List.flatMap_singleton' (p.parts.map (child p)),List.flatMap_map]

theorem parentOutside (q : Proposal V) (ok : Valid ⟨s⟩ p) (other : Valid ⟨s⟩ q) :
    q.parent.hole.id ∉ p.parts.map Part.id := by
  obtain ⟨r,hr,matchRow⟩ := other.available.1
  intro h
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
  exact (ok.parts a ha).2.1 (by
    simp only [LifecycleSplit.used,List.mem_append,List.mem_map]
    exact .inl (.inl ⟨r,hr.1,(LifecycleSplit.parentFields _ _ _ matchRow).1.trans eq.symm⟩))

theorem installPair (q : Proposal V) (ok : Valid ⟨s⟩ p) (other : Valid ⟨s⟩ q)
    (ne : p.parent.hole.id ≠ q.parent.hole.id)
    (dis : Disjoint (partNames (.inr p)) (partNames (.inr q)))
    (pq : q.parent.hole.id ∉ p.parent.needs.getD [])
    (qp : p.parent.hole.id ∉ q.parent.needs.getD []) (t : SavedOn V) :
    install (install t p) q = install (install t q) p := by
  have x := parentOutside s p q ok other
  have y := parentOutside s q p other ok
  have rows : (t.mission.rows.flatMap (replace p)).flatMap (replace q) =
      (t.mission.rows.flatMap (replace q)).flatMap (replace p) := by
    rw [List.flatMap_assoc,List.flatMap_assoc]
    apply List.flatMap_congr
    intro r _
    by_cases a : r.hole.id = p.parent.hole.id
    · have b : r.hole.id ≠ q.parent.hole.id := a.trans_ne ne
      rw [replace,if_pos a,replace,if_neg b,untouchedChildren s p q ok x pq]
      simp [replace,route,a]
    by_cases b : r.hole.id = q.parent.hole.id
    · rw [replace,if_neg a,replace,if_pos b,untouchedChildren s q p other y qp]
      simp [replace,route,b]
    rw [replace,if_neg a,replace,if_neg b]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,replace,
      show (route p r).hole.id ≠ q.parent.hole.id from b,
      show (route q r).hole.id ≠ p.parent.hole.id from a,if_false,routeOrder p q ne x y]
  have goal : goals q (install t p) = goals p (install t q) := by
    funext i
    simp only [goals,install]
    cases a : p.parts.find? (fun u => u.id == i) <;> cases b : q.parts.find? (fun u => u.id == i)
    all_goals try rfl
    rename_i u v
    have x : i ∈ partNames (.inr p) := by
      simp [partNames]
      exact ⟨u,List.mem_of_find?_eq_some a,by simpa using List.find?_some a⟩
    have y : i ∈ partNames (.inr q) := by
      simp [partNames]
      exact ⟨v,List.mem_of_find?_eq_some b,by simpa using List.find?_some b⟩
    exact (Finset.disjoint_left.mp dis x y).elim
  simp only [install] at goal
  simp only [install,rows,goal]

/-- A common outside dependent is fine. A draft whose parent needs another
selected parent is different: install reads its original needs, even if a
previous installation already redirected the live row. -/
theorem installOrder {d : Partial (Entry fits rs ps) Empty} (ok : allowed c s fits rs ps d.squares ∅)
    {ks ls : List (Candidate V)} (perm : ks.Perm ls) (sub : ∀ k ∈ ks, k ∈ choices fits rs ps d)
    (valid : ∀ a : Proposal V, Sum.inr a ∈ ks → Valid ⟨s⟩ a)
    (independent : ∀ a b : Proposal V, Sum.inr a ∈ ks → Sum.inr b ∈ ks →
      b.parent.hole.id ∉ a.parent.needs.getD []) :
    installAll s ks = installAll s ls := by
  unfold installAll
  apply perm.foldl_eq'
  intro i hi j hj t
  cases i with
  | inl => rfl
  | inr a =>
    cases j with
    | inl => rfl
    | inr b =>
      by_cases same : a = b
      · subst b; rfl
      apply installPair s a b (valid a hi) (valid b hj) _ _ (independent a b hi hj) (independent b a hj hi)
      · intro eq
        obtain ⟨i,ii,ei⟩ := Finset.mem_image.mp (sub _ hi)
        obtain ⟨j,jj,ej⟩ := Finset.mem_image.mp (sub _ hj)
        have both := onePerRow c s fits rs ps ok (Finset.mem_filter.mp ii).2 (Finset.mem_filter.mp jj).2
          (by simp [owner,ei,ej,rowId,parent,eq])
        exact same (Sum.inr.inj (ei.symm.trans ((congrArg Subtype.val (Sum.inr.inj both)).trans ej)))
      · apply Finset.disjoint_left.mpr
        intro x hx hy
        exact same (uniqueName c s fits rs ps ok (ks := choices fits rs ps d) (fun _ h => h)
          (sub _ hi) (sub _ hj) (by simpa [partNames] using hx) (by simpa [partNames] using hy))

theorem separateParents {d : Partial (Entry fits rs ps) Empty} (ok : allowed c s fits rs ps d.squares ∅)
    {a b : Proposal V} (ha : Sum.inr a ∈ choices fits rs ps d)
    (hb : Sum.inr b ∈ choices fits rs ps d) (different : a ≠ b) :
    b.parent.hole.id ∉ a.parent.needs.getD [] := by
  obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hb
  intro need
  have dep : related fits rs ps (.inr i) (.inr j) := by
    simp only [related,ei,ej,dependsOn]
    exact need
  have eq := Sum.inr.inj (ok.2.2 _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
    (.inr (.inr (.inr dep))))
  exact different (Sum.inr.inj (ei.symm.trans ((congrArg Subtype.val eq).trans ej)))

/-- The approved subset inherits both exclusions. A single draft's
own Valid.parentNotSelf covers the diagonal of installOrder. -/
theorem forecastOrder {d : Partial (Entry fits rs ps) Empty} (ok : allowed c s fits rs ps d.squares ∅)
    {ks ls : List (Candidate V)} (perm : ks.Perm ls) (sub : ∀ k ∈ ks, k ∈ choices fits rs ps d)
    (valid : ∀ a : Proposal V, Sum.inr a ∈ ks → Valid ⟨s⟩ a) :
    installAll s ks = installAll s ls := by
  apply installOrder c s fits rs ps ok perm sub valid
  intro a b ha hb
  by_cases eq : a = b
  · subst b
    exact (valid _ ha).parentNotSelf
  exact separateParents c s fits rs ps ok (sub _ ha) (sub _ hb) eq

/-- The order of installations can be replaced inside the summand
itself. Entry rates, the selected set, the grants and the refusal
branch continue to use the same sets. -/
theorem branchOrder {d : Partial (Entry fits rs ps) Empty} (ok : allowed c s fits rs ps d.squares ∅)
    (rows : Finset String) (u : Finset (Base fits rs)) (yes : Finset (Candidate V))
    (sub : yes ⊆ choices fits rs ps d) (ls : List (Candidate V)) (perm : yes.toList.Perm ls)
    (valid : ∀ a : Proposal V, Sum.inr a ∈ yes → Valid ⟨s⟩ a) (x : Finset V) :
    branch fits rs s rows u (choices fits rs ps d) yes x =
      massBy (Sum.elim (fun i => if i ∈ freshWork yes then partRate s yes i else rate s i) (q s fits rs))
        ((work rows (choices fits rs ps d) yes).image Sum.inl ∪ u.image Sum.inr)
        (fun v => result s (installAll s ls)
          (v.biUnion fun k => Sum.elim (fun i => {i}) (fun _ => ∅) k)
          (grants fits rs s yes (v.biUnion fun k => Sum.elim (fun _ => ∅) (fun j => {j}) k)) x) := by
  unfold branch
  rw [forecastOrder c s fits rs ps ok perm
    (fun k h => sub (Finset.mem_toList.mp h)) (fun k h => valid k (Finset.mem_toList.mp h))]

end Installation

variable {T : ℕ} (ht : 2 ≤ T)
def trial (_hand : SituatedFitRow.InHand c fits s) (proposals : List (Candidate V)) :=
  SituatedFitRow.buildTrial s (prediction c s fits (requests c s) proposals.toFinset)
    (allowed c s fits (requests c s) proposals.toFinset) ht

theorem proposalOrder (hand : SituatedFitRow.InHand c fits s) (l k : List (Candidate V)) (h : l.Perm k) :
    trial c s fits ht hand l ≍ trial c s fits ht hand k := by
  unfold trial
  have eq : l.toFinset = k.toFinset := by ext i; simp [h.mem_iff]
  rw [eq]

theorem order (t : SavedOn V) (cost : s.current = t.current) (perm : s.mission.rows.Perm t.mission.rows)
    (same : s.mission.wantOf = t.mission.wantOf) (held : LifecycleClick.finish s = LifecycleClick.finish t)
    (given : s.mission.stated.holds = t.mission.stated.holds)
    (trail : s.trail = t.trail)
    (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r)
    (credit : ∀ r ∈ s.mission.rows, LifecyclePlanBoundary.credited s.mission r ↔ LifecyclePlanBoundary.credited t.mission r)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup)
    (first : SituatedFitRow.InHand c fits s) (second : SituatedFitRow.InHand c fits t)
    (l : List (Candidate V)) : trial c s fits ht first l ≍ trial c t fits ht second l := by
  have menu := SituatedFitRow.sameMenu c s t perm same held trail waiting credit
  have ids : requests c s = requests c t := by simp [requests,menu]
  have wants : SituatedMissionTrial.wanted s = SituatedMissionTrial.wanted t := by
    ext x; simp [SituatedMissionTrial.wants,perm.mem_iff,same]
  have elig : eligible c fits s = eligible c fits t :=
    funext fun i => funext fun r => propext (SituatedFitRow.eligibility c s t perm same held trail fits i r)
  have beliefs := SituatedHandOver.permPrior s t perm
    (congrArg (fun x => x.bind (·.chances)) cost) unique
  have rates : rate s = rate t := by funext i; simp only [rate, beliefs]
  have chanceEq : typingChance s = typingChance t := by funext i; simp only [typingChance, SituatedFitRow.requestChance,SituatedHandOver.requestChance,LifecycleClick.typingOrder s t perm trail]
  have tables : SameTable s t := ⟨perm,same,given⟩
  have dist : chanceFor c s = chanceFor c t := by
    funext i z
    cases i <;> simp only [chanceFor,forecast,refused,fallback,attempts,SituatedHandOver.beats,
      LifecycleClick.beats,menu,beliefs,rates,same,cost,tables.freeEq,accepted]
    · rename_i p
      have inside : SameTable (install s p) (install t p) := installSame tables [.inr p]
      simp only [tables.resultEq tables,tables.resultEq inside]

  have stored := SituatedHandOver.permStoredPrior s t perm unique
  have allowedEq : readyEntry s = readyEntry t := by
    funext i
    cases i <;> simp only [readyEntry,sharesMatch,LifecycleSplit.sharesMatch,stored]
  have y : SituatedHandOver.yields fits s = SituatedHandOver.yields fits t := by
    funext i
    simp only [SituatedHandOver.yields,SituatedMissionTrial.credit,LifecycleClick.missing,held,same]
    rfl
  have together (r : Finset String) : joint fits r s = joint fits r t := by
    funext rows o ks x z
    unfold joint
    apply Finset.sum_congr rfl
    intro yes _
    have ts := installSame tables yes.toList
    have grant : grants fits r s yes = grants fits r t yes := by
      funext u i
      simp only [grants,same,SituatedFitRow.yields,y]
    simp only [branch,grant,rates,q,chanceEq,tables.resultEq ts,partRate,cost]
  have both (r : Finset String) :
      SituatedFitRow.buildTrial s (prediction c s fits r l.toFinset) (allowed c s fits r l.toFinset) ht =
      SituatedFitRow.buildTrial t (prediction c t fits r l.toFinset) (allowed c t fits r l.toFinset) ht := by
    have good : allowed c s fits r l.toFinset = allowed c t fits r l.toFinset := by
      funext a b
      apply propext
      simp only [allowed,elig,allowedEq,yields,SituatedFitRow.yields,y,same]
    simp only [SituatedFitRow.buildTrial,held,wants,good,prediction,ordinary,remaining,dist,simple,tables.freeEq,together,
      attempts,SituatedHandOver.beats,LifecycleClick.beats,cost,menu,beliefs,rates,q,chanceEq,SituatedFitRow.yields,y,
      SituatedHandOver.contextEq tables]
    simp only [same]
  unfold trial
  rw [ids,both]

namespace Example
open LifecycleSplit.Example (plan a b pattern)
open LifecycleStart (row)
def r := row LifecycleStart.Example.single
def named : Proposal Bool :=
  { plan with
    parent := r
    review := none
    parts := [{a with share := 3/4, vote := none, feasibility := none},
              {b with share := 2/3, vote := none, feasibility := none}] }
def other := { pattern r true Finset.univ with patternId := "whole", patternHash := "whole-v1" }
def narrow := { pattern r true {true} with patternId := "narrow", patternHash := "narrow-v1" }
def view : ViewOn Bool := ⟨"Both",r.hole.place.reading.contentHash,LifecycleClick.samples [LifecycleClick.key other]⟩
def cat : Catalogue Bool := [(other,.fits)]
def startSave : SavedOn Bool :=
  ⟨{ LifecycleSplit.Example.initial.saved.mission with rows := [r] },[.fitted (LifecycleClick.note other "Both") .fits (some ∅)],[],none⟩
def afterRefusal : SavedOn Bool :=
  { startSave with trail := [.typing (LifecycleFirstFit.breadcrumb r narrow (fun _ => "One")
    "review" .inadequate),.fitted (LifecycleClick.note other "Both") .fits (some ∅)] }

theorem typing : typingChance startSave "initial" = 1/4 ∧ typingChance afterRefusal "initial" = 9/100 := by
  unfold typingChance SituatedFitRow.requestChance SituatedHandOver.requestChance
  rw [show typingBelief startSave "initial" = 1/2 from rfl]
  have low : typingBelief afterRefusal "initial" = 1/10 := by
    norm_num [typingBelief,afterRefusal, LifecycleFirstFit.breadcrumb, LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,r,row,provisional,LifecycleTurn.Examples.instrument,startSave,narrow,pattern]
    decide
  rw [low]
  norm_num [chance,adequateValue,passing,bound]

theorem shares : sharesMatch startSave named ∧ sharesMatch afterRefusal named := by
  norm_num [sharesMatch,LifecycleSplit.sharesMatch,named,LifecycleSplit.before,parent,prior,startSave,afterRefusal,r,row]
  simp

theorem noParent : attempts view startSave = ∅ ∧ attempts view afterRefusal = ∅ := by
  have empty (s : SavedOn Bool) (h : s.mission.rows = [r]) : attempts view s = ∅ := by
    ext i
    rw [SituatedHandOver.offered]
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.canFill,h,r,row,LifecycleClick.offer]
    split_ifs <;> simp_all
  exact ⟨empty _ rfl,empty _ rfl⟩

theorem twoPasses : wins (post (named.parts.get ⟨0,by decide⟩)) ∧ wins (post (named.parts.get ⟨1,by decide⟩)) := by
  have yes : wins (1/2) := LifecycleClick.winsHalf
  exact ⟨monotoneWin (by decide +kernel) yes,monotoneWin (by decide +kernel) yes⟩

theorem refusedIdle (c : ViewOn V) (s : SavedOn V) (p : Proposal V) (h : attempts c s = ∅)
    (z : Finset V) : refused c s p z = if z = ∅ then 1 else 0 := by
  unfold refused
  split <;> simp [fallback,h,mass,massBy,SituatedHandOver.idleResult,weight]

theorem masses (s : SavedOn Bool) (base : (s.current.getD LifecyclePreferenceTable.startReadout).learned = none) (h : attempts view s = ∅) (z : Finset Bool) :
    forecast view s named z = (if z = ∅ then 46943/60000 else 0) +
      (if z = {true} then 549/20000 else 0) + (if z = {false} then 489/20000 else 0) +
      (if z = {true,false} then 9943/60000 else 0) := by
  have eq : (Finset.univ : Finset (Fin named.parts.length)) = {⟨0,by decide⟩,⟨1,by decide⟩} := by decide +kernel
  unfold forecast approval accepted
  rw [if_pos (by simp [flatPart,named,r,row,a,b]),eq,Finset.prod_pair (by decide +kernel),
    SituatedHandOver.pairMass _ _ _ _ _ _ (by decide +kernel)]
  have yes (i : Fin named.parts.length) : LifecycleClick.liveWins s.current (post (named.parts.get i)) := by
    apply LifecycleClick.liveMonotone _ base _ (LifecycleClick.liveHalf _ base)
    fin_cases i <;> decide +kernel
  simp only [refusedIdle _ _ _ h,fillChance,if_pos (yes _)]
  norm_num [prob,passing,LifecycleFirstStep.Defaults.proposalAdequacy,provisional,bound,post,update,LifecycleTurn.Examples.instrument,named,a,b]
  split_ifs <;> ring

theorem hand (s : SavedOn Bool) (hs : s = startSave ∨ s = afterRefusal) :
    SituatedFitRow.InHand view cat s := by
  have rows : s.mission.rows = [r] := by rcases hs with rfl|rfl <;> rfl
  have eligibleRow : LifecycleFirstFit.EligibleIndex view.text s.mission (LifecycleClick.judgments s.trail)
      cat ⟨0,by decide⟩ r := by
    refine ⟨by simp [rows],by simp [rows],rfl,⟨rfl,?_,⟨rfl,rfl,?_,?_,?_,?_⟩,rfl,?_,?_⟩,
      fun _ => ⟨⟨by simp [rows],rfl⟩,by simp [r,row],rfl,rfl⟩,?_,?_,by simp [rows]⟩
    · simp [LifecycleHoleContext.Filled,r,row]
    · intro _ _; change 0 < 4 ∧ 4 ≤ 4; decide
    · decide
    · decide
    · decide
    · rcases hs with rfl|rfl <;> simp [startSave,afterRefusal,LifecycleSplit.Example.initial,LifecycleSplit.Example.base,LifecycleClick.fresh,r,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · exact ⟨⟨true,by simp [cat,other,pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    · rcases hs with rfl|rfl <;> simp [startSave,afterRefusal,LifecycleSplit.Example.initial,LifecycleSplit.Example.base,LifecycleClick.fresh,r,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,cat,other,pattern]
    · rcases hs with rfl|rfl <;> simp [LifecycleFirstFit.openQuestion,LifecycleFirstFit.asked,
        LifecycleFirstFit.question,LifecycleClick.judgments,startSave,afterRefusal,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        cat,other,narrow,pattern]
  have namedFit : LifecycleClick.fitsInHand view s r = [LifecycleClick.key other] := by
    unfold LifecycleClick.fitsInHand
    have e : LifecycleFirstFit.EligibleIndex view.text s.mission (LifecycleClick.judgments s.trail)
        (LifecycleClick.single other) (LifecycleClick.only other) r := eligibleRow
    have ok : other.patternHash ∉ LifecycleClick.refused r.hole.id view.textHash s := by
      rcases hs with rfl|rfl <;> simp [LifecycleClick.refused,startSave,afterRefusal,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,other,narrow]
    rcases hs with h|h <;> rw [h] at e ok ⊢
    · simp only [startSave,List.filterMap_cons,List.filterMap_nil]
      rw [if_pos]
      · rfl
      exact ⟨other,rfl,⟨rfl,rfl,by simp [view,LifecycleClick.key]⟩,ok,e⟩
    · simp only [afterRefusal,List.filterMap_cons,List.filterMap_nil]
      rw [if_pos]
      · rfl
      exact ⟨other,rfl,⟨rfl,rfl,by simp [view,LifecycleClick.key]⟩,ok,e⟩
  have fresh : LifecycleClick.missing s other.rowId other = ∅ := by
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    exact Finset.subset_univ _
  have menu := LifecycleClick.offers view s r (eligibleRow.work "")
    (by rintro (done|held); exact eligibleRow.fit.2.1 (LifecyclePlanBoundary.creditFilled _ _ done); exact eligibleRow.fit.2.2.2.2.1 held.2)
    (by simp [rows])
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    have held : LifecycleClick.heldFit view s r.hole.id other "Both" := by
      rcases hs with rfl|rfl <;> simp [LifecycleClick.heldFit,LifecycleClick.listedPattern,startSave,afterRefusal,LifecycleClick.note,
        other,pattern,view,LifecycleClick.samples,LifecycleClick.key,LifecycleClick.refused,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,narrow]
    exact ⟨r,eligibleRow,(menu.1 _).mpr ((LifecycleClick.offersTyping _ _ _ _ _).mp
      (LifecycleClick.restoredTyping _ held (LifecycleFirstFit.transfer eligibleRow rfl) fresh)).2⟩
  · intro id key h
    simp [LifecycleClick.actions,LifecycleClick.menu,rows] at h
    obtain ⟨eq,mem⟩ := h.2.2
    have keyEq := (List.mem_singleton.mp (namedFit ▸ (List.mem_filter.mp mem).1))
    exact ⟨⟨0,by decide⟩,eq.symm,keyEq.symm⟩
  · intro i
    fin_cases i
    refine ⟨"Both",⟨⟨rfl,rfl,by simp [view,LifecycleClick.key,cat]⟩,?_,?_⟩,fresh⟩
    · rcases hs with rfl|rfl <;> simp [cat,startSave,afterRefusal,LifecycleClick.note,other,pattern,view,LifecycleClick.samples]
    · rcases hs with rfl|rfl <;> simp [LifecycleClick.refused,cat,startSave,afterRefusal,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,other,narrow]
  · intro i j _
    fin_cases i; fin_cases j; rfl

theorem options (s : SavedOn Bool) (hs : s = startSave ∨ s = afterRefusal) :
    let rs := requests view s
    let ps : Finset (Candidate Bool) := {.inr named}
    let ok := allowed view s cat rs ps
    let type : Entry cat rs ps := .inl (.inl ⟨0,by decide⟩)
    let split : Entry cat rs ps := .inr ⟨.inr named,Finset.mem_singleton_self _⟩
    ok ∅ ∅ ∧ ok {type} ∅ ∧ ok {split} ∅ ∧ ¬ ok {type,split} ∅ := by
  intro rs ps ok type split
  have fit := (hand s hs).1
  have valid : sharesMatch s named := by rcases hs with rfl|rfl; exact shares.1; exact shares.2
  have one (j : Entry cat rs ps) (a : ∀ i, Sum.inl (Sum.inl i) = j → ∃ t, eligible view cat s i t)
      (b : ∀ i : ↥ps, Sum.inr i = j → readyEntry s i.val) : ok {j} ∅ := by
    refine ⟨fun i hi => a i (Finset.mem_singleton.mp hi),fun i hi => b i (Finset.mem_singleton.mp hi),?_⟩
    exact fun i hi k hk _ => (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hk).symm
  refine ⟨by simp [ok,allowed],one type ?_ ?_,one split ?_ ?_,?_⟩
  · intro i _
    exact ⟨_,(fit i).choose_spec.1⟩
  · intro i e; dsimp only [type] at e; cases e
  · intro i e; dsimp only [split] at e; cases e
  · intro i e
    have same := Sum.inr.inj e
    rw [same]
    exact valid
  · intro both
    have e := onePerRow view s cat rs ps both (Finset.mem_insert_self type {split})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self split)) rfl
    dsimp only [type,split] at e
    cases e

/-- The actual omission answer leaves the same prior for the row's next
request and its next typing. The split question uses the separate starting chance. -/
theorem nextRequest (x : LifecycleStart.StartInput) (text receipt : String) :
    let c := LifecycleClick.oneView x true
    let p := LifecycleClick.patternOn x true
    let s := LifecycleClick.click c (LifecycleClick.OmissionExample.startTwo x) (.fit [(p,text,.fits)])
    let t := LifecycleClick.apply c s (.typeHole "initial" (LifecycleClick.key p)) (.typing p text receipt .inadequate {false})
    LifecycleClick.maySplit c t (row x) ∧
      SituatedFitRow.requestChance t "initial" = 9/100 ∧ typingChance t "initial" = 9/100 := by
  dsimp only
  have h := LifecycleClick.OmissionExample.narrowTyping x text receipt
  refine ⟨h.2.2.1,?_,?_⟩
  all_goals
    simp only [typingChance,SituatedFitRow.requestChance,SituatedHandOver.requestChance,LifecycleClick.typingBelief]
    rw [h.1,h.2.2.2.2.2.2.2.2.2]
    norm_num [LifecycleClick.OmissionExample.startTwo,LifecycleClick.fresh,LifecycleStart.start,show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide,row,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,provisional,LifecycleClick.patternOn,
      LifecycleTurn.Examples.instrument,chance,adequateValue,passing,bound]

/-- Comparison of the two finish contributions to the length-four score.
The shared first verdict and normalizer cancel. The binary request has
mass 9/100 on both facts. The separate split masses are those in masses. -/
theorem finishOrder :
    let a : ℝ := 9/100
    let b : ℝ := 46943/60000
    let c : ℝ := 549/20000
    let d : ℝ := 489/20000
    let e : ℝ := 9943/60000
    a * Real.log a + (1-a) * Real.log (1-a) - 2*a*Real.log 3 >
      b * Real.log b + c * Real.log c + d * Real.log d + e * Real.log e -
      (c+d+2*e)*Real.log 3 := by
  intro a b c d e
  have boundLog (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x * Real.log x - x * Real.log y ≤ x - y + (x-y) * (x-y) / y := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left h hx.le).trans
    apply le_of_eq
    field_simp
    ring
  have h := boundLog b (1-a) (by norm_num [b]) (by norm_num [a])
  have k := boundLog (c+d+e) a (by norm_num [c,d,e]) (by norm_num [a])
  have small (x : ℝ) (hx : 0 < x) (hi : x ≤ c+d+e) :
      x * Real.log x ≤ x * Real.log (c+d+e) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hx hi) hx.le
  have c1 := small c (by norm_num [c]) (by norm_num [c,d,e])
  have d1 := small d (by norm_num [d]) (by norm_num [c,d,e])
  have e1 := small e (by norm_num [e]) (by norm_num [c,d,e])
  have lo : Real.log 3 ≥ 2/3 := by
    have v := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/3)
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at v
    linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < a/(1-a) by norm_num [a])
  rw [Real.log_div (by norm_num [a]) (by norm_num [a])] at hl
  norm_num [a,b,c,d,e] at h k c1 d1 e1 hl ⊢
  linarith

end Example
end
end DarkTower.WarMachine.SituatedSplitRow
