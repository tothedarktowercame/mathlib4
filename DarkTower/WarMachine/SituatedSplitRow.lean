import DarkTower.WarMachine.SituatedFitRow
import DarkTower.WarMachine.LifecycleSplit

/-! # Named split forecasts (provisional on V-LEAN-78 and V-LEAN-80)

A proposal stands for one entry, with one adequacy reading. The parts are
independent and still to be worked. Feasibility passes come before fills.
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

def wins (b : ℚ) :=
  (direct b).expectedFreeEnergy obs attemptPolicy 0 <
    (direct provisional.adequacy).expectedFreeEnergy obs returnPolicy 0

theorem sameTest (i : String) : wins (prior s (.attemptFill i)) ↔ SituatedHandOver.beats s i := Iff.rfl

def prob (b : ℚ) := pass (bound b)
theorem bounds (b : ℚ) : 0 ≤ prob b ∧ prob b ≤ 1 := by
  have lo : (0:ℝ) ≤ bound b := by exact_mod_cast le_max_left (0:ℚ) (min 1 b)
  have hi : (bound b : ℝ) ≤ 1 := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 b)
  rw [prob, passing]
  constructor <;> linarith

def post (a : LifecycleSplit.Part V) := update a.share .passingWitness
def fillChance (a : LifecycleSplit.Part V) := if wins (post a) then prob (post a) else 0
def approval := (provisional.adequacy : ℝ) * ∏ i : Fin p.parts.length, prob (p.parts.get i).share
theorem approvalBounds : 0 ≤ approval p ∧ approval p ≤ 1 := by
  have lo : (0:ℝ) ≤ provisional.adequacy := by exact_mod_cast provisional.lo
  have hi : (provisional.adequacy : ℝ) ≤ 1 := by exact_mod_cast provisional.hi
  exact ⟨mul_nonneg lo (Finset.prod_nonneg fun i _ => (bounds _).1),
    mul_le_one₀ hi (Finset.prod_nonneg fun i _ => (bounds _).1)
      (Finset.prod_le_one (fun i _ => (bounds _).1) (fun i _ => (bounds _).2))⟩

def parent := p.parent.hole.id
def fallback := if parent p ∈ attempts c s then {parent p} else (∅ : Finset String)
def refused := mass s.mission.wantOf (rate s) (fallback c s p) ∅
def accepted := mass (fun i => (p.parts.get i).goal) (fun i => fillChance (p.parts.get i)) Finset.univ ∅
def forecast (z : Finset V) :=
  approval p * accepted p z + (1 - approval p) * refused c s p z

theorem nonneg (z : Finset V) : 0 ≤ forecast c s p z := by
  have pos {K : Type} [DecidableEq K] (y : K → Finset V) (q : K → ℝ) (d : Finset K)
      (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : 0 ≤ mass y q d ∅ z := by
    apply Finset.sum_nonneg
    intro u _
    split
    · exact SituatedHandOver.nonnegative q d h u
    · exact le_rfl
  refine add_nonneg (mul_nonneg (approvalBounds p).1 (pos _ _ _ ?_))
    (mul_nonneg (sub_nonneg.mpr (approvalBounds p).2) (pos _ _ _ (SituatedHandOver.rateBounds s)))
  intro i
  unfold fillChance
  split
  · exact bounds _
  · simp

theorem total : ∑ z, forecast c s p z = 1 := by
  have sum {K : Type} [DecidableEq K] (y : K → Finset V) (q : K → ℝ) (d : Finset K) :
      ∑ z, mass y q d ∅ z = 1 := by
    unfold mass
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact SituatedHandOver.total q d
  simp only [forecast,Finset.sum_add_distrib,← Finset.mul_sum,accepted,refused,sum]
  ring

open LifecycleTurn LifecycleTurnModel LifecycleTurnEFE PolicyHorizon PolicyRollout

theorem score (b : ℚ) :
    (direct b).expectedFreeEnergy obs attemptPolicy 0 =
      ↑(let q := prob b
        q * Real.log (q * (33/8)) + (1-q) * Real.log ((1-q) * 33) -
          (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10)) : ℝ) := by
  unfold direct LifecycleFirstStep.base obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])]
  simp only [attempt_stepAmbiguity_closed, stepRisk, attempt_predictedOutcome]
  rw [if_neg (by rintro ⟨o, _, h⟩; exact (LifecycleHoleChoice.prefPos o).ne' h)]
  simp (disch := decide) [prob, passing, bound, attemptPrediction, M, forwardModel, rowEntropy,
    LifecycleTurnModel.likelihood, adapterLikelihood, instrumentLikelihood, provisional,
    LifecycleHoleAttemptCost.lowPoint, LifecycleTurn.Examples.instrument, LifecycleHoleChoice.pref_eq,
    LifecycleHoleAttemptModel.provisionalPreference, LifecycleHoleAttemptModel.passWeight,
    LifecycleHoleAttemptModel.failedWeight, LifecycleHoleAttemptModel.expensiveFactor, Fintype.sum_prod_type, Finset.sum_insert,
    show (Finset.univ : Finset SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
    show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
  norm_num
  have lo : (0:ℝ) ≤ ((max 0 (min 1 b) : ℚ) : ℝ) := by exact_mod_cast le_max_left (0:ℚ) (min 1 b)
  have hi : ((max 0 (min 1 b) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 b)
  norm_cast
  push_cast at lo hi ⊢
  rw [if_pos (by linarith), if_pos (by linarith),Real.log_div one_ne_zero (by norm_num),Real.log_one]
  ring

theorem monotoneWin {x y : ℚ} (le : x ≤ y) (ok : wins x) : wins y := by
  let a := prob x
  let b := prob y
  have limits (z : ℚ) : 1/10 ≤ prob z ∧ prob z ≤ 9/10 := by
    have lo : (0:ℝ) ≤ bound z := by exact_mod_cast le_max_left (0:ℚ) (min 1 z)
    have hi : (bound z : ℝ) ≤ 1 := by exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 z)
    rw [prob, passing]
    constructor <;> linarith
  obtain ⟨al,ah⟩ : 1/10 ≤ a ∧ a ≤ 9/10 := limits _
  obtain ⟨bl,bh⟩ : 1/10 ≤ b ∧ b ≤ 9/10 := limits _
  have ab : a ≤ b := by
    have ordered : (bound x : ℝ) ≤ bound y := by exact_mod_cast max_le_max le_rfl (min_le_min le_rfl le)
    dsimp [a,b,prob]
    rw [passing,passing]
    linarith
  have tangent (u v k : ℝ) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) :
      u * (Real.log (v*k) - Real.log (u*k)) ≤ v - u := by
    have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    rw [Real.log_mul hv.ne' hk.ne', Real.log_mul hu.ne' hk.ne',
      add_sub_add_right_eq_sub]
    simpa [mul_sub, mul_div_cancel₀ _ hu.ne'] using mul_le_mul_of_nonneg_left h hu.le
  have m := tangent a b (33/8) (by linarith) (by linarith) (by norm_num)
  have n := tangent (1-a) (1-b) 33 (by linarith) (by linarith) (by norm_num)
  unfold wins at *
  by_cases low : b ≤ 1/2
  · have r := Real.log_le_log (show 0 < b*(33/8) by linarith) (show b*(33/8) ≤ (1-b)*33 by linarith)
    apply lt_of_le_of_lt _ ok
    rw [score,score,EReal.coe_le_coe_iff]
    dsimp only
    change b * _ + (1-b) * _ - _ ≤ a * _ + (1-a) * _ - _
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ab) (sub_nonpos.mpr r)]
  rw [score,show direct provisional.adequacy = direct (1/2) from rfl, LifecycleClick.half]
  have idle := (LifecycleFirstStep.scores LifecycleStart.Example.single).2
  rw [LifecycleFirstStep.projection] at idle
  change (LifecycleFirstStep.base provisional).expectedFreeEnergy obs returnPolicy 0 = _ at idle
  rw [idle,EReal.coe_lt_coe_iff]
  dsimp only
  change b * _ + (1-b) * _ - _ < Real.log (33/2)
  rw [show b*(33/8) = (33/2)*(b/4) by ring, show (1-b)*33 = (33/2)*(2*(1-b)) by ring,
    Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10/9)
  rw [show (10:ℝ)/9 = (9/10)⁻¹ by norm_num,Real.log_inv] at h
  have k := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10/16)
  rw [Real.log_div (by norm_num) (by norm_num),show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at k
  norm_num at k
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one]
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < b/4 by linarith)) (show 0 ≤ b by linarith)
  have v := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < 2*(1-b) by linarith)) (show 0 ≤ 1-b by linarith)
  nlinarith [Real.log_two_lt_d9, mul_nonneg (sub_nonneg.mpr bh) (sub_nonneg.mpr (le_of_not_ge low))]

/-- The shares come from this row, regardless of its typing. -/
def sharesMatch :=
  p.parts ≠ [] ∧ LifecycleSplit.before p = prior s (.attemptFill (parent p)) ∧
  ∀ a ∈ p.parts, 0 ≤ a.share ∧ a.share ≤ 1

theorem below (ok : sharesMatch s p) (h : ∀ a ∈ p.parts, ¬ wins (post a)) :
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
    rw [← ok.2.1] at win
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
    apply monotoneWin _ win
    rw [LifecycleSplit.before,eq,List.map_cons,List.prod_cons]
    apply le_trans (mul_le_of_le_one_right ah.1 restBound)
    simp [post,update,provisional,LifecycleTurn.Examples.instrument]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg ah.1 (sub_nonneg.mpr ah.2)]
  funext z
  rw [forecast,accepted,refused,zero,zero]
  · ring
  · simp [fallback,decline]
  · intro i _
    exact if_neg (h _ (List.get_mem _ _))

open LifecycleFirstFit (Catalogue)
open SituatedMissionTrial (I eligible)
open SituatedFitRow (requests)
variable (fits : Catalogue V) (rs : Finset String) (ps : Finset (Proposal V))
abbrev Base := SituatedFitRow.Entry fits rs
abbrev Entry := Base fits rs ⊕ ↥ps

def typingChance (i : String) := SituatedFitRow.requestChance s i
theorem fresh (i : String) (h : ∀ b omitted said, LifecycleClick.EntryOn.typing b omitted said ∈ s.trail → b.before.id ≠ i) :
    typingChance s i = added :=
  SituatedFitRow.freshRequestChance s i h

def q : Base fits rs → ℝ :=
  Sum.elim (fun i => typingChance s (fits.get i).1.rowId) (fun i => typingChance s i.val)
theorem qBounds (i : Base fits rs) : 0 ≤ q s fits rs i ∧ q s fits rs i ≤ 1 := by
  cases i with
  | inr i => exact SituatedFitRow.requestBounds s i.val
  | inl i => exact SituatedFitRow.requestBounds s (fits.get i).1.rowId

def ordinary (rows : Finset String) :=
  SituatedHandOver.predict rows s.mission.wantOf (rate s)
    (SituatedFitRow.yields fits s rs) (q s fits rs) (SituatedHandOver.rateBounds s) (qBounds s fits rs)

def project (d : Partial (Entry fits rs ps) Empty) : Partial (Base fits rs) Empty :=
  ⟨Finset.univ.filter (fun i => .inl i ∈ d.squares),d.joinings,d.phase,d.last.bind (Sum.elim some (fun _ => none))⟩
def active (d : Partial (Entry fits rs ps) Empty) := Finset.univ.filter (fun i : ↥ps => .inr i ∈ d.squares)
def remaining (d : Partial (Entry fits rs ps) Empty) :=
  attempts c s \ (active fits rs ps d).image (fun i => parent i.val)

theorem replaces (d : Partial (Entry fits rs ps) Empty) (i : ↥ps) (h : Sum.inr i ∈ d.squares) :
    parent i.val ∉ remaining c s fits rs ps d :=
  fun m => (Finset.mem_sdiff.mp m).2 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

/-- Use one draw per active proposal. An ordinary hand-over starts from the
union of their gains, and acts only on the remaining rows and ordinary entries. -/
def prediction : EndPrediction V (Entry fits rs ps) Empty where
  mass d x z :=
    let a := active fits rs ps d
    let m := ordinary s fits rs (remaining c s fits rs ps d)
    let b := project fits rs ps d
    if a = ∅ ∨ d.phase ≠ .justHanded then m.mass b x z else
      ∑ y : ↥a → Finset V, (∏ i, forecast c s i.val.val (y i)) *
        m.mass b (x ∪ Finset.univ.biUnion y) z
  nonneg d x z := by
    dsimp only
    split
    · exact EndPrediction.nonneg _ _ _ _
    · exact Finset.sum_nonneg fun y _ =>
        mul_nonneg (Finset.prod_nonneg fun i _ => nonneg c s _ _) (EndPrediction.nonneg _ _ _ _)
  rowsum d x := by
    dsimp only
    split
    · exact EndPrediction.rowsum _ _ _
    · rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,EndPrediction.rowsum,mul_one]
      rw [← Fintype.prod_sum (fun (i : ↥(active fits rs ps d)) z => forecast c s i.val.val z)]
      simp [total]

theorem noProposals (d : Partial (Entry fits rs ∅) Empty) (x z : Finset V) :
    (prediction c s fits rs ∅).mass d x z =
      (ordinary s fits rs (attempts c s)).mass (project fits rs ∅ d) x z := by
  have empty : active fits rs ∅ d = ∅ := by ext i; exact (Finset.notMem_empty _ i.property).elim
  simp [prediction,remaining,empty]

theorem unchanged (h : ∀ i : I fits, typingBelief s (fits.get i).1.rowId = provisional.adequacy) :
    ordinary s fits rs (attempts c s) = SituatedFitRow.prediction c fits s rs := by
  have eq : q s fits rs = SituatedFitRow.chanceOf fits s rs := by
    funext i
    cases i with
    | inr i => rfl
    | inl i => rw [q,Sum.elim_inl,typingChance,SituatedFitRow.requestChance,h,SituatedFitRow.chanceOf,Sum.elim_inl]; norm_num [added,bound,provisional]
  have changeQ (f g : Base fits rs → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
      (e : f = g) : SituatedHandOver.predict (attempts c s) s.mission.wantOf (rate s)
        (SituatedFitRow.yields fits s rs) f (SituatedHandOver.rateBounds s) hf =
        SituatedHandOver.predict (attempts c s) s.mission.wantOf (rate s)
        (SituatedFitRow.yields fits s rs) g (SituatedHandOver.rateBounds s) hg := by subst g; rfl
  exact changeQ _ _ _ _ eq

def owner : Entry fits rs ps → String :=
  Sum.elim (SituatedFitRow.owner fits rs) (fun i => parent i.val)
def yields : Entry fits rs ps → Finset V :=
  Sum.elim (SituatedFitRow.yields fits s rs) (fun i => s.mission.wantOf (parent i.val))
def allowed (sq : Finset (Entry fits rs ps)) (_ : Finset Empty) :=
  (∀ i, Sum.inl (Sum.inl i) ∈ sq → ∃ r, eligible c fits s i r) ∧
  (∀ i : ↥ps, Sum.inr i ∈ sq → sharesMatch s i.val) ∧
  ∀ i ∈ sq, ∀ j ∈ sq, owner fits rs ps i = owner fits rs ps j ∨
    yields s fits rs ps i = yields s fits rs ps j → i = j

theorem supported {T : ℕ} (ht : 2 ≤ T) (π : Policy (Move (Entry fits rs ps) Empty) T) :
    0 < SituatedFitRow.weights
      (SituatedFitRow.buildTrial s (prediction c s fits rs ps) (allowed c s fits rs ps) ht) π ↔
      Allowable (allowed c s fits rs ps) π := by
  change 0 < (buildHabit (allowed c s fits rs ps) (Habit.uniform _) |>.weight π) ↔ _
  by_cases ok : Allowable (allowed c s fits rs ps) π <;> simp [buildHabit,Habit.uniform,ok]

theorem onePerRow {sq : Finset (Entry fits rs ps)} (ok : allowed c s fits rs ps sq ∅)
    {i j} (hi : i ∈ sq) (hj : j ∈ sq) (eq : owner fits rs ps i = owner fits rs ps j) : i = j :=
  ok.2.2 i hi j hj (.inl eq)

variable {T : ℕ} (ht : 2 ≤ T)
def trial (_hand : SituatedFitRow.InHand c fits s) (proposals : List (Proposal V)) :=
  SituatedFitRow.buildTrial s (prediction c s fits (requests c s) proposals.toFinset)
    (allowed c s fits (requests c s) proposals.toFinset) ht

theorem proposalOrder (hand : SituatedFitRow.InHand c fits s) (l k : List (Proposal V)) (h : l.Perm k) :
    trial c s fits ht hand l ≍ trial c s fits ht hand k := by
  unfold trial
  have eq : l.toFinset = k.toFinset := by ext i; simp [h.mem_iff]
  rw [eq]

theorem order (t : SavedOn V) (perm : s.mission.rows.Perm t.mission.rows)
    (same : s.mission.wantOf = t.mission.wantOf) (held : LifecycleClick.finish s = LifecycleClick.finish t)
    (trail : s.trail = t.trail)
    (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r)
    (credit : ∀ r ∈ s.mission.rows, LifecyclePlanBoundary.credited s.mission r ↔ LifecyclePlanBoundary.credited t.mission r)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup)
    (first : SituatedFitRow.InHand c fits s) (second : SituatedFitRow.InHand c fits t)
    (l : List (Proposal V)) : trial c s fits ht first l ≍ trial c t fits ht second l := by
  have menu := SituatedFitRow.sameMenu c s t perm same held trail waiting credit
  have ids : requests c s = requests c t := by simp [requests,menu]
  have wants : SituatedMissionTrial.wanted s = SituatedMissionTrial.wanted t := by
    ext x; simp [SituatedMissionTrial.wants,perm.mem_iff,same]
  have elig : eligible c fits s = eligible c fits t :=
    funext fun i => funext fun r => propext (SituatedFitRow.eligibility c s t perm same held trail fits i r)
  have beliefs := SituatedHandOver.permPrior s t perm unique
  have rates : rate s = rate t := by funext i; simp only [rate, beliefs]
  have chanceEq : typingChance s = typingChance t := by funext i; simp only [typingChance, SituatedFitRow.requestChance,typingBelief,trail]
  have both (r : Finset String) :
      SituatedFitRow.buildTrial s (prediction c s fits r l.toFinset) (allowed c s fits r l.toFinset) ht =
      SituatedFitRow.buildTrial t (prediction c t fits r l.toFinset) (allowed c t fits r l.toFinset) ht := by
    have good : allowed c s fits r l.toFinset = allowed c t fits r l.toFinset := by
      funext a b
      apply propext
      simp only [allowed,elig,sharesMatch,beliefs,yields,SituatedFitRow.yields,same]
    simp only [SituatedFitRow.buildTrial,held,wants,good,prediction,ordinary,remaining,forecast,
      refused,fallback,attempts,SituatedHandOver.beats,menu,beliefs,rates,same,q,chanceEq,SituatedFitRow.yields]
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
def view : ViewOn Bool := ⟨"Both",r.hole.place.reading.contentHash,[LifecycleClick.key other]⟩
def cat : Catalogue Bool := [(other,.fits)]
def startSave : SavedOn Bool :=
  ⟨{ LifecycleSplit.Example.initial.saved.mission with rows := [r] },[.fitted (LifecycleClick.note other "Both") .fits]⟩
def afterRefusal : SavedOn Bool :=
  { startSave with trail := [.typing (LifecycleFirstFit.breadcrumb r narrow (fun _ => "One")
    "review" .inadequate),.fitted (LifecycleClick.note other "Both") .fits] }

theorem typing : typingChance startSave "initial" = 1/4 ∧ typingChance afterRefusal "initial" = 9/100 := by
  unfold typingChance SituatedFitRow.requestChance
  rw [show typingBelief startSave "initial" = 1/2 from rfl]
  have low : typingBelief afterRefusal "initial" = 1/10 := by
    norm_num [typingBelief,afterRefusal, LifecycleFirstFit.breadcrumb, LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,r,row,provisional,LifecycleTurn.Examples.instrument]
    decide
  rw [low]
  norm_num [chance,adequateValue,passing,bound]

theorem shares : sharesMatch startSave named ∧ sharesMatch afterRefusal named := by
  norm_num [sharesMatch,named,LifecycleSplit.before,parent,prior,startSave,afterRefusal,r,row]
  simp

theorem noParent : attempts view startSave = ∅ ∧ attempts view afterRefusal = ∅ := by
  have empty (s : SavedOn Bool) (h : s.mission.rows = [r]) : attempts view s = ∅ := by
    ext i
    rw [SituatedHandOver.offered]
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.canFill,h,r,row,LifecycleClick.offer]
    split_ifs <;> simp_all
  exact ⟨empty _ rfl,empty _ rfl⟩

theorem twoPasses : wins (post (named.parts.get ⟨0,by decide⟩)) ∧ wins (post (named.parts.get ⟨1,by decide⟩)) := by
  have yes : wins (1/2) := by
    have h := LifecycleFirstStep.scores LifecycleStart.Example.single
    rw [LifecycleFirstStep.projection] at h
    change (LifecycleFirstStep.base provisional).expectedFreeEnergy obs attemptPolicy 0 = _ ∧
      (LifecycleFirstStep.base provisional).expectedFreeEnergy obs returnPolicy 0 = _ at h
    rw [wins, LifecycleClick.half,show direct provisional.adequacy = LifecycleFirstStep.base provisional from LifecycleClick.half,
      h.1,h.2,EReal.coe_lt_coe_iff]
    exact LifecycleFirstStep.order
  exact ⟨monotoneWin (by decide +kernel) yes,monotoneWin (by decide +kernel) yes⟩

theorem masses (s : SavedOn Bool) (h : attempts view s = ∅) (z : Finset Bool) :
    forecast view s named z = (if z = ∅ then 46943/60000 else 0) +
      (if z = {true} then 549/20000 else 0) + (if z = {false} then 489/20000 else 0) +
      (if z = {true,false} then 9943/60000 else 0) := by
  have eq : (Finset.univ : Finset (Fin named.parts.length)) = {⟨0,by decide⟩,⟨1,by decide⟩} := by decide +kernel
  unfold forecast approval accepted
  rw [eq,Finset.prod_pair (by decide +kernel),
    SituatedHandOver.pairMass _ _ _ _ _ _ (by decide +kernel)]
  simp only [refused,fallback,h,Finset.notMem_empty,if_false,mass,Finset.powerset_empty,
    Finset.sum_singleton,weight,Finset.prod_empty,Finset.biUnion_empty,Finset.empty_union,
    fillChance,if_pos twoPasses.1,if_pos twoPasses.2]
  norm_num [prob,passing,provisional,bound,post,update,LifecycleTurn.Examples.instrument,named,a,b]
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
  have menu := LifecycleClick.offers view s r (eligibleRow.work "")
    (by rintro (done|held); exact eligibleRow.fit.2.1 (LifecyclePlanBoundary.creditFilled _ _ done); exact eligibleRow.fit.2.2.2.2.1 held.2)
    (by simp [rows])
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    exact ⟨r,eligibleRow,(menu.1 _).mpr (by rw [namedFit]; exact List.mem_singleton.mpr rfl)⟩
  · intro id key h
    simp [LifecycleClick.actions,LifecycleClick.menu,rows,LifecycleClick.offer,namedFit] at h
    exact ⟨⟨0,by decide⟩,h.2.2.1.symm,h.2.2.2.symm⟩
  · intro i
    fin_cases i
    refine ⟨"Both",⟨rfl,rfl,by simp [view,LifecycleClick.key,cat]⟩,?_,?_⟩
    · rcases hs with rfl|rfl <;> simp [cat,startSave,afterRefusal,LifecycleClick.note,other,pattern]
    · rcases hs with rfl|rfl <;> simp [LifecycleClick.refused,cat,startSave,afterRefusal,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,other,narrow]
  · intro i j _
    fin_cases i; fin_cases j; rfl

theorem options (s : SavedOn Bool) (hs : s = startSave ∨ s = afterRefusal) :
    let rs := requests view s
    let ps : Finset (Proposal Bool) := {named}
    let ok := allowed view s cat rs ps
    let type : Entry cat rs ps := .inl (.inl ⟨0,by decide⟩)
    let split : Entry cat rs ps := .inr ⟨named,Finset.mem_singleton_self _⟩
    ok ∅ ∅ ∧ ok {type} ∅ ∧ ok {split} ∅ ∧ ¬ ok {type,split} ∅ := by
  intro rs ps ok type split
  have fit := (hand s hs).1
  have valid : sharesMatch s named := by rcases hs with rfl|rfl; exact shares.1; exact shares.2
  have one (j : Entry cat rs ps) (a : ∀ i, Sum.inl (Sum.inl i) = j → ∃ t, eligible view cat s i t)
      (b : ∀ i : ↥ps, Sum.inr i = j → sharesMatch s i.val) : ok {j} ∅ := by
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
request and its next typing. A request to split is still external to this trial. -/
theorem nextRequest (x : LifecycleStart.StartInput) (text receipt : String) :
    let c := LifecycleClick.oneView x true
    let p := LifecycleClick.patternOn x true
    let s := LifecycleClick.click c (LifecycleClick.OmissionExample.startTwo x) (.fit [(p,text,.fits)])
    let t := LifecycleClick.click c s (.typing p text receipt .inadequate {false})
    LifecycleClick.maySplit c t (row x) ∧
      SituatedFitRow.requestChance t "initial" = 9/100 ∧ typingChance t "initial" = 9/100 := by
  dsimp only
  have h := LifecycleClick.OmissionExample.narrowTyping x text receipt
  refine ⟨h.2.2.1,?_,?_⟩
  all_goals
    simp only [typingChance,SituatedFitRow.requestChance,LifecycleClick.typingBelief]
    rw [h.1]
    norm_num [show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide,row,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,provisional,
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
