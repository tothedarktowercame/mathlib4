import DarkTower.WarMachine.LifecycleRequestTable
import DarkTower.WarMachine.SituatedPlanFuel
import DarkTower.AIF.SupportLearning
import DarkTower.WarMachine.SituatedChancesChoice

/-!
A request forecasts a full reply before typing and filling. All three
replies remain available even when a reply has no counts yet.
-/

namespace DarkTower.WarMachine.LifecycleRequestChoice
open LifecycleRequestTable (Outcome Rates Receipt)
open scoped Classical ENNReal
noncomputable section

structure Counts where
  conc : Outcome → ℚ
  nonneg : ∀ i, 0 ≤ conc i
  positiveTotal : 0 < ∑ i, conc i

def total (c : Counts) : ℚ := ∑ i, c.conc i

def law (c : Counts) (i : Outcome) : ℚ := c.conc i / total c

def ofPositive (c : LifecycleRequestTable.Counts) : Counts :=
  ⟨c.conc, fun i => (c.pos i).le, LifecycleRequestTable.totalPos c⟩

/-- Provisional start, ruled by claude-67 on 2027-01-02. Use the existing
strength and put all its weight on full. -/
def startCounts : Counts where
  conc i := if i = .full then LifecycleRequestTable.settings.2.1 else 0
  nonneg i := by split <;> norm_num [LifecycleRequestTable.settings]
  positiveTotal := by
    rw [LifecycleRequestTable.sumThree]
    norm_num [LifecycleRequestTable.settings]; simp

theorem startCover : law startCounts .full = 1 := by
  unfold law total
  rw [LifecycleRequestTable.sumThree]
  norm_num [startCounts,LifecycleRequestTable.settings]; simp

theorem normalized (c : Counts) : ∑ i, law c i = 1 := by
  simp only [law, ← Finset.sum_div]
  exact div_self c.positiveTotal.ne'

theorem lawBounds (c : Counts) (i : Outcome) : 0 ≤ law c i ∧ law c i ≤ 1 := by
  refine ⟨div_nonneg (c.nonneg i) c.positiveTotal.le, (div_le_one c.positiveTotal).2 ?_⟩
  exact Finset.single_le_sum (fun j _ => c.nonneg j) (Finset.mem_univ i)

/-- The same retention and increment as LifecycleRequestTable.add. -/
def add (r : Rates) (c : Counts) (answer : Outcome) : Counts where
  conc i := r.ω * c.conc i + if i = answer then r.η else 0
  nonneg i := add_nonneg (mul_nonneg r.keep.le (c.nonneg i)) (by
    split
    · exact r.learn
    · rfl)
  positiveTotal := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact add_pos_of_pos_of_nonneg (mul_pos r.keep c.positiveTotal) r.learn

theorem agreesWithAdd (r : Rates) (c : LifecycleRequestTable.Counts) (answer : Outcome) :
    add r (ofPositive c) answer = ofPositive (LifecycleRequestTable.add r c answer) := rfl

theorem totalAfter (r : Rates) (c : Counts) (answer : Outcome) :
    total (add r c answer) = r.ω * total c + r.η := by
  simp [total,add,Finset.sum_add_distrib,← Finset.mul_sum]

theorem fullKeepsCover (r : Rates) (c : Counts) : law c .full ≤ law (add r c .full) .full := by
  have bound : c.conc .full ≤ total c :=
    Finset.single_le_sum (fun j _ => c.nonneg j) (Finset.mem_univ Outcome.full)
  unfold law
  have before : 0 < total c := c.positiveTotal
  have after : 0 < total (add r c .full) := (add r c .full).positiveTotal
  rw [div_le_div_iff₀ before after,totalAfter]
  simp only [add,if_true]
  nlinarith [mul_nonneg r.learn (sub_nonneg.mpr bound)]

structure Table where
  counts : Counts
  seen : Finset (String × ℕ)

def initial : Table := ⟨startCounts,∅⟩

/-- The caller supplies the same fromMove receipt as LifecycleRequestTable.
An unanswered request spends its receipt but does not update the counts. -/
def update (r : Rates) (t : Table) (a : Receipt) : Table :=
  if a.id ∈ t.seen then t else
    ⟨a.answer.elim t.counts (add r t.counts), insert a.id t.seen⟩

theorem silentCounts (r : Rates) (t : Table) (a : Receipt) (h : a.answer = none) :
    (update r t a).counts = t.counts := by
  simp [update,h]; split <;> rfl

theorem once (r : Rates) (t : Table) (a : Receipt) :
    update r (update r t a) a = update r t a := by
  have seen : a.id ∈ (update r t a).seen := by
    unfold update
    split
    · assumption
    · simp
  exact if_pos seen

def carry (r : Rates) (t : Table) (xs : List Receipt) := xs.foldl (update r) t

theorem betweenClicks (r : Rates) (t : Table) (xs ys : List Receipt) :
    carry r t (xs ++ ys) = carry r (carry r t xs) ys := List.foldl_append


section Plan
open DarkTower.AIF.CascadeBuild
open LifecycleClick (ViewOn SavedOn)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry ModelTrial)

variable {V : Type} [Fintype V] [DecidableEq V]
  (v : ViewOn V) (fits : Catalogue V) (s : SavedOn V) (rs : Finset String)

theorem requestFactor (i : String) (cover : ℝ) :
    LifecycleRequestTable.requestChance s i cover =
      cover * SituatedHandOver.requestChance s i := by
  unfold LifecycleRequestTable.requestChance SituatedHandOver.requestChance SituatedTypingChoice.Forecast.chance
  ring

theorem requestBounds (c : Counts) (i : String) :
    0 ≤ LifecycleRequestTable.requestChance s i (law c .full) ∧
    LifecycleRequestTable.requestChance s i (law c .full) ≤ 1 := by
  have old := SituatedHandOver.requestBounds s i
  have lo : (0 : ℝ) ≤ law c .full := by exact_mod_cast (lawBounds c .full).1
  have hi : (law c .full : ℝ) ≤ 1 := by exact_mod_cast (lawBounds c .full).2
  rw [requestFactor]
  exact ⟨mul_nonneg lo old.1,mul_le_one₀ hi old.1 old.2⟩

theorem fullKeepsChance (r : Rates) (c : Counts) (i : String) :
    LifecycleRequestTable.requestChance s i (law c .full) ≤
    LifecycleRequestTable.requestChance s i (law (add r c .full) .full) := by
  rw [requestFactor,requestFactor]
  have h : (law c .full : ℝ) ≤ (law (add r c .full) .full : ℝ) := by
    exact_mod_cast fullKeepsCover r c
  exact mul_le_mul_of_nonneg_right h (SituatedHandOver.requestBounds s i).1

def chanceOf (c : Counts) : Entry fits rs → ℝ :=
  Sum.elim (fun i => SituatedHandOver.requestChance s (fits.get i).1.rowId)
    (fun i => LifecycleRequestTable.requestChance s i.val (law c .full))

theorem chanceBounds (c : Counts) (i : Entry fits rs) :
    0 ≤ chanceOf fits s rs c i ∧ chanceOf fits s rs c i ≤ 1 := by
  cases i with
  | inl i => exact SituatedHandOver.requestBounds s (fits.get i).1.rowId
  | inr i => exact requestBounds s c i.val

def prediction (c : Counts) := SituatedHandOver.predict (SituatedHandOver.attempts v s)
  s.mission.wantOf (SituatedHandOver.rate s) (SituatedFitRow.yields fits s rs) (chanceOf fits s rs c)
  (SituatedHandOver.rateBounds s) (chanceBounds fits s rs c)
  (SituatedHandOver.context s (SituatedFitRow.owner fits rs))

variable {T : ℕ} (ht : 2 ≤ T)

def expanded (c : Counts) : ModelTrial V (Entry fits rs) T :=
  SituatedFitRow.buildTrial s (prediction v fits s rs c) (SituatedFitRow.allowed v fits s rs) ht

theorem startChance :
    chanceOf fits s rs initial.counts = SituatedFitRow.chanceOf fits s rs := by
  funext i
  cases i with
  | inl _ => rfl
  | inr i =>
    change LifecycleRequestTable.requestChance s i.val (law startCounts .full) = _
    rw [startCover]
    simpa [SituatedFitRow.chanceOf] using LifecycleRequestTable.today s i.val

theorem asToday :
    expanded v fits s rs ht initial.counts = SituatedFitRow.expanded v fits s rs ht := by
  unfold expanded prediction SituatedFitRow.expanded SituatedFitRow.prediction
  generalize chanceBounds fits s rs initial.counts = bounded
  revert bounded
  rw [startChance]
  intro
  rfl

def trial (c : Counts) : ModelTrial V (SituatedMissionTrial.I fits) T ⊕ ModelTrial V (Entry fits rs) T :=
  if rs = ∅ then .inl (SituatedMissionTrial.trial v fits s (SituatedHandOver.forecast v fits s) ht)
  else .inr (expanded v fits s rs ht c)

theorem trialAsToday :
    trial v fits s rs ht initial.counts = SituatedFitRow.trialFor v fits s rs ht := by
  unfold trial SituatedFitRow.trialFor
  rw [asToday]

/-- First moves in the ordinary plan comparison, before the hole trial.
A caller with split entries needs the extended comparison separately. -/
def winners (t : Table) :=
  SituatedNextMove.winnersFor fits s ht (SituatedFitRow.requests v s)
    (trial v fits s (SituatedFitRow.requests v s) ht t.counts)

/-- A request is evaluated by the same first-move comparison, with the
table's forecast installed in the expanded trial. -/
theorem reads (t : Table) (present : SituatedFitRow.requests v s ≠ ∅) :
    let rs := SituatedFitRow.requests v s
    winners v fits s ht t = SituatedNextMove.winnersFor fits s ht rs
      (.inr (SituatedFitRow.buildTrial s (prediction v fits s rs t.counts)
        (SituatedFitRow.allowed v fits s rs) ht)) := by
  dsimp only
  unfold winners trial
  rw [if_neg present]
  rfl

theorem winnersAsToday (hand : SituatedFitRow.InHand v fits s)
    (ordinary : SituatedNextMove.extra v s = []) :
    winners v fits s ht initial = SituatedNextMove.winners v fits s ht hand := by
  rw [winners,trialAsToday,SituatedNextMove.ordinaryTrial v fits s ht hand ordinary]; rfl

theorem silent (r : Rates) (t : Table) (a : Receipt) (h : a.answer = none) :
    winners v fits s ht (update r t a) = winners v fits s ht t := by
  unfold winners
  rw [silentCounts r t a h]

/-- Supply only the learned request forecast. The shared choice reads
the other chances from the same save. -/
def learnedChances (c : Counts) : SituatedChancesChoice.Chances fits :=
  {SituatedChancesChoice.today fits s with
    request := fun i => ⟨LifecycleRequestTable.requestChance s i (law c .full),requestBounds s c i⟩}

theorem learnedStart :
    learnedChances fits s initial.counts = SituatedChancesChoice.today fits s := by
  apply SituatedChancesChoice.Chances.ext
  · funext i
    apply Subtype.ext
    change LifecycleRequestTable.requestChance s i (law startCounts .full) =
      SituatedHandOver.requestChance s i
    rw [startCover]
    simpa using LifecycleRequestTable.today s i
  · rfl
  · rfl
  · rfl
  · rfl

def wholeWinners (t : Table) :=
  SituatedChancesChoice.winners v fits s (learnedChances fits s t.counts) ht

def choose (t : Table) :=
  SituatedChancesChoice.choose v fits s (learnedChances fits s t.counts) ht

theorem wholeAsToday (hand : SituatedFitRow.InHand v fits s) :
    wholeWinners v fits s ht initial = SituatedNextMove.winners v fits s ht hand ∧
    SituatedChancesChoice.holeTies v fits s (learnedChances fits s initial.counts) =
      SituatedNextMove.holeTies v s ∧
    SituatedChancesChoice.handOver v fits s (learnedChances fits s initial.counts) =
      SituatedNextMove.handOver v s ∧
    choose v fits s ht initial = SituatedNextMove.choose v fits s ht hand := by
  unfold wholeWinners choose
  rw [learnedStart]
  exact SituatedChancesChoice.asToday v fits s ht hand

theorem silentChoice (r : Rates) (t : Table) (a : Receipt) (h : a.answer = none) :
    choose v fits s ht (update r t a) = choose v fits s ht t := by
  unfold choose
  rw [silentCounts r t a h]

end Plan

/-- Provisional comparison for Joe, using the old positive seed. The
ordinary start and the trial do not select this setting. -/
def alternative : Counts := ofPositive LifecycleRequestTable.seed

open LifecycleRequestTable.Example (risk) in
private theorem riskStrict (x y g : ℝ) (hx : 0 < x) (h : x < y)
    (hy : y ≤ 1/4) (hg : 1 ≤ g) : risk y g < risk x g := by
  have yp : 0 < y := hx.trans h
  have xp : 0 < 1-x := by linarith
  have yp' : 0 < 1-y := by linarith
  have gp : 0 < g := by linarith
  have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos yp hx)) hx.le
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos yp' xp)) xp.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne',Real.log_div yp.ne' hx.ne'] at a
  rw [mul_sub,mul_div_cancel₀ _ xp.ne',Real.log_div yp'.ne' xp.ne'] at b
  have c := Real.log_lt_log (div_pos yp gp)
    (show y/g < 1-y from (div_le_self yp.le hg).trans_lt (by linarith))
  rw [Real.log_div yp.ne' gp.ne'] at c
  have d := mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr c)
  unfold risk
  rw [Real.log_div hx.ne' gp.ne',Real.log_div yp.ne' gp.ne']
  nlinarith

/-- At the same yield the former equal-chance split keeps the lower
one-addition score. See SituatedSplitOrder.SplitExample.sameQuestion. -/
theorem alternativeCase {V : Type} [Fintype V] [DecidableEq V]
    (s : LifecycleClick.SavedOn V) (i : String) (fresh : SituatedHandOver.requestChance s i = 1/4)
    (g : ℝ) (grade : 1 ≤ g) :
    LifecycleRequestTable.requestChance s i (law startCounts .full) = 1/4 ∧
    LifecycleRequestTable.requestChance s i (law alternative .full) = 9/40 ∧
    LifecycleRequestTable.Example.risk (1/4) g < LifecycleRequestTable.Example.risk (9/40) g := by
  refine ⟨?_,?_,riskStrict _ _ _ (by norm_num) (by norm_num) le_rfl grade⟩
  · rw [startCover]
    norm_num only [Rat.cast_one]
    rw [LifecycleRequestTable.today,fresh]
  · have cover : law alternative .full = 9/10 := LifecycleRequestTable.startLaw.2.1
    rw [requestFactor,fresh,cover]
    norm_num

section Support
open DarkTower.AIF.SupportLearning

/-- The extra state is the request's start. The reply law can reach
each reply state and cannot return to that start state. -/
def replyRow (c : LifecycleRequestTable.Counts) : Row (Option Outcome) where
  allowed := Finset.univ.image some
  inhabited := ⟨some .full, Finset.mem_image.mpr ⟨.full,Finset.mem_univ _,rfl⟩⟩
  count z := z.elim 0 (fun i => (c.conc i : ℝ))
  pos z hz := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    change (0 : ℝ) < (c.conc i : ℝ)
    exact_mod_cast c.pos i
  off z hz := by
    cases z with
    | none => rfl
    | some i => exact (hz (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim

def withReplyColumn {O : Type} (t : Tables (Option Outcome) O Unit)
    (c : LifecycleRequestTable.Counts) : Tables (Option Outcome) O Unit :=
  {t with b := fun u s => if s = none then replyRow c else t.b u s}

theorem forbiddenReply {O : Type} (t : Tables (Option Outcome) O Unit)
    (c : LifecycleRequestTable.Counts) : ((withReplyColumn t c).b () none).law none = 0 := by
  change (replyRow c).law none = 0
  exact ((replyRow c).law_zero none).2 (by simp [replyRow])

theorem cannotUseStartAsPositive (r : Row (Option Outcome))
    (allowed : some .part ∈ r.allowed)
    (eq : r.count (some .part) = (startCounts.conc .part : ℝ)) : False := by
  have pos := r.pos _ allowed
  rw [eq] at pos
  norm_num [startCounts,show Outcome.part ≠ Outcome.full by decide] at pos

end Support

namespace Example
open LifecycleRequestTable.Example (partials mission risk)

def after (n : ℕ) := carry LifecycleRequestTable.settings.2.2 initial (partials n)

theorem history (n : ℕ) :
    (after n).counts.conc .full = 10 ∧ total (after n).counts = 10 + n ∧
    ∀ j, ("request",j) ∈ (after n).seen ↔ j < n := by
  induction n with
  | zero =>
    simp [after,partials,carry,initial,total,startCounts,
      LifecycleRequestTable.settings]
  | succ n ih =>
    have fresh := mt (ih.2.2 n).mp (lt_irrefl n)
    have next : after (n+1) = update LifecycleRequestTable.settings.2.2 (after n) ⟨("request",n),some .part⟩ := by
      simp [after,partials,List.range_succ,carry]
    rw [next]
    simp only [update,if_neg fresh,Option.elim_some,totalAfter]
    refine ⟨?_,?_,?_⟩
    · norm_num [add,LifecycleRequestTable.settings,ih.1]; simp
    · norm_num [LifecycleRequestTable.settings,ih.2.1]
      ring
    · intro j
      simp [ih.2.2]
      omega

theorem reading (n : ℕ) : law (after n).counts .full = 10 / (10+n) := by
  rw [law,(history n).1,(history n).2.1]

theorem chances (n : ℕ) :
    LifecycleRequestTable.requestChance mission "other" (law (after n).counts .full) =
      10/(4*(10+n)) ∧ SituatedHandOver.requestChance mission "initial" = 1/4 := by
  have old := LifecycleRequestTable.Example.choices 0
  have fact : SituatedHandOver.requestChance mission "other" = 1/4 := by
    rw [LifecycleRequestTable.Example.readAfter,requestFactor] at old
    norm_num at old
    linarith [old.1]
  rw [requestFactor,fact,reading]
  push_cast
  refine ⟨?_,old.2⟩
  field_simp

private def product (a b : ℕ) (g : ℝ) : ℝ :=
  ((a:ℝ)/(a+b)/g)^a * ((b:ℝ)/(a+b))^b

private theorem productPos (a b : ℕ) (g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    0 < product a b g := by
  unfold product
  positivity

private theorem scaledRisk (a b : ℕ) (g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    ((a:ℝ)+b) * risk ((a:ℝ)/(a+b)) g = Real.log (product a b g) := by
  have den : (a:ℝ)+b ≠ 0 := by positivity
  have rest : 1 - (a:ℝ)/(a+b) = (b:ℝ)/(a+b) := by field_simp [den]; ring
  rw [risk,rest,product,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  field_simp [den]; ring

/-- Four constructed partial replies still favor asking in the
one-addition risk comparison. -/
theorem nearScores : risk (5/28) 9 < risk (1/4) 3 := by
  have left := scaledRisk 5 23 9 (by decide) (by decide) (by norm_num)
  have right := scaledRisk 7 21 3 (by decide) (by decide) (by norm_num)
  norm_num at left right
  have less := Real.log_lt_log (productPos 5 23 9 (by decide) (by decide) (by norm_num))
    (show product 5 23 9 < product 7 21 3 by norm_num [product])
  rw [← left,← right] at less
  linarith

/-- Five constructed partial replies favor the named fit in that comparison. -/
theorem changesScores : risk (1/4) 3 < risk (1/6) 9 := by
  have left := scaledRisk 3 9 3 (by decide) (by decide) (by norm_num)
  have right := scaledRisk 2 10 9 (by decide) (by decide) (by norm_num)
  norm_num at left right
  have less := Real.log_lt_log (productPos 3 9 3 (by decide) (by decide) (by norm_num))
    (show product 3 9 3 < product 2 10 9 by norm_num [product])
  rw [← left,← right] at less
  linarith

theorem fourAndFive :
    LifecycleRequestTable.requestChance mission "other" (law (after 4).counts .full) = 5/28 ∧
    LifecycleRequestTable.requestChance mission "other" (law (after 5).counts .full) = 1/6 := by
  rw [(chances 4).1,(chances 5).1]
  norm_num

open LifecycleRequestTable.Example (ask named w choiceScore readScore namedScore)
open SituatedTypingChoice.Forecast (grade)
open DarkTower.AIF.CascadeBuild (factWeight factBase)

theorem askScore (base : ℝ) (n : ℕ) :
    choiceScore base (law (after n).counts .full) ask = base + risk (10/(4*(10+n))) 9 := by
  rw [readScore _ _ _ (by decide),reading]
  push_cast
  rw [show (10 / (10+(n:ℝ)))/4 = 10/(4*(10+n)) by field_simp]
  norm_num [w,ask,SituatedTypingChoice.Forecast.grade,factWeight,factBase,LifecycleRequestTable.Example.risk,show w ∩ ask = ask by decide]

/-- The order of the single additions at four replies. This does not
compare the first moves over the whole policy menu. -/
theorem nearOneAddition (base : ℝ) :
    choiceScore base (law (after 4).counts .full) ask < choiceScore base 1 named := by
  rw [askScore,namedScore,add_lt_add_iff_left]
  convert nearScores using 1; norm_num

/-- The order of the single additions at five replies, with the same
scope as near. -/
theorem changesOneAddition (base : ℝ) :
    choiceScore base 1 named < choiceScore base (law (after 5).counts .full) ask := by
  rw [askScore,namedScore,add_lt_add_iff_left]
  convert changesScores using 1; norm_num

end Example

namespace WholeMenu
open DarkTower.AIF PolicyPrecision CascadeBuild
open LifecycleClick (Action finish)
open SituatedFitRow.Example (view mixed catalogue mixedFits twoEntries noFills)
open SituatedAllowedPlans.Example (a b both MixedRequests)
open SituatedPlanFuel (padded)
open SituatedPlanFuel.Example (atStart five fivePlans h3 goal wish ra rb)
open SituatedNoReturn (G weight visibleCost)
open SituatedTypingChoice.Forecast (mix)
open LifecycleRequestTable.Example (risk)

abbrev forecast (c : Counts) := prediction view catalogue mixed MixedRequests c
abbrev built (c : Counts) := expanded view catalogue mixed MixedRequests h3 c
abbrev good := SituatedFitRow.allowed view catalogue mixed MixedRequests

theorem idle (c : Counts) (p : Partial SituatedPlanFuel.Example.Two Empty) (y z : Finset (Fin 3))
    (h : p.phase ≠ .justHanded) : (forecast c).mass p y z = if z = y then 1 else 0 := by
  simp [forecast,prediction,SituatedHandOver.predict,h]

theorem idleOrEmpty (c : Counts) (p : Partial SituatedPlanFuel.Example.Two Empty)
    (y z : Finset (Fin 3)) (h : p.phase ≠ .justHanded ∨ p.squares = ∅) :
    (forecast c).mass p y z = if z = y then 1 else 0 := by
  rcases h with e|e
  · exact idle c p y z e
  · simp [forecast,prediction,SituatedHandOver.predict,noFills.2,e,
      SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,SituatedHandOver.context,
      SituatedHandOver.massBy,SituatedHandOver.emptyEndpoint]
    split <;> simp

theorem mixedLaw (c : Counts) (i : SituatedPlanFuel.Example.Two) :
    (forecast c).mass (goal i) (finish mixed) =
      mix (chanceOf catalogue mixed MixedRequests c i) ∅
        (SituatedFitRow.yields catalogue mixed MixedRequests i) := by
  have free : SituatedHandOver.free mixed := by
    apply SituatedHandOver.noNeeds
    intro r hr
    change r ∈ [LifecycleStart.row LifecycleFirstFit.Example.input,LifecycleFirstFit.Example.other] at hr
    simp at hr
    rcases hr with rfl|rfl <;> rfl
  funext z
  simp only [forecast,prediction,SituatedHandOver.contextFree _ _ free,
    SituatedHandOver.predict,if_pos (show (goal i).phase = .justHanded from rfl),
    SituatedHandOver.units,noFills.2,show (goal i).squares = {i} from rfl,Finset.image_empty,
    Finset.empty_union,Finset.image_singleton,SituatedHandOver.one,Sum.elim_inr,atStart]

theorem mixedChance (c : Counts) :
    chanceOf catalogue mixed MixedRequests c a = 1/4 ∧
    chanceOf catalogue mixed MixedRequests c b = (law c .full : ℝ) / 4 := by
  have fresh (i : String) : SituatedHandOver.requestChance mixed i = 1/4 :=
    (SituatedFitRow.freshRequestChance mixed i (by simp [mixed]) (by simp [mixed])).trans
      SituatedTypingChoice.Forecast.fresh
  constructor
  · exact fresh "initial"
  · change LifecycleRequestTable.requestChance mixed "other" (law c .full) = _
    rw [requestFactor,fresh]
    ring

theorem singletonCost (i : Fin 3) (mem : i ∈ wish) (q : ℝ) :
    visibleCost wish (mix q ∅ {i}) = risk q 3 := by
  unfold visibleCost
  rw [← Finset.sum_sdiff (show ({∅,{i}} : Finset (Finset (Fin 3))) ⊆ Finset.univ by simp)]
  have zero : ∑ z ∈ Finset.univ \ {∅,{i}},
       mix q ∅ {i} z * Real.log (mix q ∅ {i} z / factWeight wish z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨a,b⟩ : z ≠ ∅ ∧ z ≠ {i} := by simpa using (Finset.mem_sdiff.mp hz).2
    simp [mix,a,b]
  rw [zero,zero_add,Finset.sum_pair (by simp)]
  norm_num [mix,LifecycleRequestTable.Example.risk,factWeight,Finset.inter_eq_right.mpr
    (Finset.singleton_subset_iff.mpr mem),factBase]

private theorem pairSame (c : Counts) :
    G (built c) (finish mixed) (padded 3 [a,b]) =
      G (built c) (finish mixed) (padded 3 [b,a]) := by
  rw [SituatedPlanFuel.Example.pairG (built c) _ (forecast c) wish (idle c) rfl rfl rfl a b,
    SituatedPlanFuel.Example.pairG (built c) _ (forecast c) wish (idle c) rfl rfl rfl b a]

private theorem singletonOrder (c : Counts) (lo : 0 < (law c .full : ℝ))
    (hi : (law c .full : ℝ) < 1) :
    G (built c) (finish mixed) (padded 3 [a]) <
      G (built c) (finish mixed) (padded 3 [b]) := by
  have mem : (1 : Fin 3) ∈ wish ∧ (2 : Fin 3) ∈ wish := by
    simp [wish,SituatedMissionTrial.wanted,mixed,LifecycleFirstFit.Example.two,
      LifecycleFirstFit.Example.other,LifecycleStart.row]
  have lt := riskStrict ((law c .full : ℝ) / 4) (1/4) 3 (by linarith) (by linarith)
    le_rfl (by norm_num)
  rw [SituatedPlanFuel.Example.singleG (built c) _ (forecast c) wish (idle c) rfl rfl rfl atStart a,
    SituatedPlanFuel.Example.singleG (built c) _ (forecast c) wish (idle c) rfl rfl rfl atStart b]
  simp only [SituatedPlanFuel.Example.firstCost,SituatedPlanFuel.Example.endCost,mixedLaw,
    (mixedChance c).1,(mixedChance c).2,SituatedAllowedPlans.Example.valueA,
    show SituatedFitRow.yields catalogue mixed MixedRequests b = {1} from rfl,
    singletonCost _ mem.1,singletonCost _ mem.2,← EReal.coe_add,EReal.coe_lt_coe_iff]
  linarith

set_option maxHeartbeats 800000 in
private theorem selectedFromFive (c : Counts) (lo : 0 < (law c .full : ℝ))
    (hi : (law c .full : ℝ) < 1) :
    winners view catalogue mixed h3 ⟨c,∅⟩ = {some ra} := by
  let t := built c
  let q := forecast c
  let w := weight t (finish mixed)
  let f := Sum.elim (SituatedNextMove.typing catalogue) (fun i : ↥MixedRequests => Action.fitRow i.val)
  have nd : [a,b].Nodup := by simp [a,b]
  have all (i : SituatedPlanFuel.Example.Two) : i ∈ [a,b] := by
    rcases SituatedAllowedPlans.Example.entries i with rfl|rfl <;> simp
  have ok (p : SituatedPlanFuel.Plan SituatedPlanFuel.Example.Two 3) (mem : p ∈ five) :
      Allowable good p := by
    rw [← fivePlans] at mem
    exact (SituatedPlanFuel.exactPlans _ _ nd all _).mp mem
  have support (p : SituatedPlanFuel.Plan SituatedPlanFuel.Example.Two 3) :
      0 < (buildHabit good (Habit.uniform _)).weight p ↔ Allowable good p := by
    by_cases h : Allowable good p <;> simp [buildHabit,Habit.uniform,h]
  have v (p) (mem : p ∈ five) : w p = EReal.exp (-G t (finish mixed) p) :=
    SituatedNoReturn.weightValue _ _ good rfl rfl (SituatedNoReturn.zeroF _ _ q rfl) _ (ok p mem)
  have eq : w (padded 3 [a,b]) = w (padded 3 [b,a]) := by
    rw [v _ (by simp [five]),v _ (by simp [five]),pairSame c]
  have order : w (padded 3 [b]) < w (padded 3 [a]) := by
    rw [v _ (by simp [five]),v _ (by simp [five])]
    exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (singletonOrder c lo hi))
  have hand : w (padded 3 []) < w (padded 3 [a]) := by
    rw [v _ (by simp [five]),v _ (by simp [five])]
    have e₁ : padded 3 [a] = SituatedNoReturn.add a := by
      funext j
      fin_cases j <;> rfl
    have e₂ : padded 3 ([] : List SituatedPlanFuel.Example.Two) = SituatedNoReturn.hand := by
      funext j
      fin_cases j <;> rfl
    rw [e₁,e₂]
    exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr
      (SituatedNoReturn.ScoreOrder h3 mixed good q (idleOrEmpty c)
        (SituatedNoReturn.preserves _ _ _ _ _ _ _) a))
  have live := SituatedPlanFuel.total mixed t q rfl rfl rfl
    ⟨padded 3 [],(support _).mpr (ok _ (by simp [five]))⟩
  have finite : w (padded 3 [a,b]) ≠ ⊤ := by
    intro e
    exact live.2 (top_unique (e ▸ Finset.single_le_sum (f := w) (fun _ _ => zero_le) (Finset.mem_univ _)))
  have addLt : w (padded 3 [b]) + w (padded 3 [a,b]) <
      w (padded 3 [a]) + w (padded 3 [a,b]) :=
    (ENNReal.add_lt_add_iff_right finite).mpr order
  have handLt : w (padded 3 []) < w (padded 3 [a]) + w (padded 3 [a,b]) :=
    hand.trans_le le_self_add
  have scan := SituatedPlanFuel.full h3 mixed t f [a,b] good nd all support live 5 (by
    rw [(SituatedPlanFuel.compared h3 mixed t f [a,b] good 5).2.1,fivePlans]
    rfl)
  have same : SituatedFitRow.requests view mixed = MixedRequests := rfl
  have nonempty : MixedRequests ≠ ∅ := by simp [MixedRequests,twoEntries.1]
  rw [winners,same]
  unfold trial
  rw [if_neg nonempty,SituatedNextMove.winnersFor,← scan]
  unfold SituatedPlanFuel.Record.winners SituatedPlanFuel.Record.leaders SituatedPlanFuel.compare
  dsimp only
  rw [fivePlans]
  have aa : (padded 3 [a]) (0 : Fin 3) = .addSquare a := rfl
  have ab : (padded 3 [a,b]) (0 : Fin 3) = .addSquare a := rfl
  have bb : (padded 3 [b]) (0 : Fin 3) = .addSquare b := rfl
  have ba : (padded 3 [b,a]) (0 : Fin 3) = .addSquare b := rfl
  have hh : (padded 3 ([] : List SituatedPlanFuel.Example.Two)) (0 : Fin 3) = .handOver := rfl
  have diff : a ≠ b := by simp [a,b]
  have casesMove (m : Move SituatedPlanFuel.Example.Two Empty) :
      m = .handOver ∨ m = .addSquare a ∨ m = .addSquare b := by
    cases m with
    | handOver => exact .inl rfl
    | addJoining j => exact j.elim
    | addSquare i =>
      rcases SituatedAllowedPlans.Example.entries i with rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  have maxima (m : Move SituatedPlanFuel.Example.Two Empty) (u : Move SituatedPlanFuel.Example.Two Empty → ENNReal) :
      (∀ j, u j ≤ u m) ↔ u .handOver ≤ u m ∧ u (.addSquare a) ≤ u m ∧ u (.addSquare b) ≤ u m := by
    refine ⟨fun h => ⟨h _,h _,h _⟩,?_⟩
    rintro ⟨h,j,k⟩ l
    rcases casesMove l with rfl|rfl|rfl
    · exact h
    · exact j
    · exact k
  change (((PlanSearch.leaders (fun p : SituatedPlanFuel.Plan SituatedPlanFuel.Example.Two 3 => p 0)
    (PlanSearch.run (fun p => p 0) w 5 five)).map (SituatedNextMove.translate f)).reverse.dedup.reverse).toFinset = _
  simp only [PlanSearch.leaders,PlanSearch.run,five,List.map_cons,List.map_nil,hh,aa,ab,bb,ba,← eq]
  simp [diff,Ne.symm diff,maxima,handLt.not_ge,handLt.le,addLt.not_ge,addLt.le,
    show SituatedNextMove.translate f (.addSquare a) = some ra from rfl]

/-- At the ruled start both first moves still tie over the five plans. -/
theorem near : winners view catalogue mixed h3 (Example.after 0) = {some ra,some rb} := by
  change winners view catalogue mixed h3 initial = _
  rw [winnersAsToday view catalogue mixed h3 mixedFits SituatedPlanFuel.Example.noExtra]
  have done : (SituatedPlanFuel.scan h3 view catalogue mixed mixedFits 5).result.scan.left = [] := by
    rw [SituatedPlanFuel.Example.mixedRun]
    unfold SituatedPlanFuel.Example.mixedScan
    rw [(SituatedPlanFuel.compared h3 mixed _ _ _ _ 5).2.1,fivePlans]
    rfl
  rw [← SituatedPlanFuel.winners h3 view catalogue mixed mixedFits 5 done,
    SituatedPlanFuel.Record.winners,SituatedPlanFuel.Example.mixedRun,
    SituatedPlanFuel.Example.mixedLeaders.2.2.2.1]
  rfl

/-- After one constructed partial reply only typing with the fit already
in hand is best over all five plans of this three-step trial. This
removes a tie. The existing list order already chose typing. -/
theorem changes : winners view catalogue mixed h3 (Example.after 1) = {some ra} := by
  have r := Example.reading 1
  norm_num at r
  change winners view catalogue mixed h3 ⟨(Example.after 1).counts,(Example.after 1).seen⟩ = _
  have e : winners view catalogue mixed h3 ⟨(Example.after 1).counts,(Example.after 1).seen⟩ =
      winners view catalogue mixed h3 ⟨(Example.after 1).counts,∅⟩ := rfl
  rw [e]
  apply selectedFromFive <;> rw [r] <;> norm_num

end WholeMenu

namespace OrderedExample
open DarkTower.AIF PolicyHorizon PolicyRollout PolicyPrecision CascadeBuild
open LifecycleClick (Action finish)
open LifecycleRequestTable.Example (mission named ask)
open SituatedFitRow.Example (view mixed catalogue)
open LifecycleFirstFit.Example (input other two alt)
open LifecycleStart (row)
open SituatedPlanFuel (padded)
open SituatedPlanFuel.Example (h3 h4 goal pairGoal ra rb)
open SituatedNoReturn (G weight model point visibleCost)
open SituatedTypingChoice (preference)
open SituatedTypingChoice.Forecast (mix)

private theorem eligible :
    LifecycleFirstFit.EligibleIndex view.text mission.mission (LifecycleClick.judgments mission.trail)
      (LifecycleClick.single alt) (LifecycleClick.only alt) (row input) := by
  have e := SituatedFitRow.Example.mixedEligible
  refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
    e.work,?_,e.fresh,?_⟩
  · simp [mission,mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,named]
  · simp [mission,mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,
      LifecycleClick.single,LifecycleClick.only,alt,LifecycleFirstFit.Example.pattern]
  · intro t ht _ ne
    rcases List.mem_cons.mp ht with eq|eq
    · exact (ne (congrArg (·.hole.id) eq)).elim
    · rw [List.mem_singleton.mp eq]; decide +kernel

private theorem menu :
    LifecycleClick.actions view mission = {ra,rb,.stop} := by
  have namedFit : LifecycleClick.fitsInHand view mission (row LifecycleFirstFit.Example.input) =
      [LifecycleClick.key alt] := by
    unfold LifecycleClick.fitsInHand
    rw [show mission.trail = [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅)] from rfl]
    simp only [List.filterMap_cons,List.filterMap_nil]
    rw [if_pos]
    · rfl
    exact ⟨alt,rfl,⟨rfl,rfl,by simp [view,LifecycleClick.key]⟩,
      by simp [LifecycleClick.refused,mission,mixed],eligible⟩
  have otherNone : LifecycleClick.fitsInHand view mission other = [] := by
    simp [LifecycleClick.fitsInHand,mission,mixed,LifecycleClick.listedPattern,other,row,LifecycleClick.note,
      LifecycleClick.citation,alt,LifecycleFirstFit.Example.pattern]
    grind
  have full : LifecycleClick.fullInHand view mission (row LifecycleFirstFit.Example.input) :=
    ⟨_,_,List.mem_singleton_self _,by rw [namedFit]; exact List.mem_singleton_self _,rfl,rfl,⟨rfl,rfl⟩,by
      simp [LifecycleClick.owed,LifecycleClick.finish,mission,mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,
        LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,LifecycleClick.note,alt,LifecycleFirstFit.Example.pattern,named]⟩
  have one := LifecycleClick.oneKey _ _ _ _ namedFit full
  simp only [LifecycleClick.actions,LifecycleClick.menu,show mission.mission.rows =
    [row LifecycleFirstFit.Example.input,other] from rfl,List.flatMap_cons,List.flatMap_nil,LifecycleClick.offer,one,
    if_neg (LifecycleClick.noFull _ _ _ otherNone),if_pos full,show LifecycleClick.typingKeys view mission other = [] by
      simp [LifecycleClick.typingKeys,otherNone]]
  simp [LifecycleClick.needsWrite,LifecycleClick.canFill,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,mission,mixed,two,
    LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,ask,named]

  ext x
  simp [ra,rb]
  tauto

private theorem noExtra : SituatedNextMove.extra view mission = [] := by
  apply SituatedNextMove.noTextList
  intro r hr
  refine ⟨by simp [LifecycleSplit.parentStatement,mission,mixed],?_⟩
  intro h
  have m : Action.attemptFill r.hole.id ∈ LifecycleClick.actions view mission := by
    simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
    exact .inr ⟨r,hr,by simp [h.2.1,h.1]⟩
  simp [menu,ra,rb] at m

abbrev requests := SituatedFitRow.requests view mission
private theorem requestList : requests = {"other"} := by
  simp [requests,SituatedFitRow.requests,menu,ra,rb]

abbrev Item := SituatedFitRow.Entry catalogue requests

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

abbrev a : Item := .inl ⟨0,by decide⟩
abbrev b : Item := .inr ⟨"other",by rw [requestList]; simp⟩

private theorem entries (i : Item) : i = a ∨ i = b := by
  cases i with
  | inl i => left; fin_cases i; rfl
  | inr i =>
    right
    have eq := congrArg (fun ids : Finset String => i.val ∈ ids) requestList
    exact congrArg Sum.inr (Subtype.ext (Finset.mem_singleton.mp (Eq.mp eq i.property)))

private theorem atStart : finish mission = ∅ := by
  simp [finish,mission,mixed,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,two,
    LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row]

private theorem factsA : SituatedFitRow.yields catalogue mission requests a = named := by
  change SituatedMissionTrial.credit mission (catalogue.get ⟨0,by decide⟩).1 = _
  rw [SituatedMissionTrial.full]
  · rfl
  · simp [LifecycleClick.missing,finish,mission,mixed,catalogue,alt,
      LifecycleFirstFit.Example.pattern,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,two,LifecycleFirstFit.Example.mission,
      LifecycleFirstFit.Example.ctx0,other,row,named]

private theorem factsB : SituatedFitRow.yields catalogue mission requests b = ask := rfl
private theorem disjoint : Disjoint named ask := by decide

abbrev good := SituatedFitRow.allowed view catalogue mission requests
private theorem both (sq : Finset Item) (js : Finset Empty) : good sq js := by
  constructor
  · intro i _
    fin_cases i
    exact ⟨row input, eligible⟩
  · intro i _ j _
    rcases entries i with rfl|rfl <;> rcases entries j with rfl|rfl
    · exact fun _ => rfl
    · rintro (h|h)
      · exact ((by decide : "initial" ≠ "other") h).elim
      · rw [factsA,factsB] at h
        exact ((by decide : named ≠ ask) h).elim
    · rintro (h|h)
      · exact ((by decide : "other" ≠ "initial") h).elim
      · rw [factsA,factsB] at h
        exact ((by decide : named ≠ ask) h.symm).elim
    · exact fun _ => rfl

abbrev wish := SituatedMissionTrial.wanted mission
private theorem wishAll : wish = Finset.univ := by
  ext i
  fin_cases i <;> simp [wish,SituatedMissionTrial.wanted,mission,mixed,two,other,row,ask,named]

abbrev forecast (c : Counts) := prediction view catalogue mission requests c
abbrev built {T : ℕ} (ht : 2 ≤ T) (c : Counts) := expanded view catalogue mission requests ht c

private theorem noAttempts : SituatedHandOver.attempts view mission = ∅ := by
  ext i
  rw [SituatedHandOver.offered]
  simp [menu,ra,rb]

private theorem idle (c : Counts) (p : Partial Item Empty) (y z : Finset (Fin 3))
    (h : p.phase ≠ .justHanded) : (forecast c).mass p y z = if z = y then 1 else 0 := by
  simp [forecast,prediction,SituatedHandOver.predict,h]

private theorem idleOrEmpty (c : Counts) (p : Partial Item Empty)
    (y z : Finset (Fin 3)) (h : p.phase ≠ .justHanded ∨ p.squares = ∅) :
    (forecast c).mass p y z = if z = y then 1 else 0 := by
  rcases h with e|e
  · exact idle c p y z e
  · simp [forecast,prediction,SituatedHandOver.predict,noAttempts,e,
      SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,SituatedHandOver.context,
      SituatedHandOver.massBy,SituatedHandOver.emptyEndpoint]
    split <;> simp

private theorem endpoint (c : Counts) (i : Item) :
    (forecast c).mass (goal i) (finish mission) =
      mix (chanceOf catalogue mission requests c i) ∅
        (SituatedFitRow.yields catalogue mission requests i) := by
  have free : SituatedHandOver.free mission := by
    apply SituatedHandOver.noNeeds
    intro r hr
    change r ∈ [row input,other] at hr
    simp at hr
    rcases hr with rfl|rfl <;> rfl
  funext z
  simp only [forecast,prediction,SituatedHandOver.contextFree _ _ free,
    SituatedHandOver.predict,if_pos (show (goal i).phase = .justHanded from rfl),
    SituatedHandOver.units,noAttempts,show (goal i).squares = {i} from rfl,Finset.image_empty,
    Finset.empty_union,Finset.image_singleton,SituatedHandOver.one,Sum.elim_inr,atStart]

private theorem cost (n : ℕ) :
    visibleCost wish ((forecast (Example.after n).counts).mass (goal a) (finish mission)) = LifecycleRequestTable.Example.risk (1/4) 3 ∧
    visibleCost wish ((forecast (Example.after n).counts).mass (goal b) (finish mission)) =
      LifecycleRequestTable.Example.risk (10/(4*(10+n))) 9 := by
  rw [endpoint,endpoint,factsA,factsB]
  change visibleCost wish (mix (SituatedHandOver.requestChance mission "initial") ∅ named) = _ ∧
    visibleCost wish (mix (LifecycleRequestTable.requestChance mission "other"
      (law (Example.after n).counts .full)) ∅ ask) = _
  rw [(Example.chances n).1,(Example.chances n).2]
  have eval (u : Finset (Fin 3)) (ne : u ≠ ∅) (q : ℝ) :
      visibleCost wish (mix q ∅ u) = LifecycleRequestTable.Example.risk q (factWeight wish u) := by
    unfold visibleCost
    rw [← Finset.sum_sdiff (show ({∅,u} : Finset (Finset (Fin 3))) ⊆ Finset.univ by simp)]
    have zero : ∑ z ∈ Finset.univ \ {∅,u},
        mix q ∅ u z * Real.log (mix q ∅ u z / factWeight wish z) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨a,b⟩ : z ≠ ∅ ∧ z ≠ u := by simpa using (Finset.mem_sdiff.mp hz).2
      simp [mix,a,b]
    rw [zero,zero_add,Finset.sum_pair ne.symm]
    simp [mix,ne,Ne.symm ne,LifecycleRequestTable.Example.risk,factWeight]
  rw [eval _ (by decide),eval _ (by decide),wishAll]
  norm_num [factWeight,named,ask,factBase]

private theorem scores (n : ℕ) :
    let x := built h3 (Example.after n).counts
    (G x (finish mission) (padded 3 [b]) < G x (finish mission) (padded 3 [a]) ↔
      LifecycleRequestTable.Example.risk (10/(4*(10+n))) 9 < LifecycleRequestTable.Example.risk (1/4) 3) ∧
    (G x (finish mission) (padded 3 [a]) < G x (finish mission) (padded 3 [b]) ↔
      LifecycleRequestTable.Example.risk (1/4) 3 < LifecycleRequestTable.Example.risk (10/(4*(10+n))) 9) := by
  intro x
  let q := forecast (Example.after n).counts
  rw [SituatedPlanFuel.Example.singleG x _ q wish (idle _) rfl rfl rfl atStart a,
    SituatedPlanFuel.Example.singleG x _ q wish (idle _) rfl rfl rfl atStart b]
  simp only [SituatedPlanFuel.Example.firstCost,SituatedPlanFuel.Example.endCost,q,
    ← EReal.coe_add,EReal.coe_lt_coe_iff]
  rw [(cost n).1,(cost n).2]
  constructor <;> constructor <;> intro lt <;> linarith

private theorem pair3 (c : Counts) :
    G (built h3 c) (finish mission) (padded 3 [a,b]) =
      G (built h3 c) (finish mission) (padded 3 [b,a]) := by
  rw [SituatedPlanFuel.Example.pairG (built h3 c) _ (forecast c) wish (idle c) rfl rfl rfl a b,
    SituatedPlanFuel.Example.pairG (built h3 c) _ (forecast c) wish (idle c) rfl rfl rfl b a]

section FourSteps
variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

private abbrev seq4 (xs : List A) := policySeq (show 0 < 4 by decide) (padded 4 xs)

private def term (x : Finset V) (q : EndPrediction V A Empty) (w : Finset V)
    (σ : ℕ → Move A Empty) (n : ℕ) :=
  stepTerm (model x q) σ n (preference w).mass

private theorem fourthTerm
    (t3 : SituatedFitRow.ModelTrial V A 3) (t4 : SituatedFitRow.ModelTrial V A 4)
    (x : Finset V) (q : EndPrediction V A Empty) (w : Finset V)
    (m3 : t3.gen.model = model x q) (m4 : t4.gen.model = model x q)
    (c3 : t3.gen.C = preference w) (c4 : t4.gen.C = preference w)
    (n3 : t3.novelty = fun _ _ => 0) (n4 : t4.novelty = fun _ _ => 0)
    (xs : List A) (small : xs.length ≤ 2) :
    G t4 x (padded 4 xs) = G t3 x (padded 3 xs) + term x q w (seq4 xs) 4 := by
  rw [SituatedNoReturn.evaluated _ _ q m4 n4,SituatedNoReturn.evaluated _ _ q m3 n3,
    Preference.shift,Preference.shift,m4,m3,c4,c3]
  simp only [horizonEFE,Fin.sum_univ_four,Fin.sum_univ_three,Nat.zero_add]
  let g4 (n : ℕ) := term x q w (seq4 xs) n
  let g3 (n : ℕ) := term x q w (policySeq (show 0 < 3 by decide) (padded 3 xs)) n
  have same (k : ℕ) (hk : k ≤ 3) : g4 k = g3 k := by
    unfold g4 g3 term
    apply stepTerm_congr
    intro m hm
    have mlt : m < 3 := by omega
    rcases xs with _|⟨i,_|⟨j,_|⟨k,ys⟩⟩⟩
    · interval_cases m <;> rfl
    · interval_cases m <;> rfl
    · interval_cases m <;> rfl
    · simp at small
  change g4 1 + g4 2 + g4 3 + g4 4 = g3 1 + g3 2 + g3 3 + g4 4
  rw [same 1 (by decide),same 2 (by decide),same 3 (by decide)]

private theorem fourthSingle (x : Finset V) (q : EndPrediction V A Empty) (w : Finset V)
    (idle : ∀ p y z, p.phase ≠ .justHanded → q.mass p y z = if z = y then 1 else 0)
    (i : A) :
    term x q w (seq4 [i]) 4 = SituatedPlanFuel.Example.endCost x q w (goal i) 4 := by
  let σ := seq4 [i]
  have first : σ 0 = .addSquare i := rfl
  have rest : ∀ k, σ (k+1) = .handOver := by
    intro k
    simp [σ,seq4,policySeq,padded,SituatedAllowedPlans.moves]
    intro h
    have : k < 3 := by omega
    interval_cases k <;> rfl
  obtain ⟨p,last,_,_,_,roll⟩ := SituatedNoReturn.addRoll x q idle σ i first rest 3
  exact SituatedNoReturn.finalValue x q w σ 4 p _ (by simpa using roll)
    (by simpa using last) (q.nonneg _ _) (q.rowsum _ _)

private theorem pairRoll (x : Finset V) (q : EndPrediction V A Empty)
    (idle : ∀ p y z, p.phase ≠ .justHanded → q.mass p y z = if z = y then 1 else 0)
    (i j : A) :
    rolloutState (model x q) (seq4 [i,j]) 3 =
      SituatedNoReturn.law q (pairGoal i j) (point x) := by
  let σ := seq4 [i,j]
  have e1 := SituatedNoReturn.advance _ _ _ _ _ _ (SituatedNoReturn.initialRoll x q idle σ)
  rw [SituatedNoReturn.stationary _ idle _ (by simp [start])] at e1
  have e2 := SituatedNoReturn.advance _ _ _ _ _ _ e1
  rw [SituatedNoReturn.stationary _ idle _ (by
    simp [σ,seq4,policySeq,padded,SituatedAllowedPlans.moves,step,start])] at e2
  rw [show σ 0 = .addSquare i from rfl,show σ 1 = .addSquare j from rfl] at e2
  change rolloutState (model x q) σ 2 =
    SituatedNoReturn.law q (step (.addSquare j) (step (.addSquare i) start)) (point x) at e2
  have e3 := SituatedNoReturn.advance _ _ _ _ _ _ e2
  rw [SituatedNoReturn.stationary _ idle _ (by simp [step,start])] at e3
  rw [show σ 2 = .handOver from rfl] at e3
  exact e3

/-- At the final prediction both orders have the same set of additions,
with the same start facts and the same hand-over. -/
private theorem sameFourth (x : Finset V) (q : EndPrediction V A Empty) (w : Finset V)
    (idle : ∀ p y z, p.phase ≠ .justHanded → q.mass p y z = if z = y then 1 else 0)
    (i j : A) :
    term x q w (seq4 [i,j]) 4 = term x q w (seq4 [j,i]) 4 := by
  have endSame : pairGoal i j = pairGoal j i := by
    simp [pairGoal,SituatedPlanFuel.Example.position,step,start]
    exact Finset.pair_comm j i
  have before : rolloutState (model x q) (seq4 [i,j]) 3 =
      rolloutState (model x q) (seq4 [j,i]) 3 := by
    rw [pairRoll x q idle,pairRoll x q idle,endSame]
  have after : rolloutState (model x q) (seq4 [i,j]) 4 =
      rolloutState (model x q) (seq4 [j,i]) 4 := by
    funext z
    rw [show (4:ℕ) = 3+1 from rfl,rolloutState_succ,rolloutState_succ,before,
      show seq4 [i,j] 3 = Move.handOver from rfl,
      show seq4 [j,i] 3 = Move.handOver from rfl]
  simp only [term,stepTerm,stepRisk,stepAmbiguity,predictedOutcome,after]

end FourSteps

private theorem fourth (c : Counts) (xs : List Item) (small : xs.length ≤ 2) :
    G (built h4 c) (finish mission) (padded 4 xs) =
      G (built h3 c) (finish mission) (padded 3 xs) +
        term (finish mission) (forecast c) wish (seq4 xs) 4 :=
  fourthTerm _ _ _ _ _ rfl rfl rfl rfl rfl rfl xs small

private theorem pair4 (c : Counts) :
    G (built h4 c) (finish mission) (padded 4 [a,b]) =
      G (built h4 c) (finish mission) (padded 4 [b,a]) := by
  rw [fourth c [a,b] (by decide),fourth c [b,a] (by decide),
    pair3 c,sameFourth _ _ _ (idle c)]

private theorem scores4 (n : ℕ) :
    let x := built h4 (Example.after n).counts
    (G x (finish mission) (padded 4 [b]) < G x (finish mission) (padded 4 [a]) ↔
      LifecycleRequestTable.Example.risk (10/(4*(10+n))) 9 < LifecycleRequestTable.Example.risk (1/4) 3) ∧
    (G x (finish mission) (padded 4 [a]) < G x (finish mission) (padded 4 [b]) ↔
      LifecycleRequestTable.Example.risk (1/4) 3 < LifecycleRequestTable.Example.risk (10/(4*(10+n))) 9) := by
  intro x
  let c := (Example.after n).counts
  let q := forecast c
  let y := built h3 c
  change (G (built h4 c) _ _ < G (built h4 c) _ _ ↔ _) ∧
    (G (built h4 c) _ _ < G (built h4 c) _ _ ↔ _)
  rw [fourth c [a] (by decide),fourth c [b] (by decide),
    fourthSingle _ q wish (idle c) a,fourthSingle _ q wish (idle c) b,
    SituatedPlanFuel.Example.singleG y _ q wish (idle _) rfl rfl rfl atStart a,
    SituatedPlanFuel.Example.singleG y _ q wish (idle _) rfl rfl rfl atStart b]
  simp only [SituatedPlanFuel.Example.firstCost,SituatedPlanFuel.Example.endCost,q,c,
    ← EReal.coe_add,EReal.coe_lt_coe_iff]
  rw [(cost n).1,(cost n).2]
  constructor <;> constructor <;> intro lt <;> linarith

private def five (T : ℕ) : List (SituatedPlanFuel.Plan Item T) :=
  [padded T [],padded T [a],padded T [b],padded T [a,b],padded T [b,a]]

private theorem fivePlans {T : ℕ} (ht : 3 ≤ T) : SituatedPlanFuel.plans good T [a,b] = five T := by
  have sub : [a,b].sublists = [[],[a],[b],[a,b]] := by
    rw [List.sublists_cons,List.sublists_singleton]
    rfl
  have raw : SituatedPlanFuel.sequences good T [a,b] = [[],[a],[b],[a,b],[b,a]] := by
    unfold SituatedPlanFuel.sequences
    rw [sub]
    simp only [List.filter_cons,List.filter_nil,List.length_cons,List.length_nil,
      show ∀ s j, good s j from both, and_true,decide_eq_true_eq]
    norm_num
    simp [List.permutations,List.permutationsAux2,show 0 < T by omega,show 1 < T by omega,
      show 2 < T by omega]
  rw [SituatedPlanFuel.plans,raw,List.dedup_eq_self.mpr]
  · rfl
  have ne : a ≠ b := by simp [a,b]
  apply List.Nodup.map_on
  · intro l hl k hk eq
    have short : ∀ t ∈ [[],[a],[b],[a,b],[b,a]], List.length t < T := by
      intro t ht'
      simp at ht'
      rcases ht' with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
    exact SituatedPlanFuel.unpad l k ((SituatedPlanFuel.padding l (short l hl)).symm.trans
      ((congrArg List.ofFn eq).trans (SituatedPlanFuel.padding k (short k hk))))
  · simp [ne,Ne.symm ne]

private theorem firstSingle (xs : List Action) (u : Action) (mem : u ∈ xs) :
    SituatedNextMove.first xs {u} = some u := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    by_cases eq : a = u
    · subst a
      simp [SituatedNextMove.first]
    · have h := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      simpa [SituatedNextMove.first,eq] using h

set_option maxHeartbeats 1200000 in
/-- Compare every allowed policy. The two pair policies contribute the
same weight to opposite first moves. The bare hand-over is behind both
single additions. -/
private theorem winnersFromFive {T : ℕ} (ht : 3 ≤ T) (table : Table)
    (pairs : G (built (by omega : 2 ≤ T) table.counts) (finish mission) (padded T [a,b]) =
      G (built (by omega : 2 ≤ T) table.counts) (finish mission) (padded T [b,a])) :
    let ht' : 2 ≤ T := by omega
    let x := built ht' table.counts
    (G x (finish mission) (padded T [a]) < G x (finish mission) (padded T [b]) →
      winners view catalogue mission ht' table = {some ra}) ∧
    (G x (finish mission) (padded T [b]) < G x (finish mission) (padded T [a]) →
      winners view catalogue mission ht' table = {some rb}) := by
  intro ht' t
  let c := table.counts
  let q := forecast c
  let w := weight t (finish mission)
  let f := Sum.elim (SituatedNextMove.typing catalogue) (fun i : ↥requests => Action.fitRow i.val)
  have ne : a ≠ b := by simp [a,b]
  have nd : [a,b].Nodup := by simp [ne]
  have all (i : Item) : i ∈ [a,b] := by
    rcases entries i with rfl|rfl <;> simp
  have ok (p : SituatedPlanFuel.Plan Item T) (mem : p ∈ five T) : Allowable good p := by
    rw [← fivePlans ht] at mem
    exact (SituatedPlanFuel.exactPlans _ _ nd all _).mp mem
  have support (p : SituatedPlanFuel.Plan Item T) :
      0 < (buildHabit good (Habit.uniform _)).weight p ↔ Allowable good p := by
    by_cases h : Allowable good p <;> simp [buildHabit,Habit.uniform,h]
  have value p (hp : p ∈ five T) : w p = EReal.exp (-G t (finish mission) p) :=
    SituatedNoReturn.weightValue _ _ good rfl rfl (SituatedNoReturn.zeroF _ _ q rfl) _ (ok p hp)
  have eq : w (padded T [a,b]) = w (padded T [b,a]) := by
    rw [value _ (by simp [five]),value _ (by simp [five]),pairs]
  let head := fun p : SituatedPlanFuel.Plan Item T => p ⟨0,by omega⟩
  have empty : head (padded T []) = .handOver := by
    simp [head,padded,SituatedAllowedPlans.moves,show 0 < T by omega]
  have lone (i : Item) : head (padded T [i]) = .addSquare i := rfl
  have two (i j : Item) : head (padded T [i,j]) = .addSquare i := rfl
  have hHand : padded T ([] : List Item) = SituatedNoReturn.hand := by
    funext j
    simp [padded,SituatedAllowedPlans.moves,j.isLt]
  have hAdd (i : Item) : padded T [i] = SituatedNoReturn.add i := by
    funext j
    by_cases h : j.val = 0
    · have zj : j = ⟨0,by omega⟩ := Fin.ext h
      rw [zj]
      rfl
    · obtain ⟨k,hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val-1,by omega⟩
      simp [padded,SituatedAllowedPlans.moves,SituatedNoReturn.add,hk,
        show k < T-1 by omega]
  have hand (i : Item) (mem : i ∈ [a,b]) : w (padded T []) < w (padded T [i]) := by
    have live : padded T [i] ∈ five T := by
      simp at mem
      rcases mem with rfl|rfl <;> simp [five]
    rw [value _ (by simp [five]),value _ live,hHand,hAdd]
    exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr
      (SituatedNoReturn.ScoreOrder ht' mission good q (idleOrEmpty c)
        (SituatedNoReturn.preserves _ _ _ _ _ _ _) i))
  have live := SituatedPlanFuel.total mission t q rfl rfl rfl
    ⟨padded T [],(support _).mpr (ok _ (by simp [five]))⟩
  have finite : w (padded T [a,b]) ≠ ⊤ := by
    intro e
    exact live.2 (top_unique (e ▸ Finset.single_le_sum (f := w) (fun _ _ => zero_le) (Finset.mem_univ _)))
  have scan := SituatedPlanFuel.full ht' mission t f [a,b] good nd all support live 5 (by
    rw [(SituatedPlanFuel.compared ht' mission t f [a,b] good 5).2.1,fivePlans ht]
    rfl)
  let sumA := w (padded T [a]) + w (padded T [a,b])
  let sumB := w (padded T [b]) + w (padded T [a,b])
  have handA : w (padded T []) < sumA := (hand a (by simp)).trans_le le_self_add
  have handB : w (padded T []) < sumB := (hand b (by simp)).trans_le le_self_add
  have scanRead :
      winners view catalogue mission ht' table =
        ((PlanSearch.leaders head (PlanSearch.run head w 5 (five T))).map
          (SituatedNextMove.translate f)).toFinset := by
    have nonempty : requests ≠ ∅ := by rw [requestList]; simp
    unfold winners trial
    rw [if_neg nonempty,SituatedNextMove.winnersFor,← scan]
    unfold SituatedPlanFuel.Record.winners SituatedPlanFuel.Record.leaders SituatedPlanFuel.compare
    dsimp only
    rw [fivePlans ht]
    ext z
    simp only [List.mem_toFinset,List.mem_dedup,List.mem_reverse]; rfl
  have casesMove (m : Move Item Empty) : m = .handOver ∨ m = .addSquare a ∨ m = .addSquare b := by
    cases m with
    | handOver => exact .inl rfl
    | addJoining j => exact j.elim
    | addSquare i =>
      rcases entries i with rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  let run := PlanSearch.run head w 5 (five T)
  have saw : run.looked.map head =
      [.handOver,.addSquare a,.addSquare b,.addSquare a,.addSquare b] := by
    simp only [run,PlanSearch.run,five,List.map_cons,List.map_nil,empty,lone,two]
  have handSum : run.sums .handOver = w (padded T []) := by
    simp [run,PlanSearch.run,five,empty,lone,two]
  have sumAtA : run.sums (.addSquare a) = sumA := by
    simp [run,PlanSearch.run,five,empty,lone,two,Ne.symm ne,sumA]
  have sumAtB : run.sums (.addSquare b) = sumB := by
    simp [run,PlanSearch.run,five,empty,lone,two,ne,sumB,← eq]
  have pick (i j : Item) (iSeen : Move.addSquare i ∈ run.looked.map head)
      (all : ∀ m : Move Item Empty, m = .handOver ∨ m = .addSquare i ∨ m = .addSquare j)
      (better : run.sums (.addSquare j) < run.sums (.addSquare i))
      (handLower : run.sums .handOver < run.sums (.addSquare i)) :
      ∀ m, m ∈ PlanSearch.leaders head run ↔ m = .addSquare i := by
    intro m
    rw [PlanSearch.mem_leaders]
    constructor
    · intro h
      rcases all m with rfl|rfl|rfl
      · exact (handLower.not_ge (h.2 _)).elim
      · rfl
      · exact (better.not_ge (h.2 _)).elim
    · rintro rfl
      refine ⟨iSeen,fun m => ?_⟩
      rcases all m with rfl|rfl|rfl
      · exact handLower.le
      · exact le_rfl
      · exact better.le
  have lower (i j : Item) (hi : i ∈ [a,b]) (hj : j ∈ [a,b])
      (hlt : G t (finish mission) (padded T [i]) < G t (finish mission) (padded T [j])) :
      w (padded T [j]) + w (padded T [a,b]) < w (padded T [i]) + w (padded T [a,b]) := by
    have mem (k : Item) (hk : k ∈ [a,b]) : padded T [k] ∈ five T := by
      simp at hk
      rcases hk with rfl|rfl <;> simp [five]
    apply (ENNReal.add_lt_add_iff_right finite).mpr
    rw [value _ (mem j hj),value _ (mem i hi)]
    exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr hlt)
  have aRead : SituatedNextMove.translate f (.addSquare a) = some ra := rfl
  have bRead : SituatedNextMove.translate f (.addSquare b) = some rb := rfl
  have sawA : Move.addSquare a ∈ run.looked.map head := by rw [saw]; simp
  have sawB : Move.addSquare b ∈ run.looked.map head := by rw [saw]; simp
  rw [scanRead]
  constructor
  · intro order
    have bet : run.sums (.addSquare b) < run.sums (.addSquare a) := by
      rw [sumAtA,sumAtB]
      exact lower a b (by simp) (by simp) order
    have win := pick a b sawA casesMove bet (by rw [handSum,sumAtA]; exact handA)
    ext z
    change z ∈ ((PlanSearch.leaders head run).map (SituatedNextMove.translate f)).toFinset ↔ _
    simp [win,aRead,eq_comm]
  · intro order
    have bet : run.sums (.addSquare a) < run.sums (.addSquare b) := by
      rw [sumAtA,sumAtB]
      exact lower b a (by simp) (by simp) order
    have reverse (m : Move Item Empty) : m = .handOver ∨ m = .addSquare b ∨ m = .addSquare a := by
      exact (casesMove m).imp_right Or.symm
    have win := pick b a sawB reverse bet (by rw [handSum,sumAtB]; exact handB)
    ext z
    change z ∈ ((PlanSearch.leaders head run).map (SituatedNextMove.translate f)).toFinset ↔ _
    simp [win,bRead,eq_comm]

abbrev ordered := SituatedNextMove.ordered view mission

private def select {T : ℕ} (ht : 2 ≤ T) (table : Table) :=
  SituatedNextMove.first ordered
    ((winners view catalogue mission ht table).biUnion fun u =>
      match u with | none => ∅ | some action => {action})

/-- The order has a unique leading action at both horizons after four
constructed partial replies. It still takes the request. -/
theorem near :
    winners view catalogue mission h3 (Example.after 4) = {some rb} ∧
    winners view catalogue mission h4 (Example.after 4) = {some rb} ∧
    select h3 (Example.after 4) = some rb ∧ select h4 (Example.after 4) = some rb := by
  have cmp : LifecycleRequestTable.Example.risk (10/(4*(10+(4:ℕ)))) 9 < LifecycleRequestTable.Example.risk (1/4) 3 := by
    convert Example.nearScores using 1; norm_num
  have w3 := (winnersFromFive (T := 3) (by decide) (Example.after 4) (pair3 _)).2 ((scores 4).1.mpr cmp)
  have w4 := (winnersFromFive (T := 4) (by decide) (Example.after 4) (pair4 _)).2 ((scores4 4).1.mpr cmp)
  have mem : rb ∈ ordered := SituatedNextMove.covers _ _ LifecycleRequestTable.Example.offers.1 (by decide)
  refine ⟨w3,w4,?_,?_⟩
  · simpa [select,w3] using firstSingle ordered rb mem
  · simpa [select,w4] using firstSingle ordered rb mem

/-- After five constructed partial replies the order takes the fit in
hand, again with a unique leading action at both horizons. -/
theorem changes :
    winners view catalogue mission h3 (Example.after 5) = {some ra} ∧
    winners view catalogue mission h4 (Example.after 5) = {some ra} ∧
    select h3 (Example.after 5) = some ra ∧ select h4 (Example.after 5) = some ra := by
  have cmp : LifecycleRequestTable.Example.risk (1/4) 3 < LifecycleRequestTable.Example.risk (10/(4*(10+(5:ℕ)))) 9 := by
    convert Example.changesScores using 1; norm_num
  have w3 := (winnersFromFive (T := 3) (by decide) (Example.after 5) (pair3 _)).1 ((scores 5).2.mpr cmp)
  have w4 := (winnersFromFive (T := 4) (by decide) (Example.after 5) (pair4 _)).1 ((scores4 5).2.mpr cmp)
  have mem : ra ∈ ordered := SituatedNextMove.covers _ _ LifecycleRequestTable.Example.offers.2 (by decide)
  refine ⟨w3,w4,?_,?_⟩
  · simpa [select,w3] using firstSingle ordered ra mem
  · simpa [select,w4] using firstSingle ordered ra mem

end OrderedExample

end
end DarkTower.WarMachine.LifecycleRequestChoice
