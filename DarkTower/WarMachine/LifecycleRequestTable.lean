import DarkTower.WarMachine.SituatedFitRow
import DarkTower.AIF.Forgetting

/-!
One column of b for asking for a pattern. This is a forecast of the reply,
before the typing and fill readings. It is pooled across missions. A finer
table could distinguish fitter, subject and size of the outstanding goal.
The initial law, strength and rates are provisional (claude-67).
Only the executed request supplies a count. No choice reads this file yet.
-/
namespace DarkTower.WarMachine.LifecycleRequestTable
open DarkTower.AIF
open LifecycleClick (Action EntryOn SavedOn)
open SituatedTypingChoice.Forecast (chance passing adequateValue)
open scoped Classical
noncomputable section

inductive Outcome where
  | full | part | noneFits
  deriving DecidableEq, Fintype

structure Rates where
  η : ℚ
  ω : ℚ
  learn : 0 ≤ η
  keep : 0 < ω
  limit : ω ≤ 1

def settings : ℚ × ℚ × Rates := (9/10, 10, ⟨1,1,by norm_num,by norm_num,le_rfl⟩)

structure Counts where
  conc : Outcome → ℚ
  pos : ∀ i, 0 < conc i

def seed : Counts where
  conc i := settings.2.1 * (if i = .full then settings.1 else (1-settings.1)/2)
  pos i := by cases i <;> norm_num [settings] <;> simp

theorem sumThree (f : Outcome → ℚ) :
    ∑ i, f i = f .full + f .part + f .noneFits := by
  rw [show (Finset.univ : Finset Outcome) = {.full,.part,.noneFits} by decide]
  simp [add_assoc]

def total (c : Counts) := ∑ i, c.conc i
theorem totalPos (c : Counts) : 0 < total c := by
  rw [total,sumThree]
  exact add_pos (add_pos (c.pos _) (c.pos _)) (c.pos _)

def law (c : Counts) (i : Outcome) := c.conc i / total c
theorem normalized (c : Counts) : ∑ i, law c i = 1 := by
  simp only [law, ← Finset.sum_div]
  exact div_self (totalPos c).ne'

theorem inside (c : Counts) (i : Outcome) : 0 < law c i ∧ law c i < 1 := by
  refine ⟨div_pos (c.pos i) (totalPos c), (div_lt_one (totalPos c)).mpr ?_⟩
  rw [total,sumThree]
  have a := c.pos .full
  have b := c.pos .part
  have d := c.pos .noneFits
  cases i <;> linarith

theorem startLaw : total seed = 10 ∧ law seed .full = 9/10 ∧
    law seed .part = 1/20 ∧ law seed .noneFits = 1/20 := by
  norm_num [law,total,sumThree,seed,settings]
  simp
  norm_num

def add (r : Rates) (c : Counts) (k : Outcome) : Counts where
  conc i := r.ω * c.conc i + if i = k then r.η else 0
  pos i := add_pos_of_pos_of_nonneg (mul_pos r.keep (c.pos i)) (by
    split
    · exact r.learn
    · exact le_rfl)

def retained (r : Rates) (c : Counts) : DirichletLearning.DirichletParams Outcome Unit :=
  ⟨fun i _ => ↑(r.ω * c.conc i), fun i _ => by exact_mod_cast mul_pos r.keep (c.pos i)⟩

theorem step (r : Rates) (c : Counts) (k i : Outcome) :
    ((add r c k).conc i : ℝ) = (DirichletLearning.step (retained r c)
      (fun j => if j = k then (r.η : ℝ) else 0, fun _ => 1)
      (by intro j; dsimp; split; exact_mod_cast r.learn; exact le_rfl)
      (by intro _; exact zero_le_one)).conc i () := by
  by_cases h : i = k <;> simp [add, DirichletLearning.step, retained, h]

/-- The observed transition has unit mass on the request's start and on
its answer. This is the b entry of learnForgetting_b for that count. -/
theorem transition (r : Rates) (c : Counts) (k i : Outcome) :
    ((add r c k).conc i : ℝ) = (r.ω : ℝ) * c.conc i +
      (r.η : ℝ) * (if i = k then 1 else 0) := by
  by_cases h : i = k <;> simp [add,h]

theorem totalAfter (r : Rates) (c : Counts) (k : Outcome) :
    total (add r c k) = r.ω * total c + r.η := by
  simp [total,add,Finset.sum_add_distrib,← Finset.mul_sum]

theorem raises (r : Rates) (h : 0 < r.η) (c : Counts) :
    law c .full < law (add r c .full) .full := by
  have lt := (div_lt_one (totalPos c)).mp (inside c .full).2
  unfold law
  rw [div_lt_div_iff₀ (totalPos c) (totalPos _),totalAfter]
  simp only [add,if_true]
  nlinarith [mul_pos h (sub_pos.mpr lt)]

theorem lowers (r : Rates) (h : 0 < r.η) (c : Counts) (k : Outcome) (ne : k ≠ .full) :
    law (add r c k) .full < law c .full := by
  unfold law
  rw [div_lt_div_iff₀ (totalPos _) (totalPos c),totalAfter]
  simp only [add,if_neg (Ne.symm ne),add_zero]
  nlinarith [mul_pos h (c.pos .full)]

section Transition
open DarkTower.AIF.PolicyPrecision
variable {S O U Ω : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype O]
  [DecidableEq O] [Nonempty O] [Fintype U] [DecidableEq U] [Fintype Ω] {T : ℕ}

/-- The count is the stopped transition count for an observed request.
No predicted suffix contributes. The displayed equality is on the three
allowed destinations of this column. -/
theorem learns (r : Rates) (c : Counts) (k : Outcome)
    (b : Concentrations S O U T) (ρ : ForgetRates) (x : Trial S O U T)
    (K : S → Ω → ℝ) (hK : ∀ s j, 0 ≤ K s j) (ξ : ℕ → Ω → ℝ)
    (ℓ : ℕ → O → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)
    (β : PolicyTemperature) (n : ℕ) (u : U) (s : S) (dest : Outcome → S)
    (hw : ρ.b.val = r.ω) (old : ∀ i, b.b u s (dest i) = c.conc i)
    (observed : ∀ i, x.softTransitionCountUpTo K hK ξ β n u s (dest i) =
      if i = k then 1 else 0) (i : Outcome) :
    (b.learnForgetting ρ x r.η (by exact_mod_cast r.learn) K hK ξ ℓ hℓ β n).b u s (dest i) =
      ((add r c k).conc i : ℝ) := by
  rw [Concentrations.learnForgetting_b,hw,old,observed,transition]

end Transition

section Saved
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A batch is one reply. Use the omissions saved by recordFit from
LifecycleClick.missing, at judgment time. A definite negative gives
no fit in this reply. A positive with nothing owed in its THEN also
supplies no usable fit. Rejections, silence and couldNotSay supply none. -/
def reading (row : String) (owed : Finset V) : EntryOn V → Option Outcome
  | .noneFits id .. => if id = row then some .noneFits else none
  | .fitted f .fits (some missed) =>
    if f.cited.row = row ∧ f.positive then
      if missed = ∅ then some .full
      else if owed ⊆ missed then some .noneFits else some .part
    else none
  | .fitted f .doesNot _ => if f.cited.row = row then some .noneFits else none
  | _ => none

def batch (answers : List (Option Outcome)) : Option Outcome :=
  if some .full ∈ answers then some .full
  else if some .part ∈ answers then some .part
  else if some .noneFits ∈ answers then some .noneFits
  else none

/-- Only the suffix added by this move is read. A split question also
writes noneFits, so a trail alone cannot identify the request. -/
def reply (before after : SavedOn V) (a : Action) : Option Outcome :=
  match a with
  | .fitRow i =>
    let owed := before.mission.wantOf i \ LifecycleClick.finish before
    batch ((after.trail.drop before.trail.length).map (reading i owed))
  | _ => none

theorem noSplit (s t : SavedOn V) (i : String) : reply s t (.askSplit i) = none := rfl
theorem comparison (s : SavedOn V) (p : LifecyclePatternInput.FittedPattern V) (q : String)
    (h : (LifecycleClick.note p q).positive) :
    reading p.rowId (s.mission.wantOf p.rowId \ LifecycleClick.finish s)
      (.fitted (LifecycleClick.note p q) .fits (some (LifecycleClick.missing s p.rowId p))) =
    if LifecycleClick.missing s p.rowId p = ∅ then some .full
    else if (s.mission.wantOf p.rowId \ LifecycleClick.finish s) ⊆
      LifecycleClick.missing s p.rowId p then some .noneFits else some .part := by
  have row : (LifecycleClick.note p q).cited.row = p.rowId := rfl
  simp only [reading,row]
  exact if_pos ⟨trivial,h⟩

end Saved

structure Receipt where
  id : String × ℕ
  answer : Option Outcome

structure Table where
  counts : Counts
  seen : Finset (String × ℕ)

def initial : Table := ⟨seed,∅⟩

def update (r : Rates) (t : Table) (a : Receipt) : Table :=
  if a.id ∈ t.seen then t else
    ⟨a.answer.elim t.counts (add r t.counts), insert a.id t.seen⟩

def fromMove {V : Type} [Fintype V] [DecidableEq V]
    (id : String × ℕ) (before after : SavedOn V) (a : Action) : Receipt :=
  ⟨id,reply before after a⟩

theorem batchOnce (r : Rates) (t : Table) (id : String × ℕ) (fresh : id ∉ t.seen)
    (xs : List (Option Outcome)) (h : some .full ∈ xs) :
    (update r t ⟨id,batch xs⟩).counts = add r t.counts .full := by
  simp [update,fresh,batch,h]

theorem silent (r : Rates) (t : Table) (a : Receipt) (h : a.answer = none) :
    (update r t a).counts = t.counts := by simp [update,h]; split <;> rfl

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
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Only full cover forecasts the wanted facts. Partial cover can
provide a candidate for a split, but receives no credit here. -/
def requestChance (s : SavedOn V) (i : String) (cover : ℝ) :=
  chance cover (SituatedHandOver.bound (LifecycleClick.typingBelief s i)) (1/2)

theorem today (s : SavedOn V) (i : String) :
    requestChance s i 1 = SituatedHandOver.requestChance s i := rfl

theorem requestBounds (s : SavedOn V) (i : String) (c : Counts) :
    0 ≤ requestChance s i (law c .full) ∧ requestChance s i (law c .full) ≤ 1 := by
  have h := SituatedHandOver.requestBounds s i
  have lo : (0:ℝ) ≤ law c .full := by exact_mod_cast (inside c .full).1.le
  have hi : (law c .full : ℝ) ≤ 1 := by exact_mod_cast (inside c .full).2.le
  have eq : requestChance s i (law c .full) =
      (law c .full : ℝ) * SituatedHandOver.requestChance s i := by
    unfold requestChance SituatedHandOver.requestChance chance
    ring
  rw [eq]
  exact ⟨mul_nonneg lo h.1,mul_le_one₀ hi h.1 h.2⟩

open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry owner yields)
variable (v : LifecycleClick.ViewOn V) (fits : Catalogue V) (s : SavedOn V) (rs : Finset String)

def chanceOf (c : Counts) : Entry fits rs → ℝ :=
  Sum.elim (fun i => SituatedHandOver.requestChance s (fits.get i).1.rowId)
    (fun i => requestChance s i.val (law c .full))

theorem bounds (c : Counts) (i : Entry fits rs) :
    0 ≤ chanceOf fits s rs c i ∧ chanceOf fits s rs c i ≤ 1 := by
  cases i with
  | inl i => exact SituatedHandOver.requestBounds s (fits.get i).1.rowId
  | inr i => exact requestBounds s i.val c

def prediction (c : Counts) := SituatedHandOver.predict (SituatedHandOver.attempts v s)
  s.mission.wantOf (SituatedHandOver.rate s) (yields fits s rs) (chanceOf fits s rs c)
  (SituatedHandOver.rateBounds s) (bounds fits s rs c)
  (SituatedHandOver.context s (owner fits rs))

theorem unchangedFit (c : Counts) (i : SituatedMissionTrial.I fits) :
    chanceOf fits s rs c (.inl i) = SituatedFitRow.chanceOf fits s rs (.inl i) := rfl

end Plan

namespace Example
open SituatedTypingChoice.Forecast (score riskAt riskPair grade)
open DarkTower.AIF.CascadeBuild (factWeight factBase)

def partials (n : ℕ) : List Receipt :=
  (List.range n).map fun i => ⟨("request",i),some .part⟩
def after (n : ℕ) := carry settings.2.2 initial (partials n)

theorem history (n : ℕ) :
    (after n).counts.conc .full = 9 ∧ total (after n).counts = 10 + n ∧
    ∀ j, ("request",j) ∈ (after n).seen ↔ j < n := by
  induction n with
  | zero =>
    simp only [after,partials,List.range_zero,List.map_nil,carry,List.foldl_nil,initial,startLaw.1,Nat.cast_zero,add_zero]
    norm_num [seed,settings]
  | succ n ih =>
    have fresh := mt (ih.2.2 n).mp (lt_irrefl n)
    have next : after (n+1) = update settings.2.2 (after n) ⟨("request",n),some .part⟩ := by
      simp [after,partials,List.range_succ,carry]
    rw [next]
    simp only [update,if_neg fresh,Option.elim_some,totalAfter]
    refine ⟨?_,?_,?_⟩
    · norm_num [add,settings,ih.1]
      simp
    · norm_num [settings,ih.2.1]
      ring
    · intro j
      simp [ih.2.2]
      omega

theorem readAfter (n : ℕ) : law (after n).counts .full = 9 / (10+n) := by
  rw [law,(history n).1,(history n).2.1]

def discount : Rates := {settings.2.2 with ω := 1/2, keep := by norm_num, limit := by norm_num}
theorem forgetting :
    law (carry discount initial (partials 1)).counts .full = 3/4 ∧
    law (carry discount initial (partials 2)).counts .full = 9/16 ∧
    law (after 1).counts .full = 9/11 := by
  rw [readAfter, show partials 2 = [⟨("request",0),some .part⟩,⟨("request",1),some .part⟩] from rfl]
  norm_num [carry,partials,update,law,total,sumThree,initial,add,discount,settings,seed]
  simp
  norm_num

/-- One named fit yields one wanted fact. A request on the other row
would give two. Both rows are fresh and no facts are held. These are
the plan's one-addition scores, with the same offset for both moves. -/
def w : Finset (Fin 3) := {0,1,2}
def ask : Finset (Fin 3) := {0,1}
def named : Finset (Fin 3) := {2}
open SituatedFitRow.Example (view mixed)
open LifecycleFirstFit.Example (other alt two)
open LifecycleStart (row)

def mission : SavedOn (Fin 3) :=
  {mixed with mission := {mixed.mission with wantOf := fun i => if i = "initial" then named else ask}}

theorem offers :
    Action.fitRow "other" ∈ LifecycleClick.actions view mission ∧
    Action.typeHole "initial" (LifecycleClick.key alt) ∈ LifecycleClick.actions view mission := by
  have namedFit : LifecycleClick.fitsInHand view mission (row LifecycleFirstFit.Example.input) =
      [LifecycleClick.key alt] := by
    unfold LifecycleClick.fitsInHand
    rw [show mission.trail = [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅)] from rfl]
    simp only [List.filterMap_cons,List.filterMap_nil]
    rw [if_pos]
    · rfl
    have e := SituatedFitRow.Example.mixedEligible
    refine ⟨alt,rfl,⟨rfl,rfl,by simp [view,LifecycleClick.key]⟩,by simp [LifecycleClick.refused,mission,mixed],?_⟩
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
  exact ⟨1,fun _ => rfl⟩

theorem choices (n : ℕ) :
    requestChance mission "other" (law (after n).counts .full) = 9/(4*(10+n)) ∧
    SituatedHandOver.requestChance mission "initial" = 1/4 := by
  rw [readAfter]
  norm_num [requestChance,SituatedHandOver.requestChance,chance,adequateValue,passing,
    SituatedHandOver.bound,LifecycleClick.typingBelief,mission,mixed,LifecycleFirstStep.Defaults.provisional]
  field_simp
  ring

theorem answers :
    batch [some .part, none, some .full, some .part] = some .full ∧
    batch [none, some .part, some .noneFits] = some .part ∧
    batch [none,none] = none := by decide

theorem fromPlan (n : ℕ) (u : Finset (Fin 3)) (z : Finset (Fin 3))
    (p : DarkTower.AIF.CascadeBuild.Partial Unit Empty) (h : p.phase = .justHanded)
    (one : p.squares = {()}) :
    let q := fun _ : Unit => requestChance mission "other" (law (after n).counts .full)
    (SituatedHandOver.predict ∅ mission.mission.wantOf (SituatedHandOver.rate mission)
      (fun _ => u) q (SituatedHandOver.rateBounds mission)
      (fun _ => requestBounds mission "other" (after n).counts)).mass p ∅ z =
    SituatedTypingChoice.Forecast.mix ((law (after n).counts .full : ℝ)/4) ∅ u z := by
  dsimp only
  simp only [SituatedHandOver.predict,if_pos h,SituatedHandOver.units,one,Finset.image_empty,
    Finset.image_singleton,Finset.empty_union,SituatedHandOver.one,Sum.elim_inr]
  have e : requestChance mission "other" (law (after n).counts .full) =
      (law (after n).counts .full : ℝ)/4 := by
    norm_num [requestChance,chance,adequateValue,passing,SituatedHandOver.bound,
      LifecycleClick.typingBelief,mission,mixed,LifecycleFirstStep.Defaults.provisional]
    ring
  rw [e]

def choiceScore (base fit : ℝ) (u : Finset (Fin 3)) := score base w ∅ u fit (1/2) (1/2)

theorem readScore (base fit : ℝ) (u : Finset (Fin 3)) (ne : u ≠ ∅) :
    choiceScore base fit u = base + ((1-fit/4) * Real.log (1-fit/4) +
      (fit/4) * Real.log ((fit/4) / grade w u)) := by
  unfold choiceScore score
  rw [riskPair _ _ _ _ (by simpa using ne)]
  rw [show chance fit (1/2) (1/2) = fit/4 by norm_num [chance,adequateValue,passing]; ring]
  norm_num [SituatedTypingChoice.Forecast.grade,factWeight]

def risk (q g : ℝ) := (1-q) * Real.log (1-q) + q * Real.log (q/g)

theorem requestScore (base : ℝ) (n : ℕ) :
    choiceScore base (law (after n).counts .full) ask = base + risk (9/(4*(10+n))) 9 := by
  rw [readScore _ _ _ (by decide),readAfter]
  push_cast
  rw [show (9 / (10+(n:ℝ)))/4 = 9/(4*(10+n)) by field_simp]
  norm_num [w,ask,SituatedTypingChoice.Forecast.grade,factWeight,factBase,risk,show w ∩ ask = ask by decide]

theorem namedScore (base : ℝ) :
    choiceScore base 1 named = base + risk (1/4) 3 := by
  rw [readScore _ _ _ (by decide)]
  norm_num [w,named,SituatedTypingChoice.Forecast.grade,factWeight,factBase,risk,show w ∩ named = named by decide]

/-- Multiply by the denominator before comparing the two log sums. -/
theorem scaled (d : ℕ) (h : 9 < d) :
    (d:ℝ) * risk (9/d) 9 =
      Real.log (((d-9:ℕ):ℝ) / d ^ (1:ℕ)) * (d-9:ℕ) + Real.log (1/d) * 9 := by
  have hd : (9:ℝ) < d := by exact_mod_cast h
  have nz : (d:ℝ) ≠ 0 := by linarith
  rw [Nat.cast_sub h.le]
  unfold risk
  rw [pow_one, show 1 - 9/(d:ℝ) = ((d:ℝ)-9)/d by field_simp,
    show (9/(d:ℝ))/9 = 1/d by ring]
  push_cast
  field_simp

def askProduct (d : ℕ) : ℝ :=
  (((d-9:ℕ):ℝ) / d) ^ (d-9) * (1/(d:ℝ))^9
def fitProduct (d : ℕ) : ℝ := ((3:ℝ)/4)^ (3*(d/4)) * (1/12:ℝ)^(d/4)

theorem compareScores (m : ℕ) (h : 9 < 4*m) :
    (4*(m:ℝ)) * (risk (9/(4*m)) 9 - risk (1/4) 3) =
      Real.log (askProduct (4*m)) - Real.log (fitProduct (4*m)) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have dn : 0 < (4*m-9:ℕ) := by omega
  have hd : (9:ℝ) < 4*m := by exact_mod_cast h
  have a := scaled (4*m) h
  push_cast at a
  rw [mul_sub,a]
  unfold askProduct fitProduct
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  push_cast
  norm_num [risk]
  ring

theorem before (base : ℝ) (n : ℕ) (h : n < 4) :
    choiceScore base (law (after n).counts .full) ask < choiceScore base 1 named := by
  rw [requestScore,namedScore,add_lt_add_iff_left,← sub_neg]
  have pos : 0 < 4*((10+n:ℕ):ℝ) := by positivity
  apply Left.neg_of_mul_neg_right (a := 4*((10+n:ℕ):ℝ)) _ pos.le
  have eq := compareScores (10+n) (by omega)
  push_cast at eq
  push_cast
  rw [eq,sub_neg]
  apply Real.log_lt_log
  · unfold askProduct
    have : 0 < 4*(10+n)-9 := by omega
    positivity
  · interval_cases n <;> norm_num [askProduct,fitProduct]

theorem fourth (base : ℝ) :
    choiceScore base 1 named < choiceScore base (law (after 4).counts .full) ask := by
  rw [requestScore,namedScore,add_lt_add_iff_left,← sub_pos]
  apply pos_of_mul_pos_right (a := (4:ℝ)*14) _ (by norm_num)
  have eq := compareScores 14 (by decide)
  norm_num at eq
  rw [show (4:ℝ)*14 = 56 by norm_num, show (4:ℝ)*(10+(4:ℕ)) = 56 by norm_num]
  rw [eq,sub_pos]
  apply Real.log_lt_log <;> norm_num [askProduct,fitProduct]

theorem riskOrder (x y : ℝ) (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/4) :
    risk y 9 ≤ risk x 9 := by
  have yp : 0 < y := hx.trans_le h
  have xp : 0 < 1-x := by linarith
  have yp' : 0 < 1-y := by linarith
  have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos yp hx)) hx.le
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos yp' xp)) xp.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne',Real.log_div yp.ne' hx.ne'] at a
  rw [mul_sub,mul_div_cancel₀ _ xp.ne',Real.log_div yp'.ne' xp.ne'] at b
  have c := Real.log_le_log (div_pos yp (by norm_num : (0:ℝ) < 9))
    (show y/9 ≤ 1-y by linarith)
  have d := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr h)
  rw [Real.log_div yp.ne' (by norm_num : (9:ℝ) ≠ 0)] at d
  unfold risk
  rw [Real.log_div hx.ne' (by norm_num),Real.log_div yp.ne' (by norm_num)]
  linarith

theorem later (base : ℝ) (n : ℕ) (h : 4 ≤ n) :
    choiceScore base 1 named < choiceScore base (law (after n).counts .full) ask := by
  have e := fourth base
  rw [requestScore] at e
  rw [requestScore]
  apply e.trans_le
  apply add_le_add_right
  apply riskOrder
  · positivity
  · have hn : (4:ℝ) ≤ n := by exact_mod_cast h
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    push_cast
    linarith
  · norm_num

/-- This comparison is for an idle hand-over, with no typed rows.
The step reading the typing verdict supplies a strict gain even at
zero chance of finishing. -/
theorem alwaysWork (base p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    choiceScore (base + SituatedTypingChoice.entropy - Real.log 2) p ask < base := by
  rw [readScore _ _ _ (by decide)]
  norm_num [SituatedTypingChoice.Forecast.grade,factWeight,factBase,w,ask]
  have a := Real.log_nonpos (show 0 ≤ 1-p/4 by linarith) (by linarith)
  have b := Real.log_nonpos (show 0 ≤ p/4/9 by linarith) (by linarith)
  have c := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-p/4 by linarith) a
  have d := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p/4 by linarith) b
  have g : Real.log (1/10) = -(3 * Real.log 2 + Real.log (5/4)) := by
    rw [one_div,Real.log_inv,show (10:ℝ) = 2^3 * (5/4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  unfold SituatedTypingChoice.entropy
  rw [g]
  have i := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  have j := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/(9/10))
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at j
  linarith [Real.log_two_gt_d9]

end Example
end
end DarkTower.WarMachine.LifecycleRequestTable
