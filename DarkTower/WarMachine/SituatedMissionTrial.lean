import DarkTower.WarMachine.LifecycleClick

/-!
# The situated typing trial for a saved mission

This completes `SituatedTypingChoice.extend`, `Forecast.model3`,
`Forecast.trial3` and `LifecycleFirstFit.good` at the click's view.
Each click starts a fresh build from the facts now held. The caller
supplies the end prediction.
The caller supplies the judged fits in hand as a separate catalogue.
With none in hand the plan can only hand over.
A library entry is not a fit.

Item 57 uses the click’s comparison for each named typing. The settings are provisional. The fit and adequacy bits are independent
within and across entries. Two patterns for one row are never built
together anyway. As in model3 the fit reader reports fits for either bit.
-/
namespace DarkTower.WarMachine.SituatedMissionTrial
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyPrecision PolicyRollout
open LifecycleClick (ViewOn SavedOn finish judgments)
open LifecycleFirstFit (Catalogue Index EligibleIndex NoEligibleIndex good)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleHole (TypingVerdict)
open LifecycleHoleRows (Row)
open SituatedTypingChoice (S O Bits extend preference preferenceSum)
open scoped Classical
noncomputable section

local instance : Fintype TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V)

abbrev I := Index fits
abbrev Plan (T : ℕ) := Policy (Move (I fits) Empty) T
abbrev State := S V (I fits) Empty
abbrev Outcome := O V (I fits) Empty

def wanted := (s.mission.rows.filter fun r => r.scope = .inScope).toFinset.biUnion
  fun r => s.mission.wantOf r.hole.id

theorem wants (v : V) : v ∈ wanted s ↔
    ∃ r ∈ s.mission.rows, r.scope = .inScope ∧ v ∈ s.mission.wantOf r.hole.id := by
  simp [wanted, and_assoc]

abbrev eligible := EligibleIndex c.text s.mission (judgments s.trail) fits
/-- Item 57. A named typing with omissions will be refused even if the answer
says adequate. Compare the same outstanding facts as the click. -/
def credit (s : SavedOn V) (p : LifecyclePatternInput.FittedPattern V) :=
  if LifecycleClick.missing s p.rowId p = ∅ then p.square.thenYields else ∅

theorem refused (p : LifecyclePatternInput.FittedPattern V)
    (h : (LifecycleClick.missing s p.rowId p).Nonempty) :
    credit s p = ∅ ∧ LifecycleClick.typingRead .adequate (LifecycleClick.missing s p.rowId p) =
      (.inadequate,true) := by
  simp [credit,LifecycleClick.typingRead,h.ne_empty]

theorem full (p : LifecyclePatternInput.FittedPattern V) (h : LifecycleClick.missing s p.rowId p = ∅) :
    credit s p = p.square.thenYields := if_pos h

def allowed (sq : Finset (I fits)) (_ : Finset Empty) :=
  (∀ i ∈ sq, ∃ t, eligible c fits s i t) ∧
  ∀ i ∈ sq, ∀ j ∈ sq, (fits.get i).1.rowId = (fits.get j).1.rowId ∨
    credit s (fits.get i).1 = credit s (fits.get j).1 → i = j

theorem fullMenu (all : ∀ i : I fits, LifecycleClick.missing s (fits.get i).1.rowId (fits.get i).1 = ∅) :
    allowed c fits s = good c.text s.mission (judgments s.trail) fits (J := Empty) := by
  funext sq j
  simp only [allowed,good,credit,all,if_true,eligible]

def initial : Outcome fits := (((finish s,start),none,none),none)

namespace Provisional
variable {A : Type} [Fintype A] [DecidableEq A]

def reader : Readers A Empty Unit (Bits A) where
  reader _ _ := SituatedPlanSeparation.readers.reader () true
  reader_nonneg _ _ := SituatedPlanSeparation.readers.reader_nonneg () true
  reader_sum _ _ := SituatedPlanSeparation.readers.reader_sum () true
  ran _ _ _ _ := 1
  ran_nonneg _ _ _ _ := zero_le_one
  ran_sum _ _ _ := by simp
  review _ _ _ := SituatedPlanSeparation.readers.review ∅ ∅ SituatedPlanSeparation.hidden
  review_nonneg _ _ _ := SituatedPlanSeparation.readers.review_nonneg ∅ ∅ _
  review_sum _ _ _ := SituatedPlanSeparation.readers.review_sum ∅ ∅ _

def hidden (_ : Hidden A (Bits A)) : ℝ := 1 / Fintype.card (Hidden A (Bits A))

/-- The uniform law is the product of the two bit laws at each entry. -/
theorem independent (h : Hidden A (Bits A)) : hidden h =
    ∏ i : A, (if h.1 i then 1/2 else 1 - 1/2) *
      (if h.2 i then (provisional.adequacy : ℝ) else 1 - provisional.adequacy) := by
  have a : (provisional.adequacy : ℝ) = 1/2 := by norm_num [provisional]
  have b : (1:ℝ) - 1/2 = 1/2 := by norm_num
  simp only [a,b,ite_self,Finset.prod_const,Finset.card_univ,hidden,Hidden,Bits,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_pow,div_pow,one_pow,one_div_mul_one_div]

theorem total : ∑ h : Hidden A (Bits A), hidden h = 1 := by
  have pos : 0 < (Fintype.card (Hidden A (Bits A)) : ℝ) := by positivity
  simp only [hidden,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_one_div,div_self pos.ne']

def habit (T : ℕ) : Habit (Plan fits T) := buildHabit (allowed c fits s) (Habit.uniform _)
def pref : Preference (Outcome fits) := preference (wanted s)
def temperature : PolicyTemperature := ⟨1,by norm_num⟩
end Provisional

open Provisional (reader habit pref temperature total)

variable (Q : EndPrediction V (I fits) Empty) {T : ℕ} (ht : 2 ≤ T)

def model : ForwardModel (State fits) (Outcome fits) (Move (I fits) Empty) :=
  let m := extend reader (finish s) Provisional.hidden
    (fun _ => by unfold Provisional.hidden; positivity) total
  { m with B := situatedBuildKernel Q
           B_nonneg := situatedBuildKernel_nonneg _
           B_rowsum := situatedBuildKernel_rowsum _ }

def trial (horizon : 2 ≤ T) : Trial (State fits) (Outcome fits) (Move (I fits) Empty) T where
  gen := ⟨model fits s Q,pref fits s,habit c fits s T⟩
  betaPrior := temperature
  horizon_pos := lt_of_lt_of_le (by decide : 0 < 2) horizon

theorem lawful : (∑ z, (trial c fits s Q ht).gen.model.q₀ z) = 1 ∧
    (∀ z, ∑ o, (trial c fits s Q ht).gen.model.A z o = 1) ∧
    (∀ u z, ∑ y, (trial c fits s Q ht).gen.model.B u z y = 1) ∧
    (trial c fits s Q ht).gen.C.IsCanonical :=
  ⟨(model fits s Q).q₀_sum,(model fits s Q).A_colsum,(model fits s Q).B_rowsum,
    preferenceSum (wanted s)⟩

theorem startsAt (z : State fits) (h : 0 < (model fits s Q).q₀ z) :
    z.1 = finish s ∧ z.2.1 = finish s ∧ z.2.2.1 = start := by
  change 0 < (if z.1 = finish s ∧ z.2.2.1 = start then
    SituatedTypingChoice.stay.mass start (finish s) z.2.1 * Provisional.hidden z.2.2.2 else 0) at h
  split_ifs at h with e
  · have same : z.2.1 = finish s := by
      by_contra ne
      simp [SituatedTypingChoice.stay,ne] at h
    exact ⟨e.1,same,e.2⟩
  · exact (lt_irrefl 0 h).elim

theorem firstReading :
    ExactBeliefTrajectory.observationProbability (model fits s Q).A noTransition
      (initial fits s) (model fits s Q).q₀ = 1 := by
  rw [ExactBeliefTrajectory.observationProbability,predictedState_noTransition]
  have law (z : State fits) :
      (model fits s Q).A z (initial fits s) * (model fits s Q).q₀ z = (model fits s Q).q₀ z := by
    by_cases h : 0 < (model fits s Q).q₀ z
    · obtain ⟨hs,_,hp⟩ := startsAt fits s Q z h
      have read : (model fits s Q).A z (initial fits s) = 1 := by
        simp [model,extend,SituatedTypingChoice.likelihood,Readers.situatedOpenA,Readers.fitA,
          Readers.reviewA,initial,SituatedTypingChoice.adequacy,start,noneDueMass,
          SituatedBuildState.start,SituatedBuildState.build,hs,hp]
      rw [read,one_mul]
    · rw [le_antisymm (not_lt.mp h) ((model fits s Q).q₀_nonneg z),mul_zero]
  simp_rw [law]
  exact (model fits s Q).q₀_sum

theorem turnZero (o : ℕ → Outcome fits) (obs : o 0 = initial fits s) (π : Plan fits T) :
    (trial c fits s Q ht).freeEnergy o π 0 = 0 := by
  cases e : (trial c fits s Q ht).beliefUnder o π 0 with
  | none =>
    rw [Trial.beliefUnder,obs,bayesUpdate_eq_none_iff] at e
    exact (one_ne_zero ((firstReading fits s Q).symm.trans e)).elim
  | some b =>
    rw [Trial.freeEnergy,Trial.stepFreeEnergy_zero _ _ _ e,obs]
    change (↑(-Real.log (ExactBeliefTrajectory.observationProbability (model fits s Q).A
      noTransition (initial fits s) (model fits s Q).q₀)) : EReal) = 0
    rw [firstReading]; simp

theorem supported (π : Plan fits T) :
    0 < (trial c fits s Q ht).gen.E.weight π ↔ Allowable (allowed c fits s) π := by
  change 0 < (habit c fits s T).weight π ↔ _
  by_cases ok : Allowable (allowed c fits s) π <;> simp [habit,buildHabit,Habit.uniform,ok]

/-- Every square added in a tidy build is still present when it hands over. -/
private theorem retained {A : Type} [DecidableEq A] (l : List (Move A Empty))
    (p : Partial A Empty) (h : Tidy l p) :
    p.squares ⊆ (run l p).squares ∧ ∀ i, Move.addSquare i ∈ l → i ∈ (run l p).squares := by
  induction l generalizing p with
  | nil => simp [run]
  | cons m l ih =>
    rw [run_cons]
    obtain ⟨stepOK,rest⟩ := h
    obtain ⟨hs,hi⟩ := ih _ rest
    refine ⟨Finset.Subset.trans ?_ hs, fun i e => ?_⟩
    · cases m with
      | addSquare j => rw [step_addSquare stepOK.1]; exact Finset.subset_insert _ _
      | addJoining j => exact j.elim
      | handOver => cases hp : p.phase <;> simp [step,hp]
    · rcases List.mem_cons.mp e with rfl|e
      · apply hs; rw [step_addSquare stepOK.1]; simp
      · exact hi i e

theorem square (π : Plan fits T) (h : 0 < (trial c fits s Q ht).gen.E.weight π)
    (k : Fin T) (i : I fits) (move : π k = .addSquare i) :
    ∃! r, eligible c fits s i r := by
  have ok := (supported c fits s Q ht π).mp h
  have kept := (retained _ _ ok.2.1).2 i (List.mem_ofFn.mpr ⟨k,move⟩)
  obtain ⟨r,e⟩ := ok.2.2.1 i kept
  exact ⟨r,e,fun t f => e.unique t f.listed (f.fit.2.2.1.2.1.trans e.fit.2.2.1.2.1.symm)⟩

abbrev hand (T : ℕ) : Plan fits T := fun _ => .handOver

theorem handAllowed (horizon : 2 ≤ T) : Allowable (allowed c fits s) (hand fits T) := by
  obtain ⟨n,rfl⟩ : ∃ n, T = n + 2 := ⟨T-2,by omega⟩
  let p := step (.handOver : Move (I fits) Empty) start
  have h := run_of_not_building (List.replicate (n+1) .handOver) p (by simp [p,step,start])
  have eq : stateOf (hand fits (n+2)) = run (List.replicate (n+1) .handOver) p := by
    rw [stateOf,List.ofFn_succ,run_cons,List.ofFn_const]
  refine ⟨by rw [HandsOver,eq]; exact h.2.2,?_,?_⟩
  · rw [List.ofFn_const]
    exact tidy_replicate_handOver _ _
  · rw [built,eq,h.1]
    simp [p,step,start,allowed]

theorem handOnly (none : NoEligibleIndex c.text s.mission (judgments s.trail) fits)
    (π : Plan fits T) : 0 < (trial c fits s Q ht).gen.E.weight π ↔ π = hand fits T := by
  constructor
  · intro h
    funext k
    cases e : π k with
    | handOver => rfl
    | addJoining j => exact j.elim
    | addSquare i =>
      obtain ⟨r,ok,_⟩ := square c fits s Q ht π h k i e
      exact (none i r ok).elim
  · rintro rfl
    exact (supported c fits s Q ht _).mpr (handAllowed c fits s ht)

theorem emptyCatalogue (empty : fits = []) (π : Plan fits T) :
    0 < (trial c fits s Q ht).gen.E.weight π ↔ π = hand fits T := by
  apply handOnly c fits s Q ht
  intro i
  exact (Nat.not_lt_zero i.val (by simpa [empty] using i.isLt)).elim

theorem noOpenRow (closed : ∀ r ∈ s.mission.rows,
    r.hole.typing ≠ .untyped ∨ LifecycleClick.settled s r) (π : Plan fits T) :
    0 < (trial c fits s Q ht).gen.E.weight π ↔ π = hand fits T := by
  apply handOnly c fits s Q ht
  intro i r e
  rcases closed r e.listed with typed|filled|held
  · exact typed e.untyped
  · exact e.fit.2.1 (LifecyclePlanBoundary.creditFilled _ _ filled)
  · exact e.fit.2.2.2.2.1 held.2

namespace Example
open LifecycleFirstFit.Example (text two input other alt ctx0 mission)
open SituatedTypingChoice.Forecast (cat Id trial3 model3)
open LifecycleHoleContext (Filled held)

def view : ViewOn (Fin 3) := ⟨text,input.text.contentHash,[]⟩
def saved : SavedOn (Fin 3) := ⟨two,[],[],none⟩

theorem agrees (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) :
    trial view cat saved (SituatedTypingChoice.Forecast.Q q h) (by decide : 2 ≤ 3) = trial3 q h := by
  have startEq : finish saved = ∅ := by
    ext x
    simp [finish,saved,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,two,ctx0,mission,other,LifecycleStart.row,Filled]
  have wantedEq : wanted saved = SituatedTypingChoice.wanted := by
    simp [wanted,saved,two,other,LifecycleStart.row,SituatedTypingChoice.wanted]
  have same : allowed view cat saved = good text two [] cat (J := Empty) := by
    funext sq j
    unfold allowed good
    have row : ∀ i : I cat, (cat.get i).1.rowId = "initial" := by intro i; fin_cases i <;> rfl
    simp only [row,true_or,eligible]
    rfl
  simp only [trial,trial3,model,model3,pref,wantedEq,startEq,habit,same]
  rfl

def one : Catalogue (Fin 3) := [(alt,.fits)]
def partialMission : SavedOn (Fin 3) :=
  ⟨{ two with stated := ⟨{1},fun _ _ => "Jobs clash."⟩ },[],[],none⟩

theorem partialStart : initial one partialMission = ((({1},start),none,none),none) ∧
    wanted partialMission = {0,1} ∧
    eligible view one partialMission ⟨0,by decide⟩ (LifecycleStart.row input) := by
  have startEq : finish partialMission = {1} := by
    ext x
    simp [finish,partialMission,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,two,other,LifecycleStart.row,Filled]
  have e := SituatedTypingChoice.Forecast.eligible.2
  refine ⟨by rw [initial,startEq],by simp [wanted,partialMission,two,other,LifecycleStart.row],
    ⟨e.listed,e.unique,e.untyped,?_,e.work,?_,e.fresh,e.distinct⟩⟩
  · exact ⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,e.fit.2.2.2.1,
      by change ¬ ({0} : Finset (Fin 3)) ⊆ finish partialMission; rw [startEq]; decide,e.fit.2.2.2.2.2⟩
  · change ¬ ({2} : Finset (Fin 3)) ⊆ finish partialMission
    rw [startEq]; decide
end Example

end
end DarkTower.WarMachine.SituatedMissionTrial
