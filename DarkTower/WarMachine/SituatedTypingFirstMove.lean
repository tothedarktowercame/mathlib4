import DarkTower.WarMachine.SituatedTypingChoice

/-!
# The first move of the three-step typing trial

This completes `SituatedTypingChoice.Forecast.trial3` on its two-pattern
example. The two additions have different scores. The first turn selects
the addition with the greater posterior mass, at the settled temperature.

The click now receives the catalogue before choice. Connecting the click
to the plan's choice is the rest of entry 13.
-/
namespace DarkTower.WarMachine.SituatedTypingFirstMove
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyPrecision
open LifecycleHole
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (good EligibleIndex allowable)
open LifecycleFirstFit.Example (text two i0)
open SituatedTypingChoice (entropy settled stay adequacy)
open SituatedTypingChoice.Forecast
open scoped Classical
noncomputable section

local instance : Fintype TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

abbrev q := chance 1 provisional.adequacy (1/2)
theorem bounds : 0 ≤ q ∧ q ≤ 1 := by unfold q; rw [fresh]; norm_num
abbrev target := trial3 q bounds
abbrev goodBuild := good text two [] cat (J := Empty)

theorem policyCount : Fintype.card Plan = 27 := by decide +kernel

theorem handAllowed : CascadeBuild.Allowable goodBuild hand := by
  simp [CascadeBuild.Allowable,HandsOver,Tidy,Fresh,hand,stateOf,run,step,start,built,goodBuild,good]

/-- A tidy build cannot repeat an index. Both indices name the same row. -/
theorem support (π : Plan) :
    CascadeBuild.Allowable goodBuild π ↔ π = hand ∨ π = add a ∨ π = add b := by
  constructor
  · intro h
    have same : ∀ i j, i ∈ (built π).1 → j ∈ (built π).1 → i = j := by
      intro i j hi hj
      apply h.2.2.2 i hi j hj
      left
      fin_cases i <;> fin_cases j <;> rfl
    have handed := h.1
    have tidy := h.2.1
    simp only [HandsOver,built,stateOf,List.ofFn_succ,List.ofFn_zero,run_cons] at same handed tidy
    have seq : π = ![π 0,π 1,π 2] := by funext i; fin_cases i <;> rfl
    rw [seq]
    cases h0 : π 0 <;> cases h1 : π 1 <;> cases h2 : π 2 <;>
      simp [h0,h1,h2,Tidy,Fresh,step,start,run] at handed tidy same
    all_goals try contradiction
    case addSquare.addSquare.handOver i j =>
      exact (tidy (same j i (Or.inl rfl) (Or.inr rfl))).elim
    case addSquare.handOver.handOver i =>
      fin_cases i
      · right; left; funext u; fin_cases u <;> rfl
      · right; right; funext u; fin_cases u <;> rfl
    case handOver.handOver.handOver => left; funext u; fin_cases u <;> rfl
  · rintro (rfl|rfl|rfl)
    · exact handAllowed
    · exact allowable eligible.1 (by decide)
    · exact allowable eligible.2 (by decide)

theorem allowableCount :
    ((Finset.univ : Finset Plan).filter (CascadeBuild.Allowable goodBuild)).card = 3 := by
  have eq : (Finset.univ : Finset Plan).filter (CascadeBuild.Allowable goodBuild) = {hand,add a,add b} := by
    ext π
    simp [support]
  rw [eq]
  have ha : hand ≠ add a := by intro h; cases congrFun h 0
  have hb : hand ≠ add b := by intro h; cases congrFun h 0
  have ab : add a ≠ add b := by
    intro h
    have e : Move.addSquare a = (Move.addSquare b : M) := congrFun h 0
    exact (by decide : a ≠ b) (Move.addSquare.inj e)
  simp [ha,hb,ab]

theorem beforeHand (o : ℕ → O3) (obs : o 0 = initial) :
    target.expectedFreeEnergy o (add a) 0 < target.expectedFreeEnergy o (add b) 0 ∧
    target.expectedFreeEnergy o (add b) 0 < target.expectedFreeEnergy o hand 0 := by
  refine ⟨trialStrict o obs bounds,?_⟩
  rw [typingG _ _ o obs,handScore _ _ o obs,EReal.coe_lt_coe_iff]
  unfold q
  rw [scores.2,offset,handG]
  have h : entropy < Real.log 2 := by
    have e := SituatedTypingChoice.strict settled (by intro a; unfold settled; split <;> norm_num)
      (by simp [settled]) i0
    have pair := SituatedTypingChoice.scores settled (by intro a; unfold settled; split <;> norm_num)
      (by simp [settled]) i0
    rw [pair.1,pair.2,EReal.coe_lt_coe_iff,Real.log_div (by norm_num) (by norm_num)] at e
    linarith
  linarith [Real.log_nonpos (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 ≤ 1),
    Real.log_nonpos (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1)]

/-- The initial reading has probability one on the support of the initial law. -/
theorem turnZero (o : ℕ → O3) (obs : o 0 = initial) (π : Plan) :
    target.freeEnergy o π 0 = 0 := by
  rw [Trial.freeEnergy,Trial.stepFreeEnergy_zero _ _ _ (initialBelief _ _ o obs π),obs]
  have prob : ExactBeliefTrajectory.observationProbability
      target.gen.model.A noTransition initial target.gen.model.q₀ = 1 := by
    rw [ExactBeliefTrajectory.observationProbability,predictedState_noTransition]
    have law (s : S3) : target.gen.model.A s initial * target.gen.model.q₀ s = target.gen.model.q₀ s := by
      rcases s with ⟨x,y,p,u,v⟩
      change (model3 q bounds).A (x,y,p,u,v) initial * (if x = ∅ ∧ p = start then
        stay.mass start ∅ y * (1/16) else 0) =
        if x = ∅ ∧ p = start then stay.mass start ∅ y * (1/16) else 0
      split
      · rename_i e; obtain ⟨rfl,rfl⟩ := e
        simp [readEarly,initial,adequacy,start,noneDueMass]
      · simp
    simp_rw [law]
    exact target.gen.model.q₀_sum
  rw [prob]; simp

private def weight (o : ℕ → O3) (π : Plan) :=
  extendedPolicyWeight target.betaPrior target.gen.E (fun p => target.freeEnergy o p 0)
    (fun p => target.expectedFreeEnergy o p 0) π

private theorem value (o : ℕ → O3) (obs : o 0 = initial) (π : Plan)
    (hp : CascadeBuild.Allowable goodBuild π) :
    weight o π = EReal.exp (-(target.expectedFreeEnergy o π 0)) := by
  unfold weight extendedPolicyWeight
  dsimp only
  rw [turnZero o obs,show target.gen.E = buildHabit goodBuild (Habit.uniform _) from rfl,
    buildHabit_of_allowable _ _ _ hp]
  simp [Habit.uniform,target,trial3,policyPrecision]

/-- Each first move has just one allowable policy contributing to its mass. -/
private theorem massAt (o : ℕ → O3) (u : M) (p : Plan)
    (hp : CascadeBuild.Allowable goodBuild p) (e : p 0 = u) :
    target.actionMass o target.betaPrior 0 (by decide) u =
      target.policyPosterior o target.betaPrior 0 p := by
  rw [Trial.actionMass,Finset.sum_eq_single p,if_pos (show p ⟨0,by decide⟩ = u from e)]
  · intro r _ ne
    by_cases ok : CascadeBuild.Allowable goodBuild r
    · have d : r 0 ≠ u := by
        intro eq
        rcases (support p).mp hp with rfl|rfl|rfl <;> rcases (support r).mp ok with rfl|rfl|rfl <;>
          simp [hand,add,LifecycleFirstFit.sequence,a,b] at eq e ne <;> grind
      exact if_neg d
    · rw [policyPosterior_of_not_allowable target goodBuild (Habit.uniform _) rfl _ _ _ _ ok]
      simp
  · simp

theorem unique (o : ℕ → O3) (obs : o 0 = initial) (u : M) (ne : u ≠ .addSquare a) :
    target.actionMass o target.betaPrior 0 (by decide) u <
      target.actionMass o target.betaPrior 0 (by decide) (.addSquare a) := by
  have ha := allowable (J := Empty) (T := 3) eligible.1 (by decide)
  have hb := allowable (J := Empty) (T := 3) eligible.2 (by decide)
  have cmp := beforeHand o obs
  have pos : 0 < weight o (add a) := by
    rw [value o obs (add a) ha,typingG _ _ o obs,← EReal.coe_neg,EReal.exp_coe]
    positivity
  have top : ∀ π, weight o π ≠ ⊤ := by
    intro π
    by_cases h : CascadeBuild.Allowable goodBuild π
    · rw [value o obs _ h]
      rcases (support π).mp h with rfl|rfl|rfl
      · rw [handScore _ _ o obs,← EReal.coe_neg,EReal.exp_coe]; simp
      · rw [typingG _ _ o obs,← EReal.coe_neg,EReal.exp_coe]; simp
      · rw [typingG _ _ o obs,← EReal.coe_neg,EReal.exp_coe]; simp
    · unfold weight
      rw [show target.gen.E = buildHabit goodBuild (Habit.uniform _) from rfl,
        extendedPolicyWeight_of_not_allowable _ _ _ _ _ _ h]
      simp
  have norm : (∑ p, weight o p) ≠ 0 :=
    (pos.trans_le (Finset.single_le_sum (f := weight o) (fun _ _ => zero_le) (Finset.mem_univ _))).ne'
  have smaller (p : Plan) (hp : CascadeBuild.Allowable goodBuild p)
      (g : target.expectedFreeEnergy o (add a) 0 < target.expectedFreeEnergy o p 0) :
      target.policyPosterior o target.betaPrior 0 p < target.policyPosterior o target.betaPrior 0 (add a) := by
    change weight o p / (∑ p, weight o p) < weight o (add a) / (∑ p, weight o p)
    apply ENNReal.div_lt_div_right norm (ENNReal.sum_ne_top.mpr (fun k _ => top k))
    rw [value o obs _ hp,value o obs (add a) ha]
    exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr g)
  rw [massAt o (.addSquare a) (add a) ha rfl]
  cases u with
  | addJoining j => exact Empty.elim j
  | handOver =>
    rw [massAt o .handOver hand handAllowed rfl]
    exact smaller _ handAllowed (cmp.1.trans cmp.2)
  | addSquare i =>
    have e : i = b := by fin_cases i <;> first | exact (ne rfl).elim | rfl
    subst i
    rw [massAt o (.addSquare b) (add b) hb rfl]
    exact smaller _ hb cmp.1

theorem chosen (o : ℕ → O3) (obs : o 0 = initial) :
    target.Yields o 0 (by decide) ⟨target.betaPrior,.addSquare a⟩ := by
  constructor
  · have eq : target.policyPosterior o target.betaPrior 0 = target.policyPrior o target.betaPrior 0 := by
      unfold Trial.policyPosterior Trial.policyPrior
      rw [show (fun p => target.freeEnergy o p 0) = fun _ => 0 from funext (turnZero o obs)]
    simp [Trial.PrecisionSettled,Trial.precisionError,eq]
  · intro u
    by_cases h : u = .addSquare a
    · rw [h]
    · exact (unique o obs u h).le

end
end DarkTower.WarMachine.SituatedTypingFirstMove
