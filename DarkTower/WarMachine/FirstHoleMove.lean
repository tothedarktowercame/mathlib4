import DarkTower.WarMachine.FirstMove

/-! # The first move at a hole

At the starting tables the hole comparison is the turn of trialOn.
For the learned comparison we prove the order of the masses of its
scores. That statement uses no joint model for the learned cost columns.
-/

namespace DarkTower.WarMachine.FirstHoleMove
open DarkTower.AIF PolicyPrecision PolicyHorizon
open LifecycleClick (Action ViewOn SavedOn trialOn holeScore scoreOn)
open SituatedNextMove (holeMenu holeTies)
open scoped Classical
noncomputable section

/-- With one policy per action, the positive normalizer is common to the
actions. Uniform habit and a shared finite reading preserve every tie. -/
theorem order {P : Type*} [Fintype P] (G : P → EReal)
    (finite : ∀ p, ∃ g : ℝ, G p = ↑g) (b : PolicyTemperature) (c : ℝ) (p q : P) :
    extendedPolicyPosterior b (Habit.uniform P) (fun _ => ↑c) G q ≤
      extendedPolicyPosterior b (Habit.uniform P) (fun _ => ↑c) G p ↔ G p ≤ G q := by
  let E := Habit.uniform P
  let w := extendedPolicyWeight b E (fun _ => ↑c) G
  have support : FirstMove.HasMass E G := by
    refine ⟨fun i => ?_, ⟨p,one_pos,?_⟩⟩
    · obtain ⟨g,hg⟩ := finite i
      rw [hg]
      exact EReal.coe_ne_bot _
    · obtain ⟨g,hg⟩ := finite p
      rw [hg]
      exact EReal.coe_ne_top _
  have ⟨hn,ht⟩ := FirstMove.normalizer E G support b c
  obtain ⟨gp,hp⟩ := finite p
  obtain ⟨gq,hq⟩ := finite q
  have weight (i : P) (g : ℝ) (h : G i = ↑g) :
      w i = ENNReal.ofReal (Real.exp (-(policyPrecision b * g) - c)) := by
    simp only [w, extendedPolicyWeight, h, ← EReal.coe_mul, ← EReal.coe_neg,
      ← EReal.coe_sub, EReal.exp_coe, E, Habit.uniform, ENNReal.ofReal_one, one_mul]
  change w q / (∑ i, w i) ≤ w p / (∑ i, w i) ↔ G p ≤ G q
  rw [hp,hq,EReal.coe_le_coe_iff]
  have positive := policyPrecision_pos b
  constructor
  · intro hm
    by_contra! h
    apply (not_lt_of_ge hm)
    apply ENNReal.div_lt_div_right hn ht
    rw [weight p gp hp,weight q gq hq]
    apply (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
    exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos positive (sub_pos.mpr h)])
  · intro h
    apply ENNReal.div_le_div_right
    rw [weight p gp hp,weight q gq hq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg positive.le (sub_nonneg.mpr h)]))

/-- The order result needs uniform habit even when both weights are positive. -/
theorem differentHabit :
    let b : PolicyTemperature := ⟨1,one_pos⟩
    let E : Habit Bool := ⟨fun p => if p then 4 else 1, by intro p; cases p <;> norm_num⟩
    let G : Bool → EReal := fun p => if p then ↑(Real.log 2) else 0
    G false < G true ∧
      extendedPolicyPosterior b E (fun _ => 0) G false <
        extendedPolicyPosterior b E (fun _ => 0) G true := by
  dsimp only
  constructor
  · change (↑(0:ℝ) : EReal) < ↑(Real.log 2)
    exact EReal.coe_lt_coe_iff.mpr (Real.log_pos (by norm_num))
  · let b : PolicyTemperature := ⟨1,one_pos⟩
    let E : Habit Bool := ⟨fun p => if p then 4 else 1, by intro p; cases p <;> norm_num⟩
    let G : Bool → EReal := fun p => if p then ↑(Real.log 2) else 0
    let w := extendedPolicyWeight b E (fun _ => 0) G
    have low : w false = 1 := by simp [w, extendedPolicyWeight, E, G]
    have high : w true = 2 := by
      have exp : Real.exp (-Real.log 2) = 1/2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      simp only [w, extendedPolicyWeight, E, G, if_true, sub_zero, b, policyPrecision,
        div_one, EReal.coe_one, one_mul, ← EReal.coe_neg, EReal.exp_coe, exp]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    change w false / (∑ i, w i) < w true / (∑ i, w i)
    simp only [Fintype.sum_bool,low,high]
    exact ENNReal.div_lt_div_right (by norm_num) (by simp) (by norm_num)

section Finite
variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

theorem finiteScore (t : Trial S O U 1) (o : ℕ → O) (p : Policy U 1)
    (seen : (t.beliefUnder o p 0).isSome)
    (preferred : ∀ y, 0 < t.gen.C.mass 1 y) (novelty : t.novelty = fun _ _ => 0) :
    ∃ g : ℝ, t.expectedFreeEnergy o p 0 = ↑g := by
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp seen
  simp only [Trial.expectedFreeEnergy, hs, dif_pos Nat.one_pos, Trial.noveltyFrom,
    Trial.noveltyStep, novelty, mul_zero, Finset.sum_const_zero, EReal.coe_zero, sub_zero,
    DarkTower.AIF.expectedFreeEnergy, horizonEFE_one, stepTerm, stepRisk, Preference.shift,
    Nat.zero_add]
  rw [if_neg (by rintro ⟨y,_,hy⟩; exact (preferred y).ne' hy), ← EReal.coe_add]
  exact ⟨_,rfl⟩
end Finite

section Hole
open LifecycleFirstStep (obs base free)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleTurn LifecycleTurnModel LifecycleTurnEFE

variable {V : Type} [Fintype V] [DecidableEq V] (c : ViewOn V) (s : SavedOn V)

theorem scoreFinite (a : ↥(holeMenu c s)) : ∃ g : ℝ, holeScore s (holeMenu c s) a = ↑g := by
  let t := s.current.getD LifecyclePreferenceTable.startReadout
  have positive (o : SliceObservation) : 0 < t.preference.mass 1 o := by
    unfold LifecyclePreferenceTable.Readout.preference
    split
    · exact LifecycleHoleChoice.prefPos o
    · letI : Nonempty SliceObservation := ⟨(none,.low)⟩
      exact LifecyclePreferenceLearning.positive _ o
  have value (a k : LifecycleCostLearning.Kind) (b : ℚ) (u : SliceAction) :=
    let work := LifecycleCostLearning.forecast t.costs a
    let back := LifecycleCostLearning.forecast t.costs k
    show ∃ g : ℝ, (LifecycleCostLearning.direct work back b t.preference).expectedFreeEnergy
        obs (fun _ => u) 0 = ↑g from by
      apply finiteScore _ _ _ _ positive rfl
      have h := step_zero_belief_eq_initial provisional.instrument work.mass back.mass
        work.nonneg work.sum_one back.nonneg back.sum_one (max 0 (min 1 b))
        (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) t.preference .low
        (LifecycleCostLearning.positive t.costs k .low)
      rw [Trial.beliefUnder_zero _ _ _ attemptPolicy]
      exact Option.isSome_iff_exists.mpr ⟨_,h⟩
  rcases (Finset.mem_filter.mp a.property).2 with stop|⟨i,fill⟩
  · rw [holeScore, stop]
    exact value .stop .stop provisional.adequacy .returnToOperator
  · rw [holeScore, fill]
    exact value .attemptFill .stop (LifecycleClick.prior s (.attemptFill i)) .attempt

def mass (b : PolicyTemperature) (a : ↥(holeMenu c s)) :=
  extendedPolicyPosterior b (Habit.uniform _) (fun _ => 0) (holeScore s (holeMenu c s)) a

theorem leastScore (a : ↥(holeMenu c s)) :
    a.val ∈ holeTies c s ↔ ∀ d, holeScore s (holeMenu c s) a ≤ holeScore s (holeMenu c s) d := by
  constructor
  · intro h
    obtain ⟨d,hd,heq⟩ := Finset.mem_image.mp h
    have same : d = a := Subtype.ext heq
    subst d
    exact (Finset.mem_filter.mp hd).2
  · intro h
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem byScore (b : PolicyTemperature) (a : ↥(holeMenu c s)) :
    a.val ∈ holeTies c s ↔ ∀ d, mass c s b d ≤ mass c s b a :=
  (leastScore c s a).trans (forall_congr' fun d => (order _ (scoreFinite c s) b 0 a d).symm)

theorem firstEvidence (p : Policy ↥(holeMenu c s) 1) :
    (trialOn s (holeMenu c s)).freeEnergy obs p 0 = 0 :=
  free (LifecycleStart.start LifecycleStart.Example.single) (fun _ => LifecycleFirstStep.stop _)

theorem settles (b : PolicyTemperature) :
    let t := trialOn s (holeMenu c s)
    t.policyPosterior obs b 0 = t.policyPrior obs b 0 ∧
      (t.PrecisionSettled obs b 0 ↔ b.beta = t.betaPrior.beta) :=
  FirstMove.first _ obs 0 (fun p => by simpa using firstEvidence c s p) b

theorem fixedTrial (b : PolicyTemperature) (a : ↥(holeMenu c s)) (start : s.current = none) :
    let t := trialOn s (holeMenu c s)
    a.val ∈ holeTies c s ↔ t.Selects obs b 0 Nat.one_pos a := by
  let m := holeMenu c s
  let t := trialOn s m
  have same (p : Policy ↥m 1) : t.freeEnergy obs p 0 = 0 := firstEvidence c s p
  have gs (p : Policy ↥m 1) : t.expectedFreeEnergy obs p 0 = scoreOn s m (p 0) := by
    have eq : p = fun _ => p 0 := by funext j; fin_cases j; rfl
    conv_lhs => rw [eq]
    rfl
  have finite (p : Policy ↥m 1) : ∃ g : ℝ, t.expectedFreeEnergy obs p 0 = ↑g := by
    apply finiteScore t obs p _ (fun o => LifecycleHoleChoice.prefPos o) rfl
    have h := step_zero_belief_eq_initial provisional.instrument provisional.cost.mass provisional.cost.mass
      provisional.cost.nonneg provisional.cost.sum_one provisional.cost.nonneg provisional.cost.sum_one
      _ provisional.lo provisional.hi provisional.preference .low (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])
    change ((base provisional).beliefUnder obs attemptPolicy 0).isSome
    exact Option.isSome_iff_exists.mpr ⟨_,h⟩
  have step (i : ↥m) : t.actionMass obs b 0 Nat.one_pos i =
      extendedPolicyPosterior b (Habit.uniform _) (fun _ => 0)
        (fun p => t.expectedFreeEnergy obs p 0) (fun _ => i) := by
    change t.actionMassFrom (t.beliefUnder obs) (t.freeEnergy obs) b 0 Nat.one_pos i = _
    rw [SituatedReturnDominance.actionMassFrom_zero_eq_posterior]
    simp only [Trial.posteriorFrom,← Trial.expectedFreeEnergy_eq_gFrom,same]
    rfl
  rw [leastScore]
  change _ ↔ ∀ d, t.actionMass obs b 0 Nat.one_pos d ≤ t.actionMass obs b 0 Nat.one_pos a
  apply forall_congr'
  intro d
  rw [step d,step a]
  have weights := (order _ finite b 0 (fun _ => a) (fun _ => d)).symm
  have scores := SituatedNextMove.startingOrder c s a d start
  rw [← SituatedNextMove.fixedScore c s a,← SituatedNextMove.fixedScore c s d] at scores
  exact scores.trans (by simpa only [gs, EReal.coe_zero] using weights)

/-- Only the tied set is replaced. The order and the write fallback are the
same ones used by hand-over. -/
theorem handOverByMass (b : PolicyTemperature) :
    let best := (Finset.univ.filter fun a : ↥(holeMenu c s) =>
      ∀ d, mass c s b d ≤ mass c s b a).image Subtype.val
    let a := (SituatedNextMove.first (SituatedNextMove.ordered c s) best).getD .stop
    SituatedNextMove.handOver c s =
      if a = .stop then (SituatedNextMove.first (SituatedNextMove.ordered c s)
        (SituatedNextMove.writes c s)).getD .stop else a := by
  dsimp only
  unfold SituatedNextMove.handOver
  have eq : holeTies c s = (Finset.univ.filter fun a : ↥(holeMenu c s) =>
      ∀ d, mass c s b d ≤ mass c s b a).image Subtype.val := by
    ext a
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(byScore c s b d).mp h⟩,rfl⟩
    · intro h
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
      exact (byScore c s b d).mpr (Finset.mem_filter.mp hd).2
  rw [eq]

end Hole
end
end DarkTower.WarMachine.FirstHoleMove
