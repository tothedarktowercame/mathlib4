import DarkTower.WarMachine.SelectionBenefitScore
namespace DarkTower.WarMachine.SelectionMissionScore
open SelectionGOverCascades SelectionToken SelectionR1 SelectionBenefitScore R1ThreeAxes
open CTauClassPreference CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty
open SelectionGOverChains Holes Proof2.ContainmentOrder
noncomputable section
variable {M B : Type} (link : M → Option B) (reading : B → Belief BenefitState)
  (p : M → SelectionPolicy) (base : M → Finset SelectionToken) (ending : M → EndingClass)
  (H : ℕ) (C : Fin H → ProbabilityKernel Unit EndingClass)
def missionScore (m : M) : Except CascadeCoApplyG.Refusal ℝ :=
  match link m with
  | none => benefitScore (p m) (base m) 1 zero_le_one le_rfl (ending m) H C
  | some b => benefitScore (p m) (base m) (belowMass (reading b))
      (belowMass_mem _).1 (belowMass_mem _).2 (ending m) H C
theorem localReading (m : M) (r : B → Belief BenefitState)
    (h : ∀ b, link m = some b → reading b = r b) :
    missionScore link reading p base ending H C m = missionScore link r p base ending H C m := by
  unfold missionScore; cases hb : link m with
  | none => rfl
  | some b => simp [h b hb]
def cap : BenefitState := ⟨⟨.capability, false, .none⟩, by simp⟩
def pending : BenefitState := ⟨⟨.pending, false, .none⟩, by simp⟩
def belief (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ 1) : Belief BenefitState where
  p := fun s => (if s = cap then v else 0) + (if s = pending then 1 - v else 0)
  nonneg := fun _ => add_nonneg (ite_nonneg lo le_rfl) (ite_nonneg (sub_nonneg.mpr hi) le_rfl)
  sum_one := by rw [Finset.sum_add_distrib]; simp
theorem capability (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ 1) :
    availMarginal (belief v lo hi) .capability = v := by
  simp only [availMarginal, belief, ite_add_zero, ← ite_and, Finset.sum_add_distrib]
  simp only [and_comm (a := _ = Avail.capability), ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [cap, pending, BenefitState.avail]
def readings : Bool → Belief BenefitState
  | false => belief (6 / 7) (by norm_num) (by norm_num)
  | true => belief (1 / 12) (by norm_num) (by norm_num)
def links (m : Bool) := some m
def swapped (m : Bool) := some (!m)
def ticket (m : Bool) : R20Step.Candidate := ⟨if m then 2 else 1, 1⟩
def pick (m : Bool) := R20Step.cascadePick policy.steps (fun t => (facts t).giraffe) [ticket m]
theorem picked (m : Bool) : pick m = some (ticket m) := rfl
def scores (l : Bool → Option Bool) :=
  missionScore l readings (fun _ => policy)
    (fun m => (pick m).elim ∅ (fun c => initialTokens (facts c.target)))
    (fun m => pickEnding 1 R20Step.outerExampleRelation (pick m)) 1 pref
theorem b17Score : scores links false = .ok (riskTwo (1 / 7) (11 / 23) (1 / 23) - 1 / 4) := by
  change benefitScore policy {ready} (belowMass (readings false)) _ _ .focused 1 pref = _
  rw [score]; simp [readings, belowMass, capability, b17_below]
theorem exampleScore : scores links true = .ok (riskTwo (11 / 12) (11 / 23) (1 / 23) - 1 / 4) := by
  change benefitScore policy {ready} (belowMass (readings true)) _ _ .focused 1 pref = _
  rw [score]; norm_num [readings, belowMass, capability]
theorem swap (m : Bool) : scores swapped m = scores links (!m) := by cases m <;> rfl
theorem idleScore (m : Bool) : missionScore links readings (fun _ => policy)
    (fun _ => ∅) (fun _ => .focused) 1 pref m = .ok (-Real.log (3 / 23) - 0) :=
  idle _ _ _
theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) ∧ (x ≠ y → x - y < x * Real.log (x / y)) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy, hy.le]
  have eq : Real.log (x / y) = -Real.log (y / x) := by rw [← Real.log_inv, inv_div]
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have he : x * (y / x - 1) = y - x := by field_simp
  rw [eq]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h hx.le]
  · intro hn
    have lt := Real.log_lt_sub_one_of_pos (div_pos hy hx) (by simpa [div_eq_one_iff_eq hx.ne'] using Ne.symm hn)
    linarith [mul_lt_mul_of_pos_left lt hx]
theorem minimum (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (hne : q ≠ 11 / 12) :
    riskTwo (11 / 12) (11 / 23) (1 / 23) < riskTwo q (11 / 23) (1 / 23) := by
  have h := (tangent q (11 / 12) lo (by norm_num)).2 hne
  have k := (tangent (1 - q) (1 / 12) (sub_nonneg.mpr hi) (by norm_num)).1
  have eq (x : ℝ) (hx : 0 < x) (z : ℝ) :
      z * Real.log (z / (x / 23)) = z * Real.log (z / (x / 12)) + z * Real.log (23 / 12) := by
    by_cases hz : z = 0
    · simp [hz]
    rw [← mul_add, ← Real.log_mul]
    · congr 2; ring
    · exact div_ne_zero hz (by positivity)
    · norm_num
  unfold riskTwo
  rw [eq 11 (by norm_num) q, eq 1 (by norm_num) (1 - q)]
  norm_num; linarith
theorem lower : ∃ a b : ℝ, scores links false = .ok a ∧ scores links true = .ok b ∧ b < a :=
  ⟨_, _, b17Score, exampleScore, sub_lt_sub_right (minimum _ (by norm_num) (by norm_num) (by norm_num)) _⟩
theorem canonical (pol : SelectionPolicy) (s : Finset SelectionToken) (e : EndingClass) :
    benefitScore pol s 1 zero_le_one le_rfl e H C =
    GOverCascades.cascadeGrainG
      { patterns := some (pat pol), initial := point s
        observation := SelectionGOverCascades.observationKernel e
        counts := fun _ => (1, 1), counts_pos := fun _ => ⟨one_pos, one_pos⟩ } H C := by
  let c := benefitCandidate pol s 1 zero_le_one le_rfl e
  let k := coKernel (pat pol)
  let a := SelectionGOverCascades.observationKernel e
  have θ : ∀ i, (pat pol i).theta = 1 := by intro i; unfold pat; cases pol.patterns.get i <;> rfl
  have tr (t : ℕ) : coTraj (pat pol) (insert benefitBelow s) t =
      insert benefitBelow (coTraj (pat pol) s t) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [coTraj, coTraj, ih, move]
  have init : c.initial = point (insert benefitBelow s) := by
    simp only [c, benefitCandidate, point]
    congr 1; funext u x; simp [initialR1]
  have pred (t : ℕ) : push (prediction c.initial k t) c.observation =
      push (prediction (point s) k t) a := by
    rw [init]; unfold push; congr 1; funext u d
    change (push (prediction _ k t) c.observation).mass () d = (push (prediction _ k t) a).mass () d
    rw [push_pointMass _ _ _ (prediction_point _ θ _ t), push_pointMass _ _ _ (prediction_point _ θ _ t), tr]
    simp [c, benefitCandidate, a, SelectionGOverCascades.observationKernel, finiteKernel,
      observedClass, observedClassR1, show canBegin ≠ benefitBelow by decide]
  have nov : totalNovelty (pat pol) c.counts c.initial H = totalNovelty (pat pol) c.counts (point s) H := by
    rw [init]; simp only [totalNovelty, expectedNovelty_point _ θ, tr, SelectionBenefitScore.frontier]
  have amb (u : ProbabilityKernel (Finset SelectionToken) EndingClass)
      (det : ∀ s d, u.mass s d = 0 ∨ u.mass s d = 1) (v : ProbabilityKernel Unit (Finset SelectionToken)) :
      CascadeEFE.ambiguity v u = 0 := by
    have hz (s) : entropy (u.mass s) = 0 := by
      unfold entropy; rw [Finset.sum_eq_zero, neg_zero]
      exact fun d _ => by rcases det s d with z | z <;> simp [z]
    simp [CascadeEFE.ambiguity, hz]
  have h : scoreWithKernel c.initial c.observation k H C = scoreWithKernel (point s) a k H C := by
    unfold scoreWithKernel
    simp only [pred, totalG, stepG, risk, amb c.observation (by intros; simp only [c, benefitCandidate, finiteKernel]; split <;> simp),
      amb a (by intros; simp only [a, SelectionGOverCascades.observationKernel, finiteKernel]; split <;> simp)]
    split <;> rename_i hh
    · rw [dif_pos (fun t => pred (t.val + 1) ▸ hh t)]
    · rw [dif_neg (fun h => hh fun t => (pred (t.val + 1)).symm ▸ h t)]
  classical
  unfold benefitScore GOverCascades.cascadeGrainG scoreCascadeCoN scoreCascadeCo
  change (match (if _ : acyclicDescent (containmentOrder (pat pol)) then scoreWithKernel c.initial c.observation k H C else Except.error .cyclicContainment) with
    | .error d => Except.error d | .ok g => Except.ok (g - totalNovelty (pat pol) c.counts c.initial H)) = _
  rw [h, nov]; rfl
theorem noLink (m : M) (h : link m = none) (f : R20Step.Target → SelectionFacts)
    (focus : R20Step.Target) (rel : R20Step.Target → R20Step.Target → R20Step.TargetRelation)
    (xs : List R20Step.Candidate) :
    let pick := R20Step.cascadePick (p m).steps (fun t => (f t).giraffe) xs
    missionScore link reading p (fun _ => pick.elim ∅ (fun c => initialTokens (f c.target)))
      (fun _ => pickEnding focus rel pick) H C m = selectionG (p m) f focus rel xs H C := by
  simp only [missionScore, h, canonical]
  unfold selectionG selectionCandidate
  cases R20Step.cascadePick (p m).steps (fun t => (f t).giraffe) xs <;> rfl
/-- A partial store refuses a missing named reading before scoring. -/
def checkedScore (l : Bool → Option Bool) (store : Bool → Option (Belief BenefitState)) (m : Bool) :=
  match l m with
  | none => some (scores l m)
  | some b => (store b).map fun r => benefitScore policy {ready} (belowMass r)
      (belowMass_mem r).1 (belowMass_mem r).2 .focused 1 pref
theorem missing : checkedScore links (fun b => if b then none else some (readings false)) true = none := rfl
theorem covered (m : Bool) : checkedScore links (fun b => some (readings b)) m = some (scores links m) := by
  cases m <;> rfl
end
end DarkTower.WarMachine.SelectionMissionScore
