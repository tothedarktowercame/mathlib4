import DarkTower.WarMachine.SituatedPlanSeparation
import DarkTower.WarMachine.SituatedPlanScores
namespace DarkTower.WarMachine.SituatedPlanChoice
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.PolicyRollout
open DarkTower.AIF.PolicyHorizon DarkTower.AIF.PolicyPrecision SituatedPlanSeparation
open scoped Classical
noncomputable section
local instance : DecidableEq S := Classical.decEq _
abbrev D := Partial Unit Empty
def obs (u : Finset Unit) (d : D) : O :=
  ((u, d), d.last.map (fun _ => .fits), if d.phase = .justHanded then some .fits else none)
theorem read (s : S) (o : O) : trial.gen.model.A s o = if o = obs s.start s.build.1 then 1 else 0 := by
  change readers.situatedOpenA s o = _
  rcases o with ⟨a, v, w⟩; cases h : s.build.1.last <;> cases v <;> cases w <;>
    simp [Readers.situatedOpenA, Readers.fitA, Readers.reviewA, readers, obs, h, dueMass, noneDueMass] <;>
    split_ifs <;> simp_all [dueMass, noneDueMass]
theorem ambiguity (b : Belief S) (σ : ℕ → M) (n : ℕ) :
    stepAmbiguity (planningModel trial.gen.model b) σ n = 0 := by
  simp [stepAmbiguity, rowEntropy, read, apply_ite Real.log]
def seq (p : P) := policySeq (by decide : 0 < 2) p
def f (p : P) := step (p 0) start
def g (p : P) := step (p 1) (f p)
abbrev out (b : Belief S) (p : P) := predictedOutcome (planningModel trial.gen.model b) (seq p)
theorem emit (m : M) (s : S) (o : O) :
    ∑ y, trial.gen.model.A y o * trial.gen.model.B m s y =
      if o = obs s.finish (step m s.build.1) then 1 else 0 := by
  rcases s with ⟨a, b, d, h, ⟨⟩⟩
  simp only [read, show trial.gen.model.B = situatedBuildKernel Q from rfl, Fintype.sum_prod_type,
    situatedBuildKernel, SituatedBuildState.start, SituatedBuildState.finish, SituatedBuildState.build]
  simp [ite_and, Q.rowsum]
theorem rows (p : P) (b : Belief S) (hb : ∀ s, b.p s = if s = initial then 1 else 0) (o : O) :
    out b p 1 o = (if o = obs ∅ (f p) then 1 else 0) ∧
    out b p 2 o = (∑ u, if o = obs u (g p) then Q.mass (f p) ∅ u else 0) := by
  have hr (s : S) : rolloutState (planningModel trial.gen.model b) (seq p) 1 s =
      trial.gen.model.B (p 0) initial s := by
    change (∑ z, trial.gen.model.B (p 0) z s * b.p z) = _; simp [hb]
  simp only [out, predictedOutcome, planningModel_A, show (2 : ℕ) = 1 + 1 from rfl,
    rolloutState_succ _ _ 1, hr, planningModel_B, show seq p 1 = p 1 from rfl, emit]
  simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, emit]
  simp only [show trial.gen.model.B = situatedBuildKernel Q from rfl, Fintype.sum_prod_type,
    situatedBuildKernel, initial, SituatedBuildState.start, SituatedBuildState.finish, SituatedBuildState.build]
  simp [ite_and, f, g, SituatedPlanSeparation.hidden]
def X := obs ∅ (f π)
def Y := obs ∅ (g π)
def Z := obs W (g π)
def U₁ := obs ∅ (f ρ)
def U₂ := obs ∅ (g ρ)
theorem risks (b : Belief S) (hb : ∀ s, b.p s = if s = initial then 1 else 0)
    (C : Preference O) (hc : ∀ n o, 0 < C.mass n o) :
    let R p n := stepRisk (planningModel trial.gen.model b) (seq p) n (C.mass n)
    R π 1 = ↑(Real.log (1 / C.mass 1 X)) ∧ R ρ 1 = ↑(Real.log (1 / C.mass 1 U₁)) ∧
    R ρ 2 = ↑(Real.log (1 / C.mass 2 U₂)) ∧
    R π 2 = ↑(Real.log (1 / 2 / C.mass 2 Y) / 2 + Real.log (1 / 2 / C.mass 2 Z) / 2) := by
  have hu : (Finset.univ : Finset (Finset Unit)) = {∅, W} := by decide
  have hw : (∅ : Finset Unit) ≠ W := by decide
  have hy : Y ≠ Z := fun h => hw (congrArg (fun o : O => o.1.1) h)
  have hp (o : O) : out b π 2 o = if o = Y then 1/2 else if o = Z then 1/2 else 0 := by
    rw [(rows π b hb o).2, hu, Finset.sum_pair hw]
    have hq (u) : Q.mass (f π) ∅ u = 1/2 := (CertainSquare.rows u).2
    simp [hq, Y, Z]; split_ifs with h k <;> first | exact (hy (h.symm.trans k)).elim | norm_num
  have hq (u) : Q.mass (f ρ) ∅ u = if u = ∅ then 1 else 0 := (CertainSquare.rows u).1
  have hr (o : O) : out b ρ 2 o = if o = U₂ then 1 else 0 := by
    rw [(rows ρ b hb o).2, hu, Finset.sum_pair hw]; simp [hq, hw.symm, U₂]
  have he (p : P) (n : ℕ) : ¬ ∃ o, 0 < out b p n o ∧ C.mass n o = 0 :=
    fun ⟨o, _, h⟩ => (hc n o).ne' h
  have point (p : P) (n : ℕ) (x : O) (h : ∀ o, out b p n o = if o = x then 1 else 0) :
      stepRisk (planningModel trial.gen.model b) (seq p) n (C.mass n) = ↑(Real.log (1 / C.mass n x)) := by
    rw [stepRisk, if_neg (he p n), Finset.sum_eq_single x]
    · dsimp only [out] at h; simp [h]
    · intro o _ ho; change (if 0 < out b p n o then _ else _) = _
      simp [h, ho]
    · simp
  dsimp only; refine ⟨point π 1 X (fun o => (rows π b hb o).1), point ρ 1 U₁ (fun o => (rows ρ b hb o).1),
    point ρ 2 U₂ hr, ?_⟩
  rw [stepRisk, if_neg (he π 2), ← Finset.sum_subset (Finset.subset_univ {Y, Z}), Finset.sum_pair hy]
  · dsimp only [out] at hp; norm_num [hp, hy, hy.symm]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  · intro o _ ho; simp at ho
    change (if 0 < out b π 2 o then _ else _) = _
    simp [hp, ho.1, ho.2]
def withC (C : Preference O) : Trial S O M 2 := { trial with gen := { trial.gen with C := C } }
def flat := withC ⟨fun _ _ => 1, by intros; norm_num⟩
def G (t : Trial S O M 2) (p : P) := t.gFrom (t.softBeliefUnder K hK evidence) p 0
theorem score (C : Preference O) (p : P) (b : Belief S) (hb : trial.softBeliefUnder K hK evidence p 0 = some b) :
    G (withC C) p = ∑ i : Fin 2, stepRisk (planningModel trial.gen.model b) (seq p) (i.val + 1) (C.mass (i.val + 1)) := by
  unfold G Trial.gFrom; rw [show (withC C).softBeliefUnder K hK evidence p 0 = some b from hb]
  have hn : ∀ o s, (withC C).novelty o s = 0 := fun _ _ => rfl
  have hz : (withC C).noveltyFrom b p 0 (by decide) = 0 := by simp [Trial.noveltyFrom, Trial.noveltyStep, hn]
  simp only [show (withC C).gen.model = trial.gen.model from rfl, show 0 < 2 by decide, dif_pos, hz, EReal.coe_zero, sub_zero, expectedFreeEnergy,
    horizonEFE, stepTerm, ambiguity, add_zero]
  rw [show restOfPolicy p 0 = p by funext i; simp [restOfPolicy]]; rfl
theorem compare (C : Preference O) (hc : ∀ n o, 0 < C.mass n o)
    (h₁ : C.mass 1 X = C.mass 1 U₁) (h₂ : C.mass 2 Y = C.mass 2 U₂)
    (h₃ : C.mass 2 Y ≤ C.mass 2 Z) : G (withC C) π < G (withC C) ρ := by
  obtain ⟨b, hb, h⟩ := belief π; obtain ⟨c, hc', k⟩ := belief ρ
  rw [score C π b hb, score C ρ c hc']
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, (risks b h _ hc).1,
    (risks b h _ hc).2.2.2, (risks c k _ hc).2.1, (risks c k _ hc).2.2.1, h₁, h₂,
    ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have a := Real.log_lt_log (div_pos (by norm_num : (0:ℝ) < 1 / 2) (hc 2 U₂))
    (div_lt_div_of_pos_right (by norm_num : (1:ℝ)/2 < 1) (hc 2 U₂))
  have d := Real.log_le_log (div_pos (by norm_num : (0:ℝ) < 1 / 2) (hc 2 Z))
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/2) (hc 2 Y) h₃)
  rw [h₂] at d; exact add_lt_add_right (by linarith only [a, d]) _
theorem ranking : G trial π < G trial ρ := by
  apply compare trial.gen.C _ rfl rfl
  · change 1 / _ ≤ (2 : ℝ) / _; exact div_le_div_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun o _ => (PlanPreference W).nonneg 2 o)
  · intro n o; have h (x : O) : 0 < (PlanPreference W).mass n x := by
      simp only [PlanPreference, planPreferenceWith]; split_ifs <;> norm_num
    exact div_pos (h o) (Finset.sum_pos' (fun x _ => (h x).le) ⟨o, Finset.mem_univ _, h o⟩)
theorem rankedMass : ∃ b c, trial.softBeliefUnder K hK evidence π 0 = some b ∧
    trial.softBeliefUnder K hK evidence ρ 0 = some c ∧ mass ρ c < mass π b ∧ G trial π < G trial ρ := by
  obtain ⟨b, c, hb, hc, _, _, h⟩ := separation
  exact ⟨b, c, hb, hc, h, ranking⟩
theorem constant : G flat π < G flat ρ :=
  compare _ (fun _ _ => zero_lt_one) rfl rfl le_rfl
def F (p : P) := trial.softFreeEnergy K hK evidence p 0
theorem free (p : P) : F p = 0 := by
  obtain ⟨b, hb, _⟩ := belief p; change trial.softStepFreeEnergy K hK evidence p 0 = _
  rw [trial.softStepFreeEnergy_zero K hK evidence p hb, predictedState_noTransition, initialBeliefAsBelief_p]
  have hl : softLikelihood K (evidence 0) initial = 1 := by unfold evidence; rw [softLikelihood_point]; rfl
  simp [softEvidence, initialBelief, initial_mass, hl]
theorem posterior (β : PolicyTemperature) :
    trial.posteriorFrom (trial.softBeliefUnder K hK evidence) (trial.softFreeEnergy K hK evidence) β 0 ρ <
    trial.posteriorFrom (trial.softBeliefUnder K hK evidence) (trial.softFreeEnergy K hK evidence) β 0 π := by
  let w := extendedPolicyWeight β trial.gen.E F (G trial)
  have he (p : P) : w p = ENNReal.ofReal (trial.gen.E.weight p) * EReal.exp (-(↑(policyPrecision β) * G trial p)) := by
    unfold w extendedPolicyWeight; rw [free, sub_zero]
  have hw (p : P) (h : Allowable good p) : w p = EReal.exp (-(↑(policyPrecision β) * G trial p)) := by
    rw [he, show trial.gen.E.weight p = 1 from buildHabit_of_allowable _ _ _ h, ENNReal.ofReal_one, one_mul]
  have h : w ρ < w π := by
    rw [hw ρ allowed.2, hw π allowed.1]
    apply EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr _)
    have hp := policyPrecision_pos β; have hxy := ranking
    generalize G trial π = x, G trial ρ = y at hxy ⊢
    cases x <;> cases y <;> simp_all [EReal.coe_mul_bot_of_pos hp, EReal.coe_mul_top_of_pos hp, ← EReal.coe_mul]
  apply ENNReal.div_lt_div_right _ _ h
  · exact ((zero_le.trans_lt h).trans_le (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ π))).ne'
  · apply ENNReal.sum_ne_top.mpr
    intro p _; change w p ≠ ⊤; rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [← EReal.exp_top, ne_eq, EReal.exp_strictMono.injective.eq_iff]
      have hb : G trial p ≠ ⊥ := by
        obtain ⟨b, h, _⟩ := belief p
        rw [show G trial p = G (withC trial.gen.C) p from rfl, score _ p b h, Fin.sum_univ_two]
        unfold stepRisk; split_ifs <;> simp [← EReal.coe_add]
      simp [EReal.mul_ne_bot, hb, (policyPrecision_pos β).le])
end
end DarkTower.WarMachine.SituatedPlanChoice
