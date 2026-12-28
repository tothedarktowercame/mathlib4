import DarkTower.WarMachine.ActiveInferenceProfileDeep

/-!
# Deep construction over a richer outcome

Deep nesting permits several outcome kinds (`futon2/holes/labs/wm-contract/refs/dacosta2020.txt:1273-1282`) and passes an upper estimate into the lower process (`dacosta2020.txt:1289-1301`). This module lets a rich construction outcome expose the `HandedOver` value used by the existing state and habit links. The choice of that projection, and its use for partial War Machine cascades, are War Machine structure.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF

variable {O₂ V I : Type*} [Fintype O₂] [DecidableEq O₂]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {T₁ : ℕ}

/-- State link obtained by reading a hand-over value from a richer outcome. -/
def situationLinkOver (handed : O₂ → HandedOver V I) : Link O₂ (Finset V) where
  toState := fun o => situationLink.toState (handed o)
  nonneg := fun o => situationLink.nonneg (handed o)
  sum_one := fun o => situationLink.sum_one (handed o)

/-- Habit link obtained by reading a hand-over value from a richer outcome. -/
noncomputable def cascadeHabitLinkOver (squares : I → DoubleSquare V)
    (E : Habit (Policy (Finset I) T₁)) (handed : O₂ → HandedOver V I) :
    HabitLink O₂ (Policy (Finset I) T₁) where
  toPolicy := fun o => (cascadeHabitLink squares E).toPolicy (handed o)
  nonneg := fun o => (cascadeHabitLink squares E).nonneg (handed o)

theorem cascadeHabitLinkOver_positiveSupport
    (squares : I → DoubleSquare V) (E : Habit (Policy (Finset I) T₁))
    (handed : O₂ → HandedOver V I) (Ou : O₂ → ℝ) (hOu : ∀ o, 0 ≤ Ou o)
    (hE : ∀ π, 0 < E.weight π) (π : Policy (Finset I) T₁) :
    0 < ((cascadeHabitLinkOver squares E handed).descend Ou hOu).weight π ↔
      ∃ o, 0 < Ou o ∧ GeneratesUnits squares (handed o).situation (handed o).cascade π := by
  classical
  unfold HabitLink.descend
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨o, ho⟩
      simp only [cascadeHabitLinkOver, cascadeHabitLink] at ho
      split_ifs at ho with hg
      · rcases mul_pos_iff.mp ho with hp | hn
        · exact ⟨o, hp.2, hg⟩
        · exact (not_lt_of_ge (E.nonneg π) hn.1).elim
      · simp at ho
    · rintro ⟨o, ho, hg⟩
      exact ⟨o, by simp [cascadeHabitLinkOver, cascadeHabitLink, hg, mul_pos (hE π) ho]⟩
  · intro o _
    exact mul_nonneg ((cascadeHabitLinkOver squares E handed).nonneg o π) (hOu o)

theorem cascadeHabitLinkOver_unsupported_zero
    (squares : I → DoubleSquare V) (E : Habit (Policy (Finset I) T₁))
    (handed : O₂ → HandedOver V I) (Ou : O₂ → ℝ) (hOu : ∀ o, 0 ≤ Ou o)
    (π : Policy (Finset I) T₁)
    (h : ∀ o, 0 < Ou o → ¬ GeneratesUnits squares (handed o).situation (handed o).cascade π) :
    ((cascadeHabitLinkOver squares E handed).descend Ou hOu).weight π = 0 := by
  classical
  unfold HabitLink.descend
  apply Finset.sum_eq_zero
  intro o _
  simp only [cascadeHabitLinkOver, cascadeHabitLink]
  split_ifs with hg
  · have hz : Ou o = 0 := le_antisymm (le_of_not_gt (fun hp => h o hp hg)) (hOu o)
    simp [hz]
  · simp

theorem situationLinkOver_id :
    situationLinkOver (fun h : HandedOver V I => h) = situationLink := rfl

theorem cascadeHabitLinkOver_id (squares : I → DoubleSquare V)
    (E : Habit (Policy (Finset I) T₁)) :
    cascadeHabitLinkOver squares E (fun h : HandedOver V I => h) =
      cascadeHabitLink squares E := rfl

/-! ## Generalized richer-outcome profile -/

/-- Three-level profile whose construction outcome may be richer than the
hand-over value it exposes to action. The projection is data; both links are
fixed definitions below, not overridable record fields. -/
structure ActiveInferenceProfileDeepOver
    (S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I : Type*) (T₃ T₂ T₁ : ℕ)
    [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
    [Fintype U₃] [DecidableEq U₃] [Fintype S₂] [DecidableEq S₂]
    [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
    [Fintype O₁] [DecidableEq O₁] [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I]
    [Nonempty S₂] [Nonempty O₂] [Nonempty (HandedOver V I)]
    [Nonempty (Finset V)] [Nonempty O₁] where
  handed : O₂ → HandedOver V I
  squares : I → DoubleSquare V
  baseHabit : Habit (Policy (Finset I) T₁)
  baseHabit_positive : ∀ π, 0 < baseHabit.weight π
  taskTrial : Trial S₃ O₃ U₃ T₃
  constructionCounts : Concentrations S₂ O₂ U₂ T₂
  constructionBeta : DarkTower.AIF.PolicyPrecision.PolicyTemperature
  constructionLengthPositive : 0 < T₂
  taskConstructionLink : Link O₃ S₂
  actionCounts : Concentrations (Finset V) O₁ (Finset I) T₁
  actionBeta : DarkTower.AIF.PolicyPrecision.PolicyTemperature
  actionLengthPositive : 0 < T₁
  actionLeak : ℝ
  actionLeak_pos : 0 < actionLeak
  actionCounts_b : ∀ u s s', actionCounts.b u s s' =
    cascadeStep squares u s s' + actionLeak

namespace ActiveInferenceProfileDeepOver

variable {S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I : Type*} {T₃ T₂ T₁ : ℕ}
  [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
  [Fintype U₃] [DecidableEq U₃] [Fintype S₂] [DecidableEq S₂]
  [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
  [Fintype O₁] [DecidableEq O₁] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]
  [Nonempty S₂] [Nonempty O₂] [Nonempty (HandedOver V I)]
  [Nonempty (Finset V)] [Nonempty O₁]

private theorem habit_ext {P : Type*} (a b : Habit P) (h : a.weight = b.weight) : a = b := by
  cases a; cases b; simp only at h ⊢; subst h; rfl

private theorem habit_pos_of_posterior
    {S O U : Type*} {T : ℕ} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    (x : Trial S O U T) (obs : ℕ → O)
    (β : DarkTower.AIF.PolicyPrecision.PolicyTemperature) (t : ℕ)
    (π : Policy U T) (hpos : 0 < x.policyPosterior obs β t π) :
    0 < x.gen.E.weight π := by
  by_contra hn
  have hz : ENNReal.ofReal (x.gen.E.weight π) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hn)
  unfold Trial.policyPosterior extendedPolicyPosterior extendedPolicyWeight at hpos
  simp [hz] at hpos

def constructionActionLink
    (p : ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I T₃ T₂ T₁) :
    Link O₂ (Finset V) := situationLinkOver p.handed

noncomputable def constructionActionHabit
    (p : ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I T₃ T₂ T₁) :
    HabitLink O₂ (Policy (Finset I) T₁) :=
  cascadeHabitLinkOver p.squares p.baseHabit p.handed

noncomputable def actionTrialAt
    (p : ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I T₃ T₂ T₁)
    (Ou : O₂ → ℝ) (hOu : ∀ o, 0 ≤ Ou o) (hsum : ∑ o, Ou o = 1) :
    Trial (Finset V) O₁ (Finset I) T₁ :=
  ((p.constructionActionLink).lowerTrial
    (p.actionCounts.trial p.actionBeta p.actionLengthPositive) Ou hOu hsum).withHabit
      ((p.constructionActionHabit).descend Ou hOu)

theorem selectedOccurrenceSupported
    (p : ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I T₃ T₂ T₁)
    (Ou : O₂ → ℝ) (hOu : ∀ o, 0 ≤ Ou o) (hsum : ∑ o, Ou o = 1)
    (obs : ℕ → O₁) (β : DarkTower.AIF.PolicyPrecision.PolicyTemperature) (t : ℕ) (ht : t < T₁)
    (unit : Finset I) (i : I) :
    (p.actionTrialAt Ou hOu hsum).Selects obs β t ht unit →
    0 < (p.actionTrialAt Ou hOu hsum).actionMass obs β t ht unit → i ∈ unit →
      ∃ o, 0 < Ou o ∧ i ∈ (p.handed o).cascade := by
  classical
  intro _ hmass hi
  unfold Trial.actionMass at hmass
  rw [Finset.sum_pos_iff_of_nonneg] at hmass
  · simp only [Finset.mem_univ, true_and] at hmass
    rcases hmass with ⟨π, hπ⟩
    split_ifs at hπ with haction
    · have hh := habit_pos_of_posterior
        (p.actionTrialAt Ou hOu hsum) obs β t π hπ
      change 0 < (p.constructionActionHabit.descend Ou hOu).weight π at hh
      rcases (cascadeHabitLinkOver_positiveSupport p.squares p.baseHabit p.handed Ou hOu
        p.baseHabit_positive π).mp hh with ⟨o, ho, hg⟩
      exact ⟨o, ho, hg.member ⟨t, ht⟩ (haction ▸ hi)⟩
    · simp at hπ
  · intro π _; split_ifs <;> exact bot_le

theorem actionTransition_formula
    (p : ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I T₃ T₂ T₁)
    (u : Finset I) (s s' : Finset V) :
    (p.actionCounts.trial p.actionBeta p.actionLengthPositive).gen.model.B u s s' =
      (cascadeStep p.squares u s s' + p.actionLeak) /
        (1 + Fintype.card (Finset V) * p.actionLeak) := by
  change p.actionCounts.model.B u s s' = _
  rw [Concentrations.model_B, p.actionCounts_b]
  congr 1
  calc
    (∑ z, p.actionCounts.b u s z) =
        ∑ z, (cascadeStep p.squares u s z + p.actionLeak) := by
      apply Finset.sum_congr rfl; intro z _; rw [p.actionCounts_b]
    _ = (∑ z, cascadeStep p.squares u s z) + ∑ _z : Finset V, p.actionLeak := by
      rw [Finset.sum_add_distrib]
    _ = 1 + Fintype.card (Finset V) * p.actionLeak := by
      rw [show (∑ z, cascadeStep p.squares u s z) = 1 by
        exact Cascade.CoApplicationKernel.coApplyKernel_rowsum _ _ s]
      simp

theorem actionTransition_error_le
    (p : ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I T₃ T₂ T₁)
    (u : Finset I) (s s' : Finset V) :
    |(p.actionCounts.trial p.actionBeta p.actionLengthPositive).gen.model.B u s s' -
      cascadeStep p.squares u s s'| ≤
      Fintype.card (Finset V) * p.actionLeak /
        (1 + Fintype.card (Finset V) * p.actionLeak) := by
  rw [p.actionTransition_formula]
  have hp0 := Cascade.CoApplicationKernel.coApplyKernel_nonneg
    (memberPattern p.squares u) (cascadeOrder p.squares u) s s'
  change 0 ≤ cascadeStep p.squares u s s' at hp0
  have hp1 : cascadeStep p.squares u s s' ≤ 1 := by
    exact (Finset.single_le_sum (fun z _ => Cascade.CoApplicationKernel.coApplyKernel_nonneg
      (memberPattern p.squares u) (cascadeOrder p.squares u) s z)
      (Finset.mem_univ s')).trans_eq (Cascade.CoApplicationKernel.coApplyKernel_rowsum _ _ s)
  have hn : (1 : ℝ) ≤ Fintype.card (Finset V) := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) ≤ Fintype.card (Finset V) := by positivity
  have hd : 0 < 1 + Fintype.card (Finset V) * p.actionLeak := by nlinarith [p.actionLeak_pos]
  have heq :
      (cascadeStep p.squares u s s' + p.actionLeak) /
          (1 + Fintype.card (Finset V) * p.actionLeak) - cascadeStep p.squares u s s' =
      p.actionLeak * (1 - Fintype.card (Finset V) * cascadeStep p.squares u s s') /
        (1 + Fintype.card (Finset V) * p.actionLeak) := by
    rw [div_sub' (ne_of_gt hd)]; congr 1; ring
  rw [heq, abs_div, abs_of_pos hd, abs_mul, abs_of_pos p.actionLeak_pos]
  have ha : |1 - Fintype.card (Finset V) * cascadeStep p.squares u s s'| ≤
      Fintype.card (Finset V) := by rw [abs_le]; constructor <;> nlinarith
  apply div_le_div_of_nonneg_right _ (le_of_lt hd)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left ha (le_of_lt p.actionLeak_pos)

theorem actionTransition_strict_max_of_deterministic
    (p : ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ O₂ U₂ O₁ V I T₃ T₂ T₁)
    (u : Finset I) (s win lose : Finset V)
    (hw : cascadeStep p.squares u s win = 1) (hl : cascadeStep p.squares u s lose = 0) :
    (p.actionCounts.trial p.actionBeta p.actionLengthPositive).gen.model.B u s lose <
      (p.actionCounts.trial p.actionBeta p.actionLengthPositive).gen.model.B u s win := by
  rw [p.actionTransition_formula, p.actionTransition_formula, hw, hl]
  have hc : (0 : ℝ) ≤ Fintype.card (Finset V) := by positivity
  have hd : 0 < 1 + Fintype.card (Finset V) * p.actionLeak := by nlinarith [p.actionLeak_pos]
  exact (div_lt_div_iff_of_pos_right hd).2 (by norm_num)

/-- Existing profile embedded by identity projection. -/
def ofDeep
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁) :
    ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ (HandedOver V I) U₂ O₁ V I T₃ T₂ T₁ where
  handed := id
  squares := p.squares
  baseHabit := p.baseHabit
  baseHabit_positive := p.baseHabit_positive
  taskTrial := p.taskTrial
  constructionCounts := p.constructionCounts
  constructionBeta := p.constructionBeta
  constructionLengthPositive := p.constructionLengthPositive
  taskConstructionLink := p.taskConstructionLink
  actionCounts := p.actionCounts
  actionBeta := p.actionBeta
  actionLengthPositive := p.actionLengthPositive
  actionLeak := p.actionLeak
  actionLeak_pos := p.actionLeak_pos
  actionCounts_b := p.actionCounts_b

/-- Identity-projection profile converted back to the existing profile. -/
def toDeepId
    (p : ActiveInferenceProfileDeepOver S₃ O₃ U₃ S₂ (HandedOver V I) U₂ O₁ V I T₃ T₂ T₁)
    (h : p.handed = id) :
    ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁ where
  squares := p.squares
  baseHabit := p.baseHabit
  baseHabit_positive := p.baseHabit_positive
  taskTrial := p.taskTrial
  constructionCounts := p.constructionCounts
  constructionBeta := p.constructionBeta
  constructionLengthPositive := p.constructionLengthPositive
  taskConstructionLink := p.taskConstructionLink
  actionCounts := p.actionCounts
  actionBeta := p.actionBeta
  actionLengthPositive := p.actionLengthPositive
  actionLeak := p.actionLeak
  actionLeak_pos := p.actionLeak_pos
  actionCounts_b := p.actionCounts_b

theorem actionTrialAt_ofDeep
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁)
    (Ou : HandedOver V I → ℝ) (hOu : ∀ o, 0 ≤ Ou o) (hsum : ∑ o, Ou o = 1) :
    (ofDeep p).actionTrialAt Ou hOu hsum = p.actionTrialAt Ou hOu hsum := rfl

end ActiveInferenceProfileDeepOver

end DarkTower.WarMachine
