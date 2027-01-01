import DarkTower.WarMachine.SelectionCascadeTrial
import DarkTower.WarMachine.SituatedNoReturn

/-! # The first comparison

A common finite reading leaves the policy prior unchanged. The two
comparisons below use the very trials that supply the mission masses
and the tied first moves. The prefix statement fixes the model and the
actions taken. It gives no identification across a change of menu.
-/

namespace DarkTower.WarMachine.FirstMove
open DarkTower.AIF PolicyPrecision
open scoped Classical
noncomputable section

variable {P : Type*} [Fintype P]

def HasMass (E : Habit P) (G : P → EReal) :=
  (∀ p, G p ≠ ⊥) ∧ ∃ p, 0 < E.weight p ∧ G p ≠ ⊤

theorem normalizer (E : Habit P) (G : P → EReal) (h : HasMass E G)
    (b : PolicyTemperature) (c : ℝ) :
    let z := ∑ p, extendedPolicyWeight b E (fun _ => ↑c) G p
    z ≠ 0 ∧ z ≠ ⊤ := by
  let w := extendedPolicyWeight b E (fun _ => ↑c) G
  obtain ⟨p, hp, finite⟩ := h.2
  have pos : 0 < w p := by
    have f : G p = ↑(G p).toReal := (EReal.coe_toReal finite (h.1 p)).symm
    dsimp [w, extendedPolicyWeight]
    rw [f]
    simp only [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_sub, EReal.exp_coe]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hp).ne'
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  refine ⟨(pos.trans_le (Finset.single_le_sum (f := w) (fun _ _ => zero_le)
    (Finset.mem_univ p))).ne', ENNReal.sum_ne_top.mpr ?_⟩
  intro i _
  by_cases inf : G i = ⊤
  · rw [extendedPolicyWeight, inf, EReal.coe_mul_top_of_pos (policyPrecision_pos b),
      EReal.neg_top, EReal.bot_sub]
    simp
  · rw [extendedPolicyWeight, ← EReal.coe_toReal inf (h.1 i)]
    simp only [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_sub, EReal.exp_coe]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] {T : ℕ} (x : Trial S O U T)

theorem common (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (c : ℝ) (same : ∀ p, F p t = ↑c)
    (b : PolicyTemperature) :
    x.posteriorFrom bel F b t = x.priorFrom bel b t ∧
    (x.SettledFrom bel F b t ↔ b.beta = x.betaPrior.beta) := by
  have eq : x.posteriorFrom bel F b t = x.priorFrom bel b t := by
    funext p
    simp only [Trial.posteriorFrom, Trial.priorFrom, same]
    exact extendedPolicyPosterior_const b _ c _ p
  refine ⟨eq, ?_⟩
  simp only [Trial.SettledFrom, Trial.precisionErrorFrom, eq, sub_self, zero_mul,
    Finset.sum_const_zero, add_zero, sub_eq_zero]
  exact eq_comm

theorem first (o : ℕ → O) (c : ℝ) (same : ∀ p, x.freeEnergy o p 0 = ↑c)
    (b : PolicyTemperature) :
    x.policyPosterior o b 0 = x.policyPrior o b 0 ∧
    (x.PrecisionSettled o b 0 ↔ b.beta = x.betaPrior.beta) :=
  common x (x.beliefUnder o) (x.freeEnergy o) 0 c same b

omit [Fintype U] in
/-- Only the executed actions enter the belief and surprise so far. -/
theorem samePrefix (o : ℕ → O) (p q : Policy U T) (t : ℕ)
    (same : ∀ i < t, x.actionAt p i = x.actionAt q i) :
    x.beliefUnder o p t = x.beliefUnder o q t ∧
    x.freeEnergy o p t = x.freeEnergy o q t := by
  induction t with
  | zero => exact ⟨x.beliefUnder_zero o p q, x.freeEnergy_zero o p q⟩
  | succ n ih =>
    obtain ⟨b, f⟩ := ih (fun i hi => same i (by omega))
    have a := same n (by omega)
    have next : x.beliefUnder o p (n+1) = x.beliefUnder o q (n+1) := by
      simp only [Trial.beliefUnder, b, a]
    exact ⟨next, by simp only [Trial.freeEnergy, Trial.stepFreeEnergy, f, b, next, a]⟩

/-- The prior here is normalized on the same restricted set as the posterior. -/
theorem restricted (o : ℕ → O) (p : Policy U T) (t : ℕ) (c : ℝ)
    (finite : x.freeEnergy o p t = ↑c) (b : PolicyTemperature)
    (E : Habit {q : Policy U T // ∀ i < t, x.actionAt q i = x.actionAt p i}) :
    extendedPolicyPosterior b E (fun q => x.freeEnergy o q.val t)
        (fun q => x.expectedFreeEnergy o q.val t) =
      extendedPolicyPosterior b E (fun _ => 0) (fun q => x.expectedFreeEnergy o q.val t) := by
  funext q
  have eq : (fun r : {q : Policy U T // ∀ i < t, x.actionAt q i = x.actionAt p i} =>
      x.freeEnergy o r.val t) = (fun _ => (c : EReal)) := by
    funext r
    exact (samePrefix x o r.val p t r.property).2.trans finite
  rw [eq]
  exact extendedPolicyPosterior_const b E c _ q

/-- Equal scores, but an impossible reading removes just one policy. -/
theorem differentReading (b : PolicyTemperature) :
    let E := Habit.uniform Bool
    let G := fun _ : Bool => (0 : EReal)
    extendedPolicyPosterior b E (fun _ => 0) G false =
      extendedPolicyPosterior b E (fun _ => 0) G true ∧
    extendedPolicyPosterior b E (fun i => if i then ⊤ else 0) G false >
      extendedPolicyPosterior b E (fun i => if i then ⊤ else 0) G true := by
  simp [extendedPolicyPosterior, extendedPolicyWeight, Habit.uniform]

section Mission
open SelectionCascadeTrial
variable {n : ℕ} {B : Type} [NeZero n] (m : Menu n B) (h : Admitted m)
    (b : PolicyTemperature)

theorem mission :
    let E := Habit.uniform (Policy (Fin n) 1)
    let t := trial m h E b
    let q := bel m h E b
    let F := free m h E b
    HasMass E (fun p => t.gFrom q p 0) ∧
    (∀ d, t.SettledFrom q F d 0 ↔ d.beta = b.beta) ∧
    ∀ i, mass m h E b i = t.priorFrom q b 0 (fun _ => i) := by
  let E := Habit.uniform (Policy (Fin n) 1)
  have read (d : PolicyTemperature) :=
    common (trial m h E b) (bel m h E b) (free m h E b) 0 0
      (fun p => by simpa using freeZero m h E b p) d
  have finite (p : Policy (Fin n) 1) : ∃ g : ℝ,
      (trial m h E b).gFrom (bel m h E b) p 0 = ↑g := by
    obtain ⟨g, hg⟩ := h (p 0)
    exact ⟨g, exactG m h E b p hg⟩
  refine ⟨⟨fun p => ?_, ⟨fun _ => 0, one_pos, ?_⟩⟩, fun d => (read d).2, fun i => ?_⟩
  · change (trial m h E b).gFrom (bel m h E b) p 0 ≠ ⊥
    obtain ⟨g, hg⟩ := finite p
    rw [hg]
    exact EReal.coe_ne_bot _
  · change (trial m h E b).gFrom (bel m h E b) (fun _ => 0) 0 ≠ ⊤
    obtain ⟨g, hg⟩ := finite (fun _ => 0)
    rw [hg]
    exact EReal.coe_ne_top _
  · rw [mass, SituatedReturnDominance.actionMassFrom_zero_eq_posterior, (read b).1]

end Mission

section Plan
open CascadeBuild PolicyHorizon
open LifecycleClick (SavedOn ViewOn finish)
open SituatedNextMove (tied greatest extra)
local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  {T : ℕ} (s : SavedOn V) (ht : 2 ≤ T)

def Comparison (t : SituatedFitRow.ModelTrial V A T) :=
  let o := SituatedNoReturn.seen (A := A) (finish s)
  HasMass t.gen.E (fun p => t.expectedFreeEnergy o p 0) ∧
  (∀ b, t.policyPosterior o b 0 = t.policyPrior o b 0 ∧
    (t.PrecisionSettled o b 0 ↔ b.beta = t.betaPrior.beta)) ∧
  ∀ a, a ∈ tied s ht t ↔ t.Yields o 0 (by omega) ⟨t.betaPrior,a⟩

theorem plan (t : SituatedFitRow.ModelTrial V A T) (q : EndPrediction V A Empty)
    (model : t.gen.model = SituatedNoReturn.model (finish s) q)
    (canonical : t.gen.C.IsCanonical) (positive : ∀ n o, 0 < t.gen.C.mass n o)
    (novelty : t.novelty = fun _ _ => 0) (supported : ∃ p, 0 < t.gen.E.weight p)
    (zero : ∀ p, t.freeEnergy (SituatedNoReturn.seen (finish s)) p 0 = 0) :
    Comparison s ht t := by
  let o := SituatedNoReturn.seen (A := A) (finish s)
  have read := first t o 0 (fun p => by simpa using zero p)
  refine ⟨⟨SituatedNoReturn.finiteG t (finish s) canonical novelty, ?_⟩, read, ?_⟩
  · obtain ⟨p,hp⟩ := supported
    refine ⟨p,hp,?_⟩
    change SituatedNoReturn.G t (finish s) p ≠ ⊤
    rw [SituatedNoReturn.evaluated t (finish s) q model novelty]
    intro bad
    obtain ⟨i,hi⟩ := (horizonEFE_eq_top_iff _ _ _ _ (t.gen.C.shift 0).nonneg
      (fun n => canonical (0+n))).mp bad
    simp only [stepRisk, Preference.shift] at hi
    split at hi
    · rename_i h
      obtain ⟨z,_,hz⟩ := h
      exact (positive _ z).ne' hz
    · exact EReal.coe_ne_top _ hi
  · intro a
    rw [greatest]
    exact ⟨fun h => ⟨(read t.betaPrior).2.mpr rfl,h⟩, fun h => h.2⟩

theorem withMenu (q : EndPrediction V A Empty) (good : Finset A → Finset Empty → Prop)
    (empty : good ∅ ∅) : Comparison s ht (SituatedFitRow.buildTrial s q good ht) := by
  let t := SituatedFitRow.buildTrial s q good ht
  apply plan s ht t q rfl (SituatedTypingChoice.preferenceSum _) _ rfl
  · refine ⟨SituatedNoReturn.hand,?_⟩
    have ok : Allowable good (SituatedNoReturn.hand (T := T)) := by
      obtain ⟨n,rfl⟩ : ∃ n, T = n + 2 := ⟨T-2,by omega⟩
      let p := step (.handOver : Move A Empty) start
      have h := run_of_not_building (List.replicate (n+1) .handOver) p (by simp [p,step,start])
      have eq : stateOf (SituatedNoReturn.hand (A := A) (T := n+2)) =
          run (List.replicate (n+1) .handOver) p := by
        unfold stateOf SituatedNoReturn.hand
        rw [List.ofFn_succ,run_cons,List.ofFn_const]
      refine ⟨by rw [HandsOver,eq]; exact h.2.2,?_,?_⟩
      · unfold SituatedNoReturn.hand
        rw [List.ofFn_const]
        exact tidy_replicate_handOver _ _
      · rw [built,eq,h.1,h.2.1]
        simpa [p,step,start] using empty
    change 0 < (buildHabit good (Habit.uniform _)).weight _
    rw [buildHabit_of_allowable _ _ _ ok]
    exact one_pos
  · exact SituatedNoReturn.zeroF t (finish s) q rfl
  · intro n o
    exact div_pos (canonicalPlan_pos _ _ _) (by norm_num)

variable (c : ViewOn V) (fits : LifecycleFirstFit.Catalogue V)
    (hand : SituatedFitRow.InHand c fits s)

theorem named :
    Comparison s ht (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht) := by
  let q := SituatedHandOver.forecast c fits s
  apply plan s ht _ q rfl (SituatedMissionTrial.lawful c fits s q ht).2.2.2 _ rfl
  · exact ⟨_, (SituatedMissionTrial.supported c fits s q ht _).mpr
      (SituatedMissionTrial.handAllowed c fits s ht)⟩
  · exact SituatedMissionTrial.turnZero c fits s q ht _ rfl
  · intro n o
    exact div_pos (canonicalPlan_pos _ _ _) (by norm_num)

include hand in
theorem offered :
    (match SituatedFitRow.trial c fits s ht hand with
    | .inl t => Comparison s ht t
    | .inr t => Comparison s ht t) ∧
    Comparison s ht (SituatedSplitRow.trial c s fits ht hand (extra c s)) := by
  constructor
  · unfold SituatedFitRow.trial SituatedFitRow.trialFor
    by_cases empty : SituatedFitRow.requests c s = ∅
    · rw [if_pos empty]
      exact named s ht c fits
    · rw [if_neg empty]
      exact withMenu s ht (SituatedFitRow.prediction c fits s _) (SituatedFitRow.allowed c fits s _)
        (by simp [SituatedFitRow.allowed])
  · exact withMenu s ht (SituatedSplitRow.prediction c s fits _ _)
      (SituatedSplitRow.allowed c s fits _ _) (by simp [SituatedSplitRow.allowed])

end Plan
end
end DarkTower.WarMachine.FirstMove
