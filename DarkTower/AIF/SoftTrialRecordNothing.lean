import DarkTower.AIF.SoftTrialRecordOfRun
import DarkTower.AIF.ReceivedTurn
import DarkTower.AIF.PrecisionExists

/-! # A stopped one-kind run with nothing or a point observation at each step

A present step can receive nothing. Its likelihood weights and its learning
weights are both zero. A received point uses the same one-hot vector for both.
The ordinary soft-run calculation supplies the beliefs, actions, smoothing and
counts; its record is rendered with literal receipts and checked at those receipts.
-/

namespace DarkTower.AIF

open scoped BigOperators
open PolicyPrecision

namespace PointReceipts

/-- `none` means nothing received, not a distinguished observation of the model. -/
noncomputable def vector {n : ℕ} (r : ℕ → Option (Fin n)) (t : ℕ) (o : Fin n) : ℝ :=
  match r t with
  | none => 0
  | some a => if o = a then 1 else 0

theorem vector_nonneg {n : ℕ} (r : ℕ → Option (Fin n)) (t : ℕ) (o : Fin n) :
    0 ≤ vector r t o := by
  cases h : r t with
  | none => simp [vector, h]
  | some a => simp only [vector, h]; split_ifs <;> norm_num

@[simp] theorem vector_none {n : ℕ} (r : ℕ → Option (Fin n)) {t : ℕ} (h : r t = none) :
    vector r t = fun _ => 0 := by funext o; simp [vector, h]

@[simp] theorem vector_some {n : ℕ} (r : ℕ → Option (Fin n)) {t : ℕ} {a : Fin n}
    (h : r t = some a) : vector r t = pointStream (fun _ => a) t := by
  funext o; simp [vector, h, pointStream]

def receipt {nS nO : ℕ} : Option (Fin nO) → Rcv nS nO
  | none => .nothing
  | some o => .said o

private def step {nP nS nO nU H : ℕ} (r : Option (Fin nO))
    (s : StepRecord nP nS nO nU H) : StepRecord nP nS nO nU H :=
  { s with
    obs := r.getD s.obs
    logEvidence := if r.isNone then fun _ => none else s.logEvidence }

private def render {nP nS nO nU H : ℕ} (r : ℕ → Option (Fin nO))
    (R : TrialRecord nP nS nO nU H) : TrialRecord nP nS nO nU H :=
  { R with
    step := fun t => (R.step t).map (step (r t.val))
    rcv := fun t => (R.rcv t).map fun _ => receipt (r t.val) }

private theorem step_witness {nP nS nO nU H : ℕ} {r : ℕ → Option (Fin nO)}
    {R : TrialRecord nP nS nO nU H} {t : Fin (H+1)} {s : StepRecord nP nS nO nU H}
    (hs : (render r R).step t = some s) :
    ∃ a, R.step t = some a ∧ step (r t.val) a = s :=
  Option.map_eq_some_iff.mp hs

private theorem said_belief {nP nS nO nU H : ℕ} (s : StepRecord nP nS nO nU H)
    (o : Fin nO) (ℓ : Fin nO → ℝ) (ε : ℝ)
    (h : s.BeliefValidRcv (.soft nO s.A (pointStream (fun _ => o) 0) ℓ) ε) :
    (step (some o) s).BeliefValidRcv (.said o) ε := by
  change s.BeliefValidWith (fun z => softLikelihood s.A (pointStream (fun _ => o) 0) z) ε at h
  have hlik (z : Fin nS) : softLikelihood s.A (pointStream (fun _ => o) 0) z = s.A z o :=
    softLikelihood_point s.A o z
  simp_rw [hlik] at h
  exact ⟨h.first, h.prior_iff, h.prior_dist, h.belief_iff, h.belief_dist, h.bayes,
    h.zero_iff, h.F_iff, h.logEvidence_iff, h.logEvidence_eq, h.F_eq⟩

private theorem step_predState {nP nS nO nU H : ℕ} (r : Option (Fin nO))
    (s : StepRecord nP nS nO nU H) (p : Fin nP) (b : Fin nS → ℝ) :
    ∀ k z, (step r s).predState p b k z = s.predState p b k z := by
  intro k
  induction k with
  | zero => intro z; rfl
  | succ k ih =>
    intro z
    simp only [StepRecord.predState]
    by_cases h : s.step.val + k < H
    · rw [dif_pos (show (step r s).step.val + k < H from h), dif_pos h]
      simp_rw [ih]
      rfl
    · rw [dif_neg (show ¬ (step r s).step.val + k < H from h), dif_neg h]
      exact ih z

private theorem step_g {nP nS nO nU H : ℕ} (r : Option (Fin nO))
    (s : StepRecord nP nS nO nU H) {ε : ℝ} (hg : s.GValid ε) :
    (step r s).GValid ε := by
  refine ⟨?_, ?_, ?_, hg.sum_eq, hg.novelty_zero, hg.ambiguity_zero⟩
  · intro p b hb
    have he : (step r s).riskOf p b = s.riskOf p b := by
      unfold StepRecord.riskOf StepRecord.predOutcome
      simp only [step_predState]
      rfl
    rw [he]
    exact hg.risk_eq p b hb
  · intro p b hb
    have he : (step r s).ambiguityOf p b = s.ambiguityOf p b := by
      unfold StepRecord.ambiguityOf
      simp only [step_predState]
      rfl
    rw [he]
    exact hg.ambiguity_eq p b hb
  · intro p b hb
    have he : (step r s).noveltyOf p b = s.noveltyOf p b := by
      unfold StepRecord.noveltyOf
      simp only [step_predState]
      rfl
    rw [he]
    exact hg.novelty_eq p b hb

private theorem step_posterior {nP nS nO nU H : ℕ} (r : Option (Fin nO))
    (s : StepRecord nP nS nO nU H) {ε : ℝ} (h : s.PosteriorValid ε) :
    (step r s).PosteriorValid ε :=
  ⟨h.beta0_pos, h.beta_pos, h.habit_nonneg, h.posterior_dist, h.prior_dist,
    h.logPosterior_iff, h.logPrior_iff, h.posterior_none, h.prior_none,
    h.posterior_exp, h.prior_exp, h.posterior_odds, h.prior_odds, h.precision⟩

private theorem said_before {nP nS nO nU H : ℕ} (s : StepRecord nP nS nO nU H)
    (o : Fin nO) (ℓ : Fin nO → ℝ) (ε : ℝ)
    (h : s.ValidRcv (.soft nO s.A (pointStream (fun _ => o) 0) ℓ) ε) :
    (step (some o) s).ValidRcv (.said o) ε where
  model := h.model
  preference := h.preference
  belief := said_belief s o ℓ ε h.belief
  g := step_g _ s h.g
  posterior := step_posterior _ s h.posterior
  action := ⟨h.action.estimate, h.action.action_iff, h.action.most⟩
  handedDown := ⟨h.handedDown.handed_iff, h.handedDown.handed_eq,
    h.handedDown.first_iff, h.handedDown.first_eq⟩
  obs_said := fun _ hh => Rcv.said.inj hh

private theorem said_stop {nP nS nO nU H : ℕ} (s : StepRecord nP nS nO nU H)
    (o : Fin nO) (ℓ : Fin nO → ℝ) (ε : ℝ)
    (h : s.ValidAtStop (.soft nO s.A (pointStream (fun _ => o) 0) ℓ) ε) :
    (step (some o) s).ValidAtStop (.said o) ε where
  model := h.model
  preference := h.preference
  belief := said_belief s o ℓ ε h.belief
  g := step_g _ s h.g
  posterior := step_posterior _ s h.posterior
  estimate := h.estimate
  no_action := h.no_action
  nothing_handed := h.nothing_handed
  obs_said := fun _ hh => Rcv.said.inj hh

end PointReceipts

namespace Concentrations

open PointReceipts

variable {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (c : Concentrations (Fin nS) (Fin nO) (Fin nU) H)
  (β : PolicyTemperature) (hT : 0 < H) {hd : Option (HandedDown (Fin nS))}
  (pol : Fin nP ≃ Policy (Fin nU) H) (r : ℕ → Option (Fin nO))
  {f : (Fin nS → ℝ) → ℝ} {χ : ℝ}
  (h : (c.trialOf β hT hd).Stopped (c.trialOf β hT hd).gen.model.A
    (c.trialOf β hT hd).gen.model.A_nonneg (vector r) (fun p => f p ≤ χ))
  (out : Fin H → TurnOutput (Fin nU)) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)

local notation "base" => c.softRunRecord β hT pol h (vector r) (vector_nonneg r) out ρ η hη

/-- A counted soft run on nothing/point receipts, rendered as ordinary literal
receipts. The identical vector streams drive inference and learning. -/
noncomputable def pointRunRecord : TrialRecord nP nS nO nU H := render r base

theorem pointRunRecord_rcv (t : Fin (H+1)) :
    (c.pointRunRecord β hT pol r h out ρ η hη).rcv t =
      if t.val ≤ h.stop then some (receipt (r t.val)) else none := by
  simp only [pointRunRecord, render, softRunRecord]
  split_ifs <;> rfl

theorem pointRunRecord_nothing (t : Fin (H+1)) (ht : t.val ≤ h.stop) (hr : r t.val = none) :
    (c.pointRunRecord β hT pol r h out ρ η hη).rcv t = some .nothing := by
  rw [pointRunRecord_rcv, if_pos ht, hr]; rfl

theorem pointRunRecord_rcv_zero (hr : r 0 = none) :
    (c.pointRunRecord β hT pol r h out ρ η hη).rcv 0 = some .nothing :=
  c.pointRunRecord_nothing β hT pol r h out ρ η hη 0 (Nat.zero_le _) hr

theorem pointRunRecord_said (t : Fin (H+1)) (ht : t.val ≤ h.stop) {o : Fin nO}
    (hr : r t.val = some o) :
    (c.pointRunRecord β hT pol r h out ρ η hη).rcv t = some (.said o) := by
  rw [pointRunRecord_rcv, if_pos ht, hr]; rfl

theorem pointRunRecord_obs_said (t : Fin (H+1)) {o : Fin nO} (hr : r t.val = some o)
    {s : StepRecord nP nS nO nU H}
    (hs : (c.pointRunRecord β hT pol r h out ρ η hη).step t = some s) : s.obs = o := by
  obtain ⟨a, _, rfl⟩ := step_witness hs
  rw [hr]
  rfl

theorem pointRunRecord_vecAt (t : Fin (H+1)) (o : Fin nO) :
    (c.pointRunRecord β hT pol r h out ρ η hη).vecAt t o = (base).vecAt t o := by
  rw [c.softRunRecord_vecAt]
  unfold TrialRecord.vecAt
  rw [pointRunRecord_rcv]
  by_cases ht : t.val ≤ h.stop
  · rw [if_pos ht, if_pos ht]
    cases hr : r t.val <;> simp [receipt, vector, hr, Rcv.vec]
  · rw [if_neg ht, if_neg ht]

private theorem softRunStep_A (t : Fin (H+1)) :
    (c.softRunStep β hT pol h out t).A = (c.trialOf β hT hd).gen.model.A := by
  unfold softRunStep
  split_ifs <;> rfl

theorem pointRunRecord_valid (hout : h.Agrees out) (hlive : c.SoftLive β hT pol h) :
    (c.pointRunRecord β hT pol r h out ρ η hη).Valid 0 := by
  let R := c.pointRunRecord β hT pol r h out ρ η hη
  have hb := c.softRunRecord_valid β hT pol h (vector r) (vector_nonneg r) out ρ η hη hout hlive
  have hw {t s} (hs : R.step t = some s) := step_witness (r := r) (R := base) hs
  have hc {t rc} (ht : t.val ≤ h.stop) (hrc : R.rcv t = some rc) : rc = receipt (r t.val) := by
    have hh := c.pointRunRecord_rcv β hT pol r h out ρ η hη t
    rw [if_pos ht] at hh
    exact Option.some.inj (hrc.symm.trans hh)
  refine {
    step_iff := fun t => by simpa [R, pointRunRecord, render] using hb.step_iff t
    rcv_iff := fun t => by simpa [R, pointRunRecord, render] using hb.rcv_iff t
    smoothed_iff := hb.smoothed_iff
    index := ?_, same := ?_, before := ?_, atStop := ?_
    chain_none := ?_, chain_some := ?_, chain_F := ?_
    whole_present := hb.whole_present, counts_pos := hb.counts_pos
    model_A := ?_, model_C := ?_, model_D := ?_, handed_D := ?_, model_E := ?_
    eta_nonneg := hb.eta_nonneg, omega_rate := hb.omega_rate
    smoothed_dist := hb.smoothed_dist, smoothed_stop := ?_
    learn_a := ?_, learn_c := ?_, learn_d := hb.learn_d, learn_e := ?_
    test_iff := hb.test_iff, test_met := hb.test_met, test_not_before := hb.test_not_before }
  · intro t s hs
    obtain ⟨a, ha, rfl⟩ := hw hs
    exact hb.index t a ha
  · intro t t' s s' hs hs'
    obtain ⟨a, ha, rfl⟩ := hw hs
    obtain ⟨a', ha', rfl⟩ := hw hs'
    exact hb.same t t' a a' ha ha'
  · intro t s rc ht hs hrc
    have ht' : t.val < h.stop := Fin.lt_def.mp ht
    obtain rfl := hc ht'.le hrc
    obtain ⟨a, ha, rfl⟩ := hw hs
    obtain ⟨_, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h (vector r) (vector_nonneg r) out ρ η hη ha
    cases hr : r t.val with
    | none =>
      unfold softRunStep
      rw [dif_pos ht']
      have hy := h.yields t.val ht'
      rw [← hout t.val ht'] at hy
      exact (c.trialOf β hT hd).softTurnRecord_validNothing pol _ _ _ 0 t
        (vector_none r hr) _ out hy (c.trial_C β hT) (c.softLive_trial β hT pol h hlive t.val ht'.le)
    | some o =>
      have hv := c.softRunStep_validRcv β hT pol h (vector r) out hout hlive t ht'
      rw [vector_some r hr] at hv
      exact said_before _ o _ 0 (by rw [softRunStep_A]; exact hv)
  · intro s rc hs hrc
    obtain rfl := hc (le_refl h.stop) hrc
    obtain ⟨a, ha, rfl⟩ := hw hs
    obtain ⟨_, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h (vector r) (vector_nonneg r) out ρ η hη ha
    change (step (r h.stop) (c.softRunStep β hT pol h out ⟨h.stop, _⟩)).ValidAtStop
      (receipt (r h.stop)) 0
    cases hr : r h.stop with
    | none =>
      unfold softRunStep
      rw [dif_neg (lt_irrefl h.stop)]
      exact (c.trialOf β hT hd).softStepRecord_validAtStop_nothing pol _ _ _ 0
        ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩ h.stopTemperature (vector_none r hr)
        h.settled (c.trial_C β hT) (c.softLive_trial β hT pol h hlive h.stop le_rfl)
    | some o =>
      have hv := c.softRunStep_validAtStop β hT pol h (vector r) out hlive
      rw [vector_some r hr] at hv
      exact said_stop _ o _ 0 (by rw [softRunStep_A]; exact hv)
  · intro t ht s s' hs hs' p hp
    obtain ⟨a, ha, rfl⟩ := hw hs
    obtain ⟨a', ha', rfl⟩ := hw hs'
    exact hb.chain_none t ht a a' ha ha' p hp
  · intro t ht s s' hs hs' p b hp
    obtain ⟨a, ha, rfl⟩ := hw hs
    obtain ⟨a', ha', rfl⟩ := hw hs'
    exact hb.chain_some t ht a a' ha ha' p b hp
  · intro t ht s s' hs hs' p
    obtain ⟨a, ha, rfl⟩ := hw hs
    obtain ⟨a', ha', rfl⟩ := hw hs'
    exact hb.chain_F t ht a a' ha ha' p
  · intro w hw' t s hs
    obtain ⟨a, ha, rfl⟩ := hw hs
    exact hb.model_A w hw' t a ha
  · intro w hw' t s hs
    obtain ⟨a, ha, rfl⟩ := hw hs
    exact hb.model_C w hw' t a ha
  · intro hhd t s hs
    obtain ⟨a, ha, rfl⟩ := hw hs
    exact hb.model_D hhd t a ha
  · intro d hd'
    refine ⟨(hb.handed_D d hd').1, ?_⟩
    intro t s hs
    obtain ⟨a, ha, rfl⟩ := hw hs
    exact (hb.handed_D d hd').2 t a ha
  · intro t s hs
    obtain ⟨a, ha, rfl⟩ := hw hs
    exact hb.model_E t a ha
  · intro s x hs hx
    obtain ⟨a, ha, rfl⟩ := hw hs
    exact hb.smoothed_stop a x ha hx
  · intro w hw' s o
    simp only [pointRunRecord_vecAt]
    exact hb.learn_a w hw' s o
  · intro w hw' o
    simp only [pointRunRecord_vecAt]
    exact hb.learn_c w hw' o
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := hw hs
    exact hb.learn_e a ha

/-- No observation at the first step leaves the handed distribution unchanged,
regardless of the likelihood table. -/
theorem pointBelief_zero (hr : r 0 = none) (π : Policy (Fin nU) H) :
    let x := c.trialOf β hT hd
    x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (vector r) π 0 =
      some (initialBeliefAsBelief x.gen.model) := by
  dsimp only
  rw [Trial.softBeliefUnder]
  apply Belief.option_ext
  rw [softBayes_p, predictedState_noTransition, vector_none r hr]
  let M := (c.trialOf β hT hd).gen.model
  change softUpdate M.A (fun _ => 0) M.q₀ = some M.q₀
  have hh (s : Fin nS) : softLikelihood M.A (fun _ => 0) s = 1 := by
    simp [softLikelihood]
  have he : softEvidence M.A (fun _ => 0) M.q₀ = 1 := by
    simp [softEvidence, hh, M.q₀_sum]
  unfold softUpdate
  rw [he]
  simp [hh]

/-- The first stored belief, under every policy, is the handed distribution
(or the trial's initial distribution if none was handed down). -/
theorem pointRunRecord_belief_zero (hr : r 0 = none) (s : StepRecord nP nS nO nU H)
    (hs : (c.pointRunRecord β hT pol r h out ρ η hη).step 0 = some s) (p : Fin nP) :
    s.belief p = some (c.trialOf β hT hd).gen.model.q₀ := by
  obtain ⟨a, ha, rfl⟩ := step_witness hs
  obtain ⟨_, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h (vector r) (vector_nonneg r) out ρ η hη ha
  obtain ⟨β', act, handed, hh⟩ := c.softRunStep_eq β hT pol h out 0
  change (c.softRunStep β hT pol h out 0).belief p = _
  rw [hh]
  change ((c.trialOf β hT hd).softBeliefUnder _ _ (vector r) (pol p) 0).map (·.p) = _
  rw [pointBelief_zero c β hT r hr]
  rfl

/-- At unit rates both A's per-state summand and C's summand are zero at a
nothing step, even though a smoothed state is present. The vector statement
is stronger: it is independent of the learning rate. -/
theorem pointRunRecord_vecAt_nothing (t : Fin (H+1)) (ht : t.val ≤ h.stop) (hr : r t.val = none)
    (o : Fin nO) : (c.pointRunRecord β hT pol r h out ρ η hη).vecAt t o = 0 :=
  TrialRecord.vecAt_nothing (c.pointRunRecord_nothing β hT pol r h out ρ η hη t ht hr) o

/-- The first step adds zero preference mass and zero likelihood mass in
 every state, including at unit learning rates. -/
theorem pointRunRecord_first_learning_zero (hr : r 0 = none) (o : Fin nO) (s : Fin nS) :
    let R := c.pointRunRecord β hT pol r h out ρ η hη
    R.etaA * (R.vecAt 0 o * R.smoothedAt 0 s) = 0 ∧ R.etaC * R.vecAt 0 o = 0 := by
  have hv := c.pointRunRecord_vecAt_nothing β hT pol r h out ρ η hη 0 (Nat.zero_le _) hr o
  dsimp only
  rw [hv]
  simp

theorem pointRunRecord_vecAt_said (t : Fin (H+1)) (ht : t.val ≤ h.stop) {a : Fin nO}
    (hr : r t.val = some a) (o : Fin nO) :
    (c.pointRunRecord β hT pol r h out ρ η hη).vecAt t o = if o = a then 1 else 0 := by
  unfold TrialRecord.vecAt
  rw [c.pointRunRecord_said β hT pol r h out ρ η hη t ht hr]
  rfl

end Concentrations

namespace PointReceipts

/-- Plant: recording a fabricated outcome changes the step's learning vector
from zero to a unit count, even with all other record fields fixed. -/
theorem fabricated_first_count {nP nS nO nU H : ℕ} (R : TrialRecord nP nS nO nU H)
    (hn : R.rcv 0 = some .nothing) (o : Fin nO) :
    R.vecAt 0 o = 0 ∧
      ({ R with rcv := fun t => if t = 0 then some (.said o) else R.rcv t } :
        TrialRecord nP nS nO nU H).vecAt 0 o = 1 := by
  exact ⟨TrialRecord.vecAt_nothing hn o, by simp [TrialRecord.vecAt, Rcv.vec]⟩

/-- Plant: log 1 is zero, but a step that received nothing cannot store that
as evidence. This covers both a before-stop and a stopping first step. -/
theorem first_nothing_with_log_not_valid {nP nS nO nU H : ℕ}
    (R : TrialRecord nP nS nO nU H) (s : StepRecord nP nS nO nU H)
    (hn : R.rcv 0 = some .nothing) (hs : R.step 0 = some s) (p : Fin nP) :
    ¬ ({ R with step := fun t => if t = 0 then
          (R.step t).map fun a => { a with logEvidence := fun _ => some 0 }
        else R.step t } : TrialRecord nP nS nO nU H).Valid 0 := by
  intro hv
  let planted : TrialRecord nP nS nO nU H :=
    { R with step := fun t => if t = 0 then
          (R.step t).map fun a => { a with logEvidence := fun _ => some 0 }
        else R.step t }
  let sp := { s with logEvidence := fun _ => some 0 }
  change planted.Valid 0 at hv
  have hsp : planted.step 0 = some sp := by simp [planted, sp, hs]
  have hc : planted.rcv 0 = some .nothing := hn
  have habsent : sp.logEvidence p = none := by
    rcases (Fin.zero_le planted.stop).lt_or_eq with ht | ht
    · exact ((sp.beliefValidRcv_nothing 0).mp (hv.before 0 sp .nothing ht hsp hc).belief).logEvidence_absent p
    · rw [ht] at hsp hc
      exact ((sp.beliefValidRcv_nothing 0).mp (hv.atStop sp .nothing hsp hc).belief).logEvidence_absent p
  change some 0 = none at habsent
  cases habsent


section TwoCellExample

private def exampleCounts : Concentrations (Fin 2) (Fin 2) (Fin 1) 1 where
  a := ⟨fun _ _ => 1, by intros; norm_num⟩
  b := fun _ _ _ => 1
  b_pos := by intros; norm_num
  c := fun _ => 1
  c_pos := by intros; norm_num
  d := fun _ => 1
  d_pos := by intros; norm_num
  e := Habit.uniform _

private def exampleBeta : PolicyTemperature := ⟨1, one_pos⟩
private def exampleReceipt : ℕ → Option (Fin 2) | 0 => none | _ + 1 => some 1
private abbrev ExamplePolicyN := Fintype.card (Policy (Fin 1) 1)
private noncomputable def examplePolicies : Fin ExamplePolicyN ≃ Policy (Fin 1) 1 :=
  (Fintype.equivFin _).symm

/-- A real stopped soft run of the two-cell positive table. With unit learning
and no forgetting, only the cell received at step 1 gains a preference count. -/
theorem two_cell_count_example :
    ∃ (R : TrialRecord ExamplePolicyN 2 2 1 1) (w : WholeCounts 2 2),
      R.Valid 0 ∧ R.rcv 0 = some .nothing ∧ R.rcv 1 = some (.said 1) ∧
      R.etaA = 1 ∧ R.etaC = 1 ∧ R.wholeCounts = some w ∧
      (∀ o, R.vecAt 0 o = 0) ∧ w.cBefore 0 = 1 ∧ w.cBefore 1 = 1 ∧
      w.cAfter 0 = 1 ∧ w.cAfter 1 = 2 := by
  let c := exampleCounts
  let β := exampleBeta
  let x := c.trialOf β Nat.one_pos none
  let v := vector exampleReceipt
  have hb0 (π : Policy (Fin 1) 1) :
      x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg v π 0 =
        some (initialBeliefAsBelief x.gen.model) :=
    c.pointBelief_zero β Nat.one_pos exampleReceipt rfl π
  have hb1 (π : Policy (Fin 1) 1) :
      (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg v π 1).isSome := by
    rw [Trial.softBeliefUnder, hb0]
    change (softBayes x.gen.model.A x.gen.model.A_nonneg (x.gen.model.B (x.actionAt π 0))
      (x.gen.model.B_nonneg _) (v 1) (initialBeliefAsBelief x.gen.model)).isSome = true
    have hp : v 1 = pointStream (fun _ => (1 : Fin 2)) 1 := vector_some exampleReceipt rfl
    rw [hp, softBayes_point x.gen.model]
    exact x.bayesUpdate_isSome_of_pos (c.trial_A_pos (hd := none) β Nat.one_pos) _ _
      (x.gen.model.B_rowsum _) _ _
  have hF (π : Policy (Fin 1) 1) : x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg v π 0 = 0 := by
    rw [Trial.softFreeEnergy, Trial.softStepFreeEnergy, hb0, predictedState_noTransition]
    change variationalFreeEnergy (fun s => softLikelihood x.gen.model.A (fun _ => 0) s)
      x.gen.model.q₀ x.gen.model.q₀ = 0
    have he : (fun s => softLikelihood x.gen.model.A (fun _ => 0) s) = fun _ => 1 := by
      funext s
      simp [softLikelihood]
    rw [he, variationalFreeEnergy_one_self]
  have hC (t : ℕ) (ht : t ≤ 1) (o : Fin 2) : 0 < x.gen.C.mass t o :=
    (c.trial_C (hd := none) β Nat.one_pos t ht).1 o
  have hG (π : Policy (Fin 1) 1) :
      x.gFrom (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg v) π 0 ≠ ⊤ := by
    apply (x.soft_expectedFreeEnergy_ne_top_iff examplePolicies _ _ v 0 (0 : Fin 2) hC π).mpr
    change (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg v π 0).isSome = true
    rw [hb0]; rfl
  let π : Policy (Fin 1) 1 := fun _ => 0
  have hE : 0 < c.e.weight π := by norm_num [c, exampleCounts, Habit.uniform]
  have hEx : 0 < x.gen.E.weight π := hE
  obtain ⟨turn, hturn⟩ := x.exists_softYields x.gen.model.A x.gen.model.A_nonneg v 0 Nat.one_pos
    (fun p => by rw [hF]; exact EReal.coe_ne_bot 0)
    ⟨π, hEx, by rw [hF]; exact EReal.coe_ne_top 0, hG π⟩
  let h : x.Stopped x.gen.model.A x.gen.model.A_nonneg v (fun _ => (1 : ℝ) ≤ 0) :=
    { stop := 1
      stop_le := le_rfl
      turn := fun _ _ => turn
      stopTemperature := x.betaPrior
      yields := by
        intro t ht
        obtain rfl : t = 0 := by omega
        exact hturn
      settled := (x.settledFrom_last_iff _ _ _).mpr rfl
      not_before := by intros; norm_num
      met := by intro hh; exact (Nat.lt_irrefl 1 hh).elim }
  let out : Fin 1 → TurnOutput (Fin 1) := fun _ => turn
  let R := c.pointRunRecord β Nat.one_pos examplePolicies exampleReceipt h out ForgetRates.one 1 zero_le_one
  have live : c.SoftLive β Nat.one_pos examplePolicies h := by
    intro t ht
    refine ⟨examplePolicies.symm π, ?_, ?_⟩
    · rwa [Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]
      change t ≤ 1 at ht
      have hcases : t = 0 ∨ t = 1 := by omega
      rcases hcases with rfl | rfl
      · rw [hb0]; rfl
      · exact hb1 π
  have hv : R.Valid 0 := c.pointRunRecord_valid β Nat.one_pos examplePolicies exampleReceipt h out
    ForgetRates.one 1 zero_le_one (fun _ _ => rfl) live
  have h0 : R.rcv 0 = some .nothing := c.pointRunRecord_nothing β Nat.one_pos examplePolicies
    exampleReceipt h out ForgetRates.one 1 zero_le_one 0 (Nat.zero_le _) rfl
  have h1 : R.rcv 1 = some (.said 1) := c.pointRunRecord_said β Nat.one_pos examplePolicies
    exampleReceipt h out ForgetRates.one 1 zero_le_one 1 le_rfl rfl
  obtain ⟨w, hw⟩ := hv.whole_present
  have hbefore (o : Fin 2) : w.cBefore o = 1 := by
    have hw' := congrArg (Option.map WholeCounts.cBefore) hw
    change some c.c = some w.cBefore at hw'
    rw [← Option.some.inj hw']
    rfl
  have hafter (o : Fin 2) : w.cAfter o = 1 + if o = 1 then 1 else 0 := by
    have hc := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hv.learn_c w hw o) (abs_nonneg _)))
    change w.cAfter o = 1 * w.cBefore o + 1 * (∑ t, R.vecAt t o) at hc
    rw [hc, hbefore, Fin.sum_univ_two, TrialRecord.vecAt_nothing h0]
    have he : R.vecAt 1 o = if o = 1 then 1 else 0 := by
      unfold TrialRecord.vecAt
      rw [h1]
      rfl
    rw [he]
    ring
  exact ⟨R, w, hv, h0, h1, rfl, rfl, hw, TrialRecord.vecAt_nothing h0,
    hbefore 0, hbefore 1, by simpa using hafter 0, by have hlast := hafter 1; norm_num at hlast; exact hlast⟩

end TwoCellExample

end PointReceipts
end DarkTower.AIF
