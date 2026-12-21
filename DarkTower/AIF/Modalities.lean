import DarkTower.AIF.Turn
import DarkTower.AIF.AmbiguityRelations
import DarkTower.AIF.RiskRelations

/-!
# Several kinds of outcome, several state factors

`Turn` is stated for one outcome type `O` and one state type `S`. The papers
allow several outcome modalities and several hidden state factors
(Friston et al. 2017, "Deep temporal models", Table 2: `A^(i,m)` maps hidden
states to the m-th modality, `B^(i,n)(u)` moves the n-th factor; Da Costa et
al. 2020, appendix A.3; Smith et al. 2022: "one A matrix per outcome
modality", "one C matrix per outcome modality"). This module states both.

## Outcome kinds

A `Modal S O` holds one likelihood `A m : S → O m → ℝ` for each kind `m` in a
finite index type `M`. The index type is a parameter: nothing here fixes how
many kinds there are or what they are. A whole observation is one outcome of
each kind, `o : ∀ m, O m`, and its probability given the state is the product
over kinds (`Modal.joint`): kinds are independent given the state. The joint
likelihood is again a likelihood (`joint_sum`), so `Modal.whole` is a
`ForwardModel` over the outcome type `∀ m, O m` and every statement of `Turn`,
`Smoothing`, `SoftPerception`, `TrialLearning` and `DeepTrial` applies to it
unchanged.

What several kinds add is that the terms of `G` split by kind:

* **Ambiguity** is the sum of the ambiguities of the kinds, exactly
  (`ambiguity_whole`).
* **Risk** against a preference that is a product over kinds is the sum of
  the risks of the kinds **plus** a nonnegative term, the divergence of the
  predicted whole observation from the product of its per-kind marginals
  (`risk_split`, `totalCorrelation_nonneg`, `risk_whole`). The part of risk
  that reads the preference splits by kind exactly; the entropy of the
  predicted observation does not. So applying the one-kind formula of the
  2017 paper's Fig. 2 to each kind and adding gives a lower bound
  (`sum_risk_le`), equal to the risk of the whole observation when the kinds
  are independent under the predicted state, for instance when that state is
  certain or there is one kind.

  The paper states the sum over kinds, divided by the number of kinds:
  eq. (A.3) of Friston et al., "Deep temporal models and active inference"
  (Neurosci. Biobehav. Rev. 90 (2018) 486–501, p. 498) reads
  `G_π = (1/M) Σ_{τ,m} G_{π,τ}^{(m)}` with
  `G^{(m)} = (A^m s)·(ln A^m s − ln C^m) + H^m·s`, the risk and the ambiguity
  of kind `m`. That is `Modal.kindAverageG`. The same paper derives risk and
  ambiguity for one undivided outcome (eq. A.10), which for several kinds is
  `Modal.wholeG`; the reference code computes the entropy of the predicted
  whole observation (`spm_MDP_G.m`, called at `spm_MDP_VB_X.m:925`) and reads
  the preference per kind (`:931–932`), with no division by `M`. The two
  differ by the factor `M` and the total correlation (`wholeG_eq`). The two
  differ because eq. (A.10), the paper's own derivation, is for one undivided
  outcome, which gives `wholeG`, while eq. (A.3) is written per kind. Which
  form the trial uses is open (queue item DQ2). `Turn` applied to
  `Modal.whole` computes `wholeG`; putting `kindAverageG` into
  `Trial.expectedFreeEnergy` is not done.

## State factors

A `Factored Sf Uf` holds, for each factor `f`, transitions
`B f : Uf f → Sf f → Sf f → ℝ` and an initial distribution `D f`. The whole
state is one value per factor, an action is one action per factor, and the
joint transition and initial state are products (`Factored.jointB`,
`Factored.jointD`). `Factored.forward` is the resulting `ForwardModel`. The
likelihood of each outcome kind may depend on all factors together: it is a
function of the whole state, which is the papers' tensor.

From a product start (`D`), the predicted state under a policy stays a product
of per-factor predictions (`rolloutState_forward`). The belief after an
observation need not be a product, and prediction from it then is not one
either. The papers approximate the belief by a product (mean field); here it
is the exact joint belief of `Turn`. The paper's per-factor free energy,
averaged over the `N` factors (2018 eq. A.2), is at its minimum the log
evidence with the paper's sign ("(negative) free energy becomes log evidence",
p. 499), that is, minus the log evidence for the `F` that `Turn` states
(`freeEnergy_eq_neg_log_evidence`), by its lemma (eqs. A.5–A.6), so
factors need no separate statement of `F`.

## Not stated here

* Learning the likelihood per kind (one count table per kind). `TrialLearning`
  learns the joint table.
* The link between levels per factor (`D^(i,n)` in the 2017 paper); `DeepLink`
  links the whole lower state.
* Outcome kinds or factors that are added or removed while the agent runs.
  The index types are fixed for a trial.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.PolicyVariationalFreeEnergy

namespace Modalities

variable {M : Type*} [Fintype M] [DecidableEq M] {O : M → Type*} [∀ m, Fintype (O m)]

/-- The probability of one outcome of each kind, when the kinds are
independent: the product of the per-kind masses. -/
def prodMass (p : ∀ m, O m → ℝ) (o : ∀ m, O m) : ℝ := ∏ m, p m (o m)

theorem prodMass_nonneg {p : ∀ m, O m → ℝ} (h : ∀ m a, 0 ≤ p m a) (o : ∀ m, O m) :
    0 ≤ prodMass p o := Finset.prod_nonneg fun m _ => h m (o m)

theorem sum_prodMass (p : ∀ m, O m → ℝ) (h1 : ∀ m, ∑ a, p m a = 1) :
    ∑ o, prodMass p o = 1 := by
  unfold prodMass
  rw [← Fintype.prod_sum]
  simp [h1]

/-- The marginal of a product in kind `m` is its `m`-th factor. -/
theorem sum_prodMass_mul (p : ∀ m, O m → ℝ) (h1 : ∀ m, ∑ a, p m a = 1) (m : M)
    (g : O m → ℝ) : ∑ o, prodMass p o * g (o m) = ∑ a, p m a * g a := by
  classical
  set w : ∀ m', O m' → ℝ := Function.update (fun _ _ => (1 : ℝ)) m g with hw
  have hwm : w m = g := by simp [hw]
  have hwn : ∀ m', m' ≠ m → w m' = fun _ => 1 := fun m' h => by
    simp [hw, Function.update_of_ne h]
  have h1' : ∀ o : ∀ m, O m,
      prodMass p o * g (o m) = ∏ m', (p m' (o m') * w m' (o m')) := by
    intro o
    rw [Finset.prod_mul_distrib]
    unfold prodMass
    congr 1
    rw [Finset.prod_eq_single m]
    · rw [hwm]
    · intro b _ hb; rw [hwn b hb]
    · simp
  simp_rw [h1']
  rw [← Fintype.prod_sum (fun m' a => p m' a * w m' a)]
  rw [Finset.prod_eq_single m]
  · rw [hwm]
  · intro b _ hb; rw [hwn b hb]; simp [h1]
  · simp

end Modalities

open Modalities

variable {S U : Type*} [Fintype S] [DecidableEq S]
variable {M : Type*} [Fintype M] [DecidableEq M] {O : M → Type*} [∀ m, Fintype (O m)]
  [∀ m, DecidableEq (O m)]

/-- One likelihood for each kind of outcome. `A m s a` is the probability of
outcome `a` of kind `m` in state `s`. -/
structure Modal (S : Type*) {M : Type*} (O : M → Type*) [∀ m, Fintype (O m)] where
  A : ∀ m, S → O m → ℝ
  A_nonneg : ∀ m s a, 0 ≤ A m s a
  A_sum : ∀ m s, ∑ a, A m s a = 1

namespace Modal

variable (L : Modal S O)

/-- The likelihood of a whole observation: kinds are independent given the
state. -/
def joint (s : S) (o : ∀ m, O m) : ℝ := prodMass (fun m => L.A m s) o

theorem joint_nonneg (s : S) (o : ∀ m, O m) : 0 ≤ L.joint s o :=
  prodMass_nonneg (fun m a => L.A_nonneg m s a) o

theorem joint_sum (s : S) : ∑ o, L.joint s o = 1 :=
  sum_prodMass _ fun m => L.A_sum m s

/-- Summing a function of the `m`-th outcome against the joint likelihood
uses only the `m`-th likelihood. -/
theorem sum_joint_mul (s : S) (m : M) (g : O m → ℝ) :
    ∑ o, L.joint s o * g (o m) = ∑ a, L.A m s a * g a :=
  sum_prodMass_mul _ (fun m => L.A_sum m s) m g

/-- The log likelihood of a whole observation is the sum over kinds. -/
theorem log_joint (s : S) (o : ∀ m, O m) (h : L.joint s o ≠ 0) :
    Real.log (L.joint s o) = ∑ m, Real.log (L.A m s (o m)) := by
  unfold joint prodMass at h ⊢
  exact Real.log_prod fun m hm => (Finset.prod_ne_zero_iff.mp h) m hm

/-- The entropy of the joint likelihood in a state is the sum of the
entropies of the kinds. -/
theorem joint_entropy (s : S) :
    -(∑ o, L.joint s o * Real.log (L.joint s o)) =
      ∑ m, -(∑ a, L.A m s a * Real.log (L.A m s a)) := by
  have h : ∀ o : ∀ m, O m, L.joint s o * Real.log (L.joint s o) =
      ∑ m, L.joint s o * Real.log (L.A m s (o m)) := by
    intro o
    by_cases h0 : L.joint s o = 0
    · simp [h0]
    · rw [L.log_joint s o h0, Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [L.sum_joint_mul s m (fun a => Real.log (L.A m s a))]

/-! ### The predicted outcome under a belief -/

/-- The predicted whole observation under a belief `q` over states. -/
def predJoint (q : S → ℝ) (o : ∀ m, O m) : ℝ := ∑ s, q s * L.joint s o

/-- The predicted outcome of kind `m` under a belief `q` over states. -/
def predKind (q : S → ℝ) (m : M) (a : O m) : ℝ := ∑ s, q s * L.A m s a

theorem predJoint_nonneg {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (o : ∀ m, O m) :
    0 ≤ L.predJoint q o :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (L.joint_nonneg s o)

theorem predKind_nonneg {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (m : M) (a : O m) :
    0 ≤ L.predKind q m a :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (L.A_nonneg m s a)

theorem predJoint_sum {q : S → ℝ} (h1 : ∑ s, q s = 1) : ∑ o, L.predJoint q o = 1 := by
  unfold predJoint
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, L.joint_sum, mul_one, h1]

theorem predKind_sum {q : S → ℝ} (h1 : ∑ s, q s = 1) (m : M) :
    ∑ a, L.predKind q m a = 1 := by
  unfold predKind
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, L.A_sum, mul_one, h1]

/-- The predicted outcome of kind `m` is the marginal of the predicted whole
observation. -/
theorem sum_predJoint_mul (q : S → ℝ) (m : M) (g : O m → ℝ) :
    ∑ o, L.predJoint q o * g (o m) = ∑ a, L.predKind q m a * g a := by
  unfold predJoint predKind
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, L.sum_joint_mul s m g]

/-- A whole observation with positive predicted mass has positive predicted
mass in each kind. -/
theorem predKind_pos {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) {o : ∀ m, O m}
    (h : 0 < L.predJoint q o) (m : M) : 0 < L.predKind q m (o m) := by
  by_contra hn
  have h0 : L.predKind q m (o m) = 0 :=
    le_antisymm (not_lt.mp hn) (L.predKind_nonneg hq m (o m))
  have hterm : ∀ s, q s * L.A m s (o m) = 0 := fun s =>
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => mul_nonneg (hq s) (L.A_nonneg m s (o m)))).mp h0 s (Finset.mem_univ s)
  have : L.predJoint q o = 0 := by
    unfold predJoint
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases mul_eq_zero.mp (hterm s) with h | h
    · simp [h]
    · have : L.joint s o = 0 := by
        unfold joint prodMass
        exact Finset.prod_eq_zero (Finset.mem_univ m) h
      simp [this]
  exact absurd h (by simp [this])

/-! ### Risk -/

/-- Risk of kind `m`: the divergence of its predicted outcome from its
preference. -/
noncomputable def kindRisk (q : S → ℝ) (C : ∀ m, O m → ℝ) (m : M) : ℝ :=
  ∑ a, L.predKind q m a * Real.log (L.predKind q m a / C m a)

/-- Risk of the whole observation against the product of the per-kind
preferences. -/
noncomputable def jointRisk (q : S → ℝ) (C : ∀ m, O m → ℝ) : ℝ :=
  ∑ o, L.predJoint q o * Real.log (L.predJoint q o / prodMass C o)

/-- The divergence of the predicted whole observation from the product of its
per-kind marginals. Zero when the kinds are independent under the belief. -/
noncomputable def totalCorrelation (q : S → ℝ) : ℝ :=
  ∑ o, L.predJoint q o *
    Real.log (L.predJoint q o / prodMass (fun m => L.predKind q m) o)

/-- Joint risk is the sum of the per-kind risks plus the total correlation. -/
theorem risk_split {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (C : ∀ m, O m → ℝ)
    (hC : ∀ m a, 0 < C m a) :
    L.jointRisk q C = ∑ m, L.kindRisk q C m + L.totalCorrelation q := by
  have h : ∀ o : ∀ m, O m,
      L.predJoint q o * Real.log (L.predJoint q o / prodMass C o) =
        ∑ m, L.predJoint q o * Real.log (L.predKind q m (o m) / C m (o m)) +
        L.predJoint q o *
          Real.log (L.predJoint q o / prodMass (fun m => L.predKind q m) o) := by
    intro o
    by_cases h0 : L.predJoint q o = 0
    · simp [h0]
    · have hpos : 0 < L.predJoint q o :=
        lt_of_le_of_ne (L.predJoint_nonneg hq o) (Ne.symm h0)
      have hk : ∀ m, L.predKind q m (o m) ≠ 0 := fun m => (L.predKind_pos hq hpos m).ne'
      have hc : ∀ m, C m (o m) ≠ 0 := fun m => (hC m (o m)).ne'
      have hpC : prodMass C o ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hc m
      have hpK : prodMass (fun m => L.predKind q m) o ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ => hk m
      rw [← Finset.mul_sum, ← mul_add]
      congr 1
      rw [Real.log_div h0 hpC, Real.log_div h0 hpK]
      have e1 : Real.log (prodMass C o) = ∑ m, Real.log (C m (o m)) :=
        Real.log_prod fun m _ => hc m
      have e2 : Real.log (prodMass (fun m => L.predKind q m) o) =
          ∑ m, Real.log (L.predKind q m (o m)) := Real.log_prod fun m _ => hk m
      have e3 : ∑ m, Real.log (L.predKind q m (o m) / C m (o m)) =
          ∑ m, Real.log (L.predKind q m (o m)) - ∑ m, Real.log (C m (o m)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => Real.log_div (hk m) (hc m)
      rw [e1, e2, e3]
      ring
  unfold jointRisk totalCorrelation kindRisk
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  exact L.sum_predJoint_mul q m (fun a => Real.log (L.predKind q m a / C m a))

/-- The total correlation is not negative (Gibbs' inequality). -/
theorem totalCorrelation_nonneg {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (h1 : ∑ s, q s = 1) :
    0 ≤ L.totalCorrelation q := by
  classical
  have hk := klSum_nonneg (L.predJoint q) (prodMass (fun m => L.predKind q m))
    (L.predJoint_nonneg hq) (L.predJoint_sum h1)
    (prodMass_nonneg fun m a => L.predKind_nonneg hq m a)
    (sum_prodMass _ fun m => L.predKind_sum h1 m)
    (fun o ho => Finset.prod_pos fun m _ => L.predKind_pos hq ho m)
  have e : klSum (L.predJoint q) (prodMass (fun m => L.predKind q m)) =
      L.totalCorrelation q := by
    unfold klSum qsupport totalCorrelation
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs with hpos
    · rfl
    · have : L.predJoint q o = 0 :=
        le_antisymm (not_lt.mp hpos) (L.predJoint_nonneg hq o)
      simp [this]
  rw [← e]; exact hk

/-- The sum of the per-kind risks is a lower bound on the risk of the whole
observation. -/
theorem sum_risk_le {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (h1 : ∑ s, q s = 1)
    (C : ∀ m, O m → ℝ) (hC : ∀ m a, 0 < C m a) :
    ∑ m, L.kindRisk q C m ≤ L.jointRisk q C := by
  rw [L.risk_split hq C hC]
  linarith [L.totalCorrelation_nonneg hq h1]

/-! ### The step term of `G` for several kinds -/

/-- Ambiguity of kind `m` under a belief over states. -/
noncomputable def kindAmbiguity (q : S → ℝ) (m : M) : ℝ :=
  ∑ s, q s * -(∑ a, L.A m s a * Real.log (L.A m s a))

/-- The paper's step term for several kinds (2018, eq. A.3): the risk plus
the ambiguity of each kind, averaged over the kinds. In the paper the
preference of each kind depends on the step and on the upper level's state;
here `C` is the preference at one step, and the dependence on the upper state
comes in through `PreferenceLink`. -/
noncomputable def kindAverageG (q : S → ℝ) (C : ∀ m, O m → ℝ) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ * ∑ m, (L.kindRisk q C m + L.kindAmbiguity q m)

/-- The step term for the whole observation taken as one outcome: its risk
against the product preference plus its ambiguity. -/
noncomputable def wholeG (q : S → ℝ) (C : ∀ m, O m → ℝ) : ℝ :=
  L.jointRisk q C + ∑ s, q s * -(∑ o, L.joint s o * Real.log (L.joint s o))

/-- The whole-observation step term is `M` times the paper's average over
kinds, plus the total correlation. -/
theorem wholeG_eq [Nonempty M] {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (C : ∀ m, O m → ℝ)
    (hC : ∀ m a, 0 < C m a) :
    L.wholeG q C =
      (Fintype.card M : ℝ) * L.kindAverageG q C + L.totalCorrelation q := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold wholeG kindAverageG
  rw [mul_inv_cancel_left₀ hM, L.risk_split hq C hC, Finset.sum_add_distrib]
  have : ∑ s, q s * -(∑ o, L.joint s o * Real.log (L.joint s o)) =
      ∑ m, L.kindAmbiguity q m := by
    unfold kindAmbiguity
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, L.joint_entropy s]
  rw [this]; ring

/-! ### As forward models -/

/-- The model whose outcome is a whole observation: transitions and initial
state from `F`, likelihood the product over kinds. -/
def whole {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] (F : ForwardModel S O₀ U) :
    ForwardModel S (∀ m, O m) U where
  B := F.B
  B_nonneg := F.B_nonneg
  B_rowsum := F.B_rowsum
  A := L.joint
  A_nonneg := L.joint_nonneg
  A_colsum := L.joint_sum
  q₀ := F.q₀
  q₀_nonneg := F.q₀_nonneg
  q₀_sum := F.q₀_sum

/-- The model that sees only kind `m`. -/
def kind {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] (F : ForwardModel S O₀ U) (m : M) :
    ForwardModel S (O m) U where
  B := F.B
  B_nonneg := F.B_nonneg
  B_rowsum := F.B_rowsum
  A := L.A m
  A_nonneg := L.A_nonneg m
  A_colsum := L.A_sum m
  q₀ := F.q₀
  q₀_nonneg := F.q₀_nonneg
  q₀_sum := F.q₀_sum

variable {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] (F : ForwardModel S O₀ U)

theorem rolloutState_whole (σ : ℕ → U) (n : ℕ) :
    rolloutState (L.whole F) σ n = rolloutState F σ n := by
  induction n with
  | zero => rfl
  | succ n ih => funext s'; simp only [rolloutState, ih]; rfl

theorem rolloutState_kind (m : M) (σ : ℕ → U) (n : ℕ) :
    rolloutState (L.kind F m) σ n = rolloutState F σ n := by
  induction n with
  | zero => rfl
  | succ n ih => funext s'; simp only [rolloutState, ih]; rfl

/-- Ambiguity of the whole observation is the sum of the ambiguities of the
kinds. -/
theorem ambiguity_whole (σ : ℕ → U) (n : ℕ) :
    ambiguity (L.whole F) σ n = ∑ m, ambiguity (L.kind F m) σ n := by
  simp only [ambiguity_eq, rolloutState_whole, rolloutState_kind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact L.joint_entropy s

theorem predictedOutcome_whole (σ : ℕ → U) (n : ℕ) (o : ∀ m, O m) :
    predictedOutcome (L.whole F) σ n o = L.predJoint (rolloutState F σ n) o := by
  unfold predictedOutcome predJoint
  rw [rolloutState_whole]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem predictedOutcome_kind (m : M) (σ : ℕ → U) (n : ℕ) (a : O m) :
    predictedOutcome (L.kind F m) σ n a = L.predKind (rolloutState F σ n) m a := by
  unfold predictedOutcome predKind
  rw [rolloutState_kind]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- Against a positive preference, the census risk is the plain divergence. -/
theorem risk_of_pos {O' : Type*} [Fintype O'] [DecidableEq O'] (G : ForwardModel S O' U)
    (σ : ℕ → U) (n : ℕ) (C : O' → ℝ) (hC : ∀ o, 0 < C o) :
    risk G σ n C =
      ↑(∑ o, predictedOutcome G σ n o * Real.log (predictedOutcome G σ n o / C o)) := by
  unfold risk stepRisk
  rw [if_neg (by rintro ⟨o, -, h⟩; exact (hC o).ne' h)]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  split_ifs with hpos
  · rfl
  · have : predictedOutcome G σ n o = 0 :=
      le_antisymm (not_lt.mp hpos) (predictedOutcome_nonneg G σ n o)
    simp [this]

/-- The census risk of kind `m`, against a positive preference. -/
theorem risk_kind (σ : ℕ → U) (n : ℕ) (C : ∀ m, O m → ℝ) (hC : ∀ m a, 0 < C m a)
    (m : M) :
    risk (L.kind F m) σ n (C m) = ↑(L.kindRisk (rolloutState F σ n) C m) := by
  rw [risk_of_pos _ σ n (C m) (hC m)]
  simp only [predictedOutcome_kind]
  rfl

/-- The census risk of the whole observation, against the product of positive
per-kind preferences: the sum of the per-kind risks plus the total
correlation. -/
theorem risk_whole (σ : ℕ → U) (n : ℕ) (C : ∀ m, O m → ℝ) (hC : ∀ m a, 0 < C m a) :
    risk (L.whole F) σ n (prodMass C) =
      ↑(∑ m, L.kindRisk (rolloutState F σ n) C m +
        L.totalCorrelation (rolloutState F σ n)) := by
  rw [risk_of_pos _ σ n (prodMass C) (fun o => Finset.prod_pos fun m _ => hC m (o m))]
  simp only [predictedOutcome_whole]
  rw [← L.risk_split (fun s => rolloutState_nonneg F σ n s) C hC]
  rfl

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, Fintype (O m)]
  [∀ m, DecidableEq (O m)] in
/-- A finite sum of reals, read in the extended reals, is the sum there. -/
theorem coe_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- The census ambiguity of kind `m` is `kindAmbiguity` at the predicted
state. -/
theorem ambiguity_kind (m : M) (σ : ℕ → U) (n : ℕ) :
    ambiguity (L.kind F m) σ n = L.kindAmbiguity (rolloutState F σ n) m := by
  simp only [ambiguity_eq, rolloutState_kind]
  rfl

/-- One step of `G` for the whole observation: the per-kind risks and
ambiguities, plus the total correlation of the predicted outcomes. -/
theorem stepTerm_whole (σ : ℕ → U) (n : ℕ) (C : ℕ → ∀ m, O m → ℝ)
    (hC : ∀ n m a, 0 < C n m a) :
    stepTerm (L.whole F) σ n (fun k => prodMass (C k)) =
      ↑(∑ m, (L.kindRisk (rolloutState F σ n) (C n) m +
            L.kindAmbiguity (rolloutState F σ n) m) +
          L.totalCorrelation (rolloutState F σ n)) := by
  have h1 := L.risk_whole F σ n (C n) (hC n)
  have h2 := L.ambiguity_whole F σ n
  simp only [L.ambiguity_kind F] at h2
  show risk (L.whole F) σ n (prodMass (C n)) + ↑(ambiguity (L.whole F) σ n) = _
  rw [h1, h2, ← EReal.coe_add, Finset.sum_add_distrib]
  congr 1
  ring

/-- **(DQ1, criterion 4.)** `G` for the whole observation, over the actions a
policy has left: the sum over the steps of the per-kind risks and
ambiguities, plus at each step the total correlation of the predicted
outcomes. The per-kind sum alone is this less the total correlations, so it
is never more (`totalCorrelation_nonneg`). -/
theorem horizonEFE_whole {T : ℕ} (hT : 0 < T) (π : Fin T → U) (C : ℕ → ∀ m, O m → ℝ)
    (hC : ∀ n m a, 0 < C n m a) :
    horizonEFE (L.whole F) hT π (fun k => prodMass (C k)) =
      ↑(∑ τ : Fin T,
        (∑ m, (L.kindRisk (rolloutState F (policySeq hT π) (τ.val + 1)) (C (τ.val + 1)) m +
            L.kindAmbiguity (rolloutState F (policySeq hT π) (τ.val + 1)) m) +
          L.totalCorrelation (rolloutState F (policySeq hT π) (τ.val + 1)))) := by
  unfold horizonEFE
  rw [coe_sum_ereal]
  exact Finset.sum_congr rfl fun τ _ => L.stepTerm_whole F _ _ C hC

/-- Planning from a belief commutes with taking the whole observation, so
`horizonEFE_whole` applies to the `G` that `Trial.expectedFreeEnergy` computes
from the belief under a policy (its census part; the novelty is subtracted
separately there). -/
theorem planningModel_whole (s : Belief S) :
    planningModel (L.whole F) s = L.whole (planningModel F s) := rfl

end Modal

/-! ## State factors -/

variable {N : Type*} [Fintype N] [DecidableEq N] {Sf : N → Type*} [∀ f, Fintype (Sf f)]
  [∀ f, DecidableEq (Sf f)] {Uf : N → Type*}

/-- Transitions and an initial distribution for each state factor. Each factor
moves under its own action and independently of the others. -/
structure Factored {N : Type*} (Sf : N → Type*) (Uf : N → Type*)
    [∀ f, Fintype (Sf f)] where
  B : ∀ f, Uf f → Sf f → Sf f → ℝ
  B_nonneg : ∀ f u s s', 0 ≤ B f u s s'
  B_rowsum : ∀ f u s, ∑ s', B f u s s' = 1
  D : ∀ f, Sf f → ℝ
  D_nonneg : ∀ f s, 0 ≤ D f s
  D_sum : ∀ f, ∑ s, D f s = 1

namespace Factored

variable (X : Factored Sf Uf)

/-- The transition of the whole state under one action per factor. -/
def jointB (u : ∀ f, Uf f) (s s' : ∀ f, Sf f) : ℝ :=
  prodMass (fun f => X.B f (u f) (s f)) s'

/-- The initial distribution of the whole state. -/
def jointD (s : ∀ f, Sf f) : ℝ := prodMass X.D s

/-- The forward model over whole states, with one action per factor and the
outcome kinds of `L`. The likelihood of each kind may depend on every
factor. -/
def forward (L : Modal (∀ f, Sf f) O) :
    ForwardModel (∀ f, Sf f) (∀ m, O m) (∀ f, Uf f) where
  B := X.jointB
  B_nonneg := fun u s s' => prodMass_nonneg (fun f a => X.B_nonneg f (u f) (s f) a) s'
  B_rowsum := fun u s => sum_prodMass _ fun f => X.B_rowsum f (u f) (s f)
  A := L.joint
  A_nonneg := L.joint_nonneg
  A_colsum := L.joint_sum
  q₀ := X.jointD
  q₀_nonneg := prodMass_nonneg X.D_nonneg
  q₀_sum := sum_prodMass _ X.D_sum

/-- The predicted state of one factor under a sequence of actions. -/
def rollout (π : ℕ → ∀ f, Uf f) : ℕ → ∀ f, Sf f → ℝ
  | 0 => X.D
  | n + 1 => fun f a' => ∑ a, X.B f (π n f) a a' * rollout π n f a

/-- The predicted whole state under a policy is the product of the predicted
states of the factors: prediction keeps the factors independent. -/
theorem rolloutState_forward (L : Modal (∀ f, Sf f) O) (π : ℕ → ∀ f, Uf f) (n : ℕ)
    (s : ∀ f, Sf f) :
    rolloutState (X.forward L) π n s = ∏ f, X.rollout π n f (s f) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [rolloutState_succ]
    simp_rw [ih]
    show ∑ z : ∀ f, Sf f, (∏ f, X.B f (π n f) (z f) (s f)) * ∏ f, X.rollout π n f (z f) = _
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun f a => X.B f (π n f) a (s f) * X.rollout π n f a)]
    rfl

end Factored

end DarkTower.AIF
