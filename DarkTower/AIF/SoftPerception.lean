import DarkTower.AIF.Smoothing

/-!
# Perception from soft outcomes, and a turn from any perception

A trial in `Turn` reads one observed outcome per step. In a deep model the
upper level reads, at each step, a non-negative vector over its outcomes
passed up by the level below, through the expected log likelihood
`Σ_o O(o)·ln A(o|s)` (Friston et al. 2017, deep temporal models, Fig. 2
eq. 2.a). This module states perception on such a stream by the same
recursion as `Turn`'s, proves that a stream of point masses gives exactly
`Turn`'s beliefs, `F` and turns, and states the second half of a turn (G,
the posterior over policies, precision, action) as a function of whatever
beliefs and `F` it is given.

## What is stated

* **Soft evidence** (`softLikelihood`, `softEvidence`, `softUpdate`), with
  the hard observation as the point-mass case (`softLikelihood_point`,
  `softUpdate_point`).
* **Soft perception** (`softBayes`, `Trial.softBeliefUnder`,
  `Trial.softFreeEnergy`), for anything read through any likelihood matrix
  `K`: a weighting over outcomes through `A`, or a belief about the lower
  level's first state through the paper's `D` (`Link.kernel`), which is the
  form of the paper's eq. 2.a. Perception depends on `K` and on what is read
  only through the likelihood they give (`softYields_congr`).
* **A turn from any perception** (`Trial.gFrom`, `posteriorFrom`,
  `precisionErrorFrom`, `SettledFrom`, `SelectsFrom`, `YieldsFrom`). `Turn`'s
  turn is this at `beliefUnder` and `freeEnergy` (`yields_iff_yieldsFrom`,
  by definition).
* **A hard observation is the case of a point mass**
  (`Trial.softBeliefUnder_point`, `Trial.softFreeEnergy_point`,
  `Trial.softYields_point`).

## What this module does not claim

* **The literature is followed where the reference code differs** (Joe,
  2026-12-13: "having a formalism that follows the literature is worth
  writing down"; "average of the log vs log of the average sounds like the
  code was maybe just a mistake not an intentional choice"). The paper's
  update (Fig. 2 eq. 2.a, read by eye from the PDF) uses the *expected log*
  likelihood `Σ_o O(o)·ln A(o|s)`; that is `softLikelihood`. The reference
  code takes the *log of the expected* likelihood, `ln Σ_o A(o|s)·O(o)`
  (`spm_MDP_VB_X.m:768–771`, `:834–835`); that is `meanLikelihood`, stated
  for comparison only. They agree on a certain outcome
  (`softLikelihood_point`, `meanLikelihood_point`), and for a distribution
  over outcomes the paper's is never the larger
  (`softLikelihood_le_meanLikelihood`).
* What is read is not required to sum to 1, and what the reference passes
  up is not normalised (`:655`). With the paper's reading a scale `k` on the
  vector raises the likelihood to the power `k`, which is not a constant
  across policies. A stream that is to be read as the paper intends should
  be a distribution at each step; that is not enforced here.
* The soft `F` is the exact surprise for the likelihood read this way.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

/-! ## Soft evidence -/

section Soft

variable {S O : Type*} [Fintype S] [Fintype O]

/-- **The likelihood of a soft outcome**, as the literature gives it: the
exponential of the expected log likelihood, `exp(Σ_o O(o)·ln A(o|s))`, that
is `Π_o A(o|s)^{O(o)}` (Friston et al. 2017, deep temporal models, Fig. 2
eq. 2.a, where it appears as the term `ln D·s`). An outcome with weight 0
contributes the factor 1 whatever `A` is. -/
noncomputable def softLikelihood (A : S → O → ℝ) (Ou : O → ℝ) (s : S) : ℝ :=
  ∏ o, A s o ^ Ou o

omit [Fintype S] in
theorem softLikelihood_nonneg (A : S → O → ℝ) (Ou : O → ℝ) (hA : ∀ s o, 0 ≤ A s o) (s : S) :
    0 ≤ softLikelihood A Ou s :=
  Finset.prod_nonneg fun o _ => Real.rpow_nonneg (hA s o) _

/-- The reference code's reading of a soft outcome, the expected likelihood
`Σ_o A(o|s)·O(o)` (`spm_MDP_VB_X.m:768–771`). Stated for comparison; nothing
in these modules is built on it. -/
def meanLikelihood (A : S → O → ℝ) (Ou : O → ℝ) (s : S) : ℝ := ∑ o, A s o * Ou o

omit [Fintype S] in
/-- On a certain outcome the code's reading is `A(o|s)` too. -/
theorem meanLikelihood_point [DecidableEq O] (A : S → O → ℝ) (o : O) (s : S) :
    meanLikelihood A (fun o' => if o' = o then 1 else 0) s = A s o := by
  simp [meanLikelihood]
omit [Fintype S] in
/-- **The two readings compared**: for a distribution over outcomes the
paper's reading is never larger than the code's (the weighted inequality of
geometric and arithmetic means; Jensen's inequality for the logarithm). -/
theorem softLikelihood_le_meanLikelihood (A : S → O → ℝ) (Ou : O → ℝ)
    (hA : ∀ s o, 0 ≤ A s o) (hO : ∀ o, 0 ≤ Ou o) (hsum : ∑ o, Ou o = 1) (s : S) :
    softLikelihood A Ou s ≤ meanLikelihood A Ou s := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ Ou (fun o => A s o)
    (fun o _ => hO o) hsum (fun o _ => hA s o)
  simpa [softLikelihood, meanLikelihood, mul_comm] using h

/-- The evidence of a soft outcome under a prior over states. -/
noncomputable def softEvidence (A : S → O → ℝ) (Ou : O → ℝ) (prior : S → ℝ) : ℝ :=
  ∑ s, softLikelihood A Ou s * prior s

open Classical in
/-- The update on a soft outcome, or `none` when its evidence is zero. -/
noncomputable def softUpdate (A : S → O → ℝ) (Ou : O → ℝ) (prior : S → ℝ) :
    Option (S → ℝ) :=
  if softEvidence A Ou prior = 0 then none
  else some fun s => softLikelihood A Ou s * prior s / softEvidence A Ou prior

/-- On a certain outcome the soft likelihood is `A(o|s)`. -/
theorem softLikelihood_point [DecidableEq O] (A : S → O → ℝ) (o : O) (s : S) :
    softLikelihood A (fun o' => if o' = o then 1 else 0) s = A s o := by
  have h : ∀ o', A s o' ^ (if o' = o then (1 : ℝ) else 0) = if o' = o then A s o' else 1 :=
    fun o' => by split_ifs <;> simp
  simp [softLikelihood, h]

/-- A soft update, where defined, is a distribution when its inputs are
non-negative. -/
theorem softUpdate_sum (A : S → O → ℝ) (Ou : O → ℝ) (prior : S → ℝ) {q : S → ℝ}
    (h : softUpdate A Ou prior = some q) : ∑ s, q s = 1 := by
  classical
  unfold softUpdate at h
  split_ifs at h with h0
  cases h
  rw [← Finset.sum_div]
  exact div_self h0

/-- **A hard observation is the soft update on a point mass**: it is the
census's exact update on that outcome. -/
theorem softUpdate_point [DecidableEq S] [DecidableEq O] (A : S → O → ℝ)
    (B : S → S → ℝ) (o : O) (sPrev : S → ℝ) :
    softUpdate A (fun o' => if o' = o then 1 else 0) (predictedState B sPrev) =
      exactUpdate A B o sPrev := by
  classical
  have hE : softEvidence A (fun o' => if o' = o then 1 else 0) (predictedState B sPrev) =
      observationProbability A B o sPrev := by
    simp [softEvidence, softLikelihood_point, observationProbability]
  unfold softUpdate exactUpdate
  rw [hE]
  simp only [softLikelihood_point]

end Soft

/-! ## The soft update as a belief -/

section SoftBelief

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

omit [DecidableEq S] [DecidableEq O] in
theorem softUpdate_nonneg (A : S → O → ℝ) (Ou : O → ℝ) (prior : S → ℝ)
    (hA : ∀ s o, 0 ≤ A s o) (hp : ∀ s, 0 ≤ prior s) {q : S → ℝ}
    (h : softUpdate A Ou prior = some q) (s : S) : 0 ≤ q s := by
  classical
  have hL : ∀ z, 0 ≤ softLikelihood A Ou z := softLikelihood_nonneg A Ou hA
  unfold softUpdate at h
  split_ifs at h with h0
  cases h
  exact div_nonneg (mul_nonneg (hL s) (hp s))
    (Finset.sum_nonneg fun z _ => mul_nonneg (hL z) (hp z))

omit [DecidableEq S] in
theorem Belief.ext_p {a b : Belief S} (h : a.p = b.p) : a = b := by
  cases a; cases b; cases h; rfl

omit [DecidableEq S] in
theorem Belief.option_ext {a b : Option (Belief S)}
    (h : a.map (·.p) = b.map (·.p)) : a = b := by
  match a, b, h with
  | none, none, _ => rfl
  | some a, some b, h =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact congrArg some (Belief.ext_p h)
  | none, some _, h => simp at h
  | some _, none, h => simp at h

omit [DecidableEq S] in
/-- The soft update depends on the likelihood matrix and on what is read only
through the likelihood they give each state. -/
theorem softUpdate_congr {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (K : S → Ω → ℝ)
    (K' : S → Ω' → ℝ) (ξ : Ω → ℝ) (ξ' : Ω' → ℝ) (prior : S → ℝ)
    (h : ∀ s, softLikelihood K ξ s = softLikelihood K' ξ' s) :
    softUpdate K ξ prior = softUpdate K' ξ' prior := by
  unfold softUpdate softEvidence
  simp only [h]

/-- The update on something read softly, returning a `Belief`. `K` is the
likelihood matrix through which it is read and `ξ` what is read: a weighting
over outcomes read through `A`, or, as in the paper's Fig. 2, a belief about
the lower level's first state read through `D`. -/
noncomputable def softBayes {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ)
    (hK : ∀ s ω, 0 ≤ K s ω) (B : S → S → ℝ) (hB : ∀ s s', 0 ≤ B s s') (ξ : Ω → ℝ)
    (s : Belief S) : Option (Belief S) :=
  (softUpdate K ξ (predictedState B s.p)).pmap
    (fun q hq => ⟨q,
      softUpdate_nonneg K ξ _ hK (predictedState_nonneg B s.p hB s.nonneg) hq,
      softUpdate_sum K ξ _ hq⟩)
    (fun _ hq => hq)

theorem softBayes_p {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ)
    (hK : ∀ s ω, 0 ≤ K s ω) (B : S → S → ℝ) (hB : ∀ s s', 0 ≤ B s s') (ξ : Ω → ℝ)
    (s : Belief S) :
    (softBayes K hK B hB ξ s).map (·.p) = softUpdate K ξ (predictedState B s.p) := by
  unfold softBayes
  rw [Option.map_pmap]
  simp

theorem softBayes_congr {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (K : S → Ω → ℝ)
    (hK : ∀ s ω, 0 ≤ K s ω) (K' : S → Ω' → ℝ) (hK' : ∀ s ω, 0 ≤ K' s ω) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (ξ : Ω → ℝ) (ξ' : Ω' → ℝ) (s : Belief S)
    (h : ∀ z, softLikelihood K ξ z = softLikelihood K' ξ' z) :
    softBayes K hK B hB ξ s = softBayes K' hK' B hB ξ' s := by
  apply Belief.option_ext
  rw [softBayes_p, softBayes_p]
  exact softUpdate_congr K K' ξ ξ' _ h

/-- A stream of certain outcomes. -/
def pointStream (o : ℕ → O) : ℕ → O → ℝ := fun t o' => if o' = o t then 1 else 0

omit [Fintype O] in
theorem pointStream_nonneg (o : ℕ → O) (t : ℕ) (o' : O) : 0 ≤ pointStream o t o' := by
  unfold pointStream; split_ifs <;> norm_num

/-- On a certain outcome the soft update is the census update. -/
theorem softBayes_point (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (o : ℕ → O) (t : ℕ) (s : Belief S) :
    softBayes M.A M.A_nonneg B hB (pointStream o t) s =
      bayesUpdate M B hB (o t) s := by
  apply Belief.option_ext
  rw [softBayes_p, bayesUpdate_p, exactBeliefUpdate_def]
  exact softUpdate_point M.A B (o t) s.p

end SoftBelief

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T)

/-! ## A turn from any perception -/

section From

variable (bel : Policy U T → ℕ → Option (Belief S)) (F : Policy U T → ℕ → EReal)

/-- `G(π)` at step `t` from the belief given for `π`. -/
noncomputable def gFrom (π : Policy U T) (t : ℕ) : EReal :=
  match bel π t with
  | some s =>
    if ht : t < T then
      DarkTower.AIF.expectedFreeEnergy (planningModel x.gen.model s)
        (Nat.sub_pos_of_lt ht) (restOfPolicy π t) (x.gen.C.shift t) -
        ↑(x.noveltyFrom s π t ht)
    else 0
  | none => ⊤

variable [Fintype U]

/-- The posterior over policies `σ(ln E − F − γG)` from the given beliefs and
`F`. -/
noncomputable def posteriorFrom (β : PolicyTemperature) (t : ℕ) (π : Policy U T) : ENNReal :=
  extendedPolicyPosterior β x.gen.E (fun p => F p t) (fun p => x.gFrom bel p t) π

/-- The prior over policies `σ(ln E − γG)`. -/
noncomputable def priorFrom (β : PolicyTemperature) (t : ℕ) (π : Policy U T) : ENNReal :=
  extendedPolicyPosterior β x.gen.E (fun _ => 0) (fun p => x.gFrom bel p t) π

/-- The precision error `(β_prior − β) + (π − π₀)·G`. -/
noncomputable def precisionErrorFrom (β : PolicyTemperature) (t : ℕ) : ℝ :=
  x.betaPrior.beta - β.beta +
    ∑ π : Policy U T, ((x.posteriorFrom bel F β t π).toReal -
      (x.priorFrom bel β t π).toReal) * (x.gFrom bel π t).toReal

def SettledFrom (β : PolicyTemperature) (t : ℕ) : Prop :=
  x.precisionErrorFrom bel F β t = 0

variable [DecidableEq U]

noncomputable def actionMassFrom (β : PolicyTemperature) (t : ℕ) (ht : t < T) (u : U) :
    ENNReal :=
  ∑ π : Policy U T, if π ⟨t, ht⟩ = u then x.posteriorFrom bel F β t π else 0

def SelectsFrom (β : PolicyTemperature) (t : ℕ) (ht : t < T) (u : U) : Prop :=
  ∀ u' : U, x.actionMassFrom bel F β t ht u' ≤ x.actionMassFrom bel F β t ht u

/-- A result of turn `t` from the given beliefs and `F`. -/
def YieldsFrom (t : ℕ) (ht : t < T) (r : TurnOutput U) : Prop :=
  x.SettledFrom bel F r.temperature t ∧ x.SelectsFrom bel F r.temperature t ht r.action

end From

/-- `Turn`'s `G` is `gFrom` at `beliefUnder`. -/
theorem expectedFreeEnergy_eq_gFrom (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    x.expectedFreeEnergy o π t = x.gFrom (x.beliefUnder o) π t := rfl

/-- **`Turn`'s turn is the turn from its own perception.** -/
theorem yields_iff_yieldsFrom [Fintype U] [DecidableEq U] (o : ℕ → O) (t : ℕ) (ht : t < T)
    (r : TurnOutput U) :
    x.Yields o t ht r ↔ x.YieldsFrom (x.beliefUnder o) (x.freeEnergy o) t ht r := Iff.rfl

/-! ## Soft perception -/

section SoftPerception

variable {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)

/-- The belief under `π` after reading `ξ 0 … ξ t` through `K`. -/
noncomputable def softBeliefUnder (π : Policy U T) : ℕ → Option (Belief S)
  | 0 => softBayes K hK noTransition noTransition_nonneg (ξ 0)
      (initialBeliefAsBelief x.gen.model)
  | t + 1 => (softBeliefUnder π t).bind fun s =>
      softBayes K hK (x.gen.model.B (x.actionAt π t))
        (x.gen.model.B_nonneg _) (ξ (t + 1)) s

/-- One summand of `F(π)` on soft outcomes: the census free energy with the
likelihood `softLikelihood K (ξ τ)`. -/
noncomputable def softStepFreeEnergy (π : Policy U T) : ℕ → EReal
  | 0 =>
    match x.softBeliefUnder K hK ξ π 0 with
    | some s' => variationalFreeEnergy (fun z => softLikelihood K (ξ 0) z)
        (predictedState noTransition x.gen.model.q₀) s'.p
    | none => ⊤
  | t + 1 =>
    match x.softBeliefUnder K hK ξ π t, x.softBeliefUnder K hK ξ π (t + 1) with
    | some s, some s' =>
      variationalFreeEnergy (fun z => softLikelihood K (ξ (t + 1)) z)
        (predictedState (x.gen.model.B (x.actionAt π t)) s.p) s'.p
    | _, _ => ⊤

/-- `F(π)` at turn `t` on `ξ 0 … ξ t` read through `K`. -/
noncomputable def softFreeEnergy (π : Policy U T) : ℕ → EReal
  | 0 => x.softStepFreeEnergy K hK ξ π 0
  | t + 1 => softFreeEnergy π t + x.softStepFreeEnergy K hK ξ π (t + 1)

/-- A result of turn `t` on soft outcomes. -/
def SoftYields [Fintype U] [DecidableEq U] (t : ℕ) (ht : t < T) (r : TurnOutput U) : Prop :=
  x.YieldsFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) t ht r

end SoftPerception

/-! ## A hard observation is the case of a point mass -/

theorem softBeliefUnder_point (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream o) π t = x.beliefUnder o π t := by
  induction t with
  | zero => exact softBayes_point _ _ _ o 0 _
  | succ t ih =>
    simp only [softBeliefUnder, beliefUnder, ih]
    congr 1
    funext s
    exact softBayes_point _ _ _ o (t + 1) s

omit [DecidableEq S] in
theorem softLikelihood_pointStream (A : S → O → ℝ) (o : ℕ → O) (t : ℕ) :
    (fun z => softLikelihood A (pointStream o t) z) = fun z => A z (o t) := by
  funext z
  exact softLikelihood_point A (o t) z

theorem softStepFreeEnergy_point (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    x.softStepFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o) π t =
      x.stepFreeEnergy o π t := by
  cases t with
  | zero =>
    simp only [softStepFreeEnergy, stepFreeEnergy, softBeliefUnder_point,
      softLikelihood_pointStream]
    cases x.beliefUnder o π 0 <;> rfl
  | succ t =>
    simp only [softStepFreeEnergy, stepFreeEnergy, softBeliefUnder_point,
      softLikelihood_pointStream]
    cases x.beliefUnder o π t <;> cases x.beliefUnder o π (t + 1) <;> rfl

theorem softFreeEnergy_point (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o) π t = x.freeEnergy o π t := by
  induction t with
  | zero => exact x.softStepFreeEnergy_point o π 0
  | succ t ih =>
    simp only [softFreeEnergy, freeEnergy, ih, softStepFreeEnergy_point]

/-- Soft perception depends on the likelihood matrix and on what is read only
through the likelihood they give each state at each step. -/
theorem softBeliefUnder_congr {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (K : S → Ω → ℝ)
    (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ) (K' : S → Ω' → ℝ) (hK' : ∀ s ω, 0 ≤ K' s ω)
    (ξ' : ℕ → Ω' → ℝ) (h : ∀ t z, softLikelihood K (ξ t) z = softLikelihood K' (ξ' t) z)
    (π : Policy U T) (t : ℕ) :
    x.softBeliefUnder K hK ξ π t = x.softBeliefUnder K' hK' ξ' π t := by
  induction t with
  | zero => exact softBayes_congr _ _ _ _ _ _ _ _ _ (h 0)
  | succ t ih =>
    simp only [softBeliefUnder, ih]
    congr 1
    funext s
    exact softBayes_congr _ _ _ _ _ _ _ _ _ (h (t + 1))

theorem softFreeEnergy_congr {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (K : S → Ω → ℝ)
    (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ) (K' : S → Ω' → ℝ) (hK' : ∀ s ω, 0 ≤ K' s ω)
    (ξ' : ℕ → Ω' → ℝ) (h : ∀ t z, softLikelihood K (ξ t) z = softLikelihood K' (ξ' t) z)
    (π : Policy U T) (t : ℕ) :
    x.softFreeEnergy K hK ξ π t = x.softFreeEnergy K' hK' ξ' π t := by
  have hb : x.softBeliefUnder K hK ξ = x.softBeliefUnder K' hK' ξ' := by
    funext π t; exact x.softBeliefUnder_congr K hK ξ K' hK' ξ' h π t
  have hl : ∀ t, (fun z => softLikelihood K (ξ t) z) = fun z => softLikelihood K' (ξ' t) z :=
    fun t => funext (h t)
  have hstep : ∀ t, x.softStepFreeEnergy K hK ξ π t = x.softStepFreeEnergy K' hK' ξ' π t := by
    intro t
    cases t with
    | zero => simp only [softStepFreeEnergy, hb, hl]
    | succ t => simp only [softStepFreeEnergy, hb, hl]
  induction t with
  | zero => exact hstep 0
  | succ t ih => simp only [softFreeEnergy, ih, hstep]

/-- A soft turn depends on the likelihood matrix and on what is read only
through the likelihood they give. -/
theorem softYields_congr [Fintype U] [DecidableEq U] {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ) (K' : S → Ω' → ℝ)
    (hK' : ∀ s ω, 0 ≤ K' s ω) (ξ' : ℕ → Ω' → ℝ)
    (h : ∀ t z, softLikelihood K (ξ t) z = softLikelihood K' (ξ' t) z)
    (t : ℕ) (ht : t < T) (r : TurnOutput U) :
    x.SoftYields K hK ξ t ht r ↔ x.SoftYields K' hK' ξ' t ht r := by
  have hb : x.softBeliefUnder K hK ξ = x.softBeliefUnder K' hK' ξ' := by
    funext π t; exact x.softBeliefUnder_congr K hK ξ K' hK' ξ' h π t
  have hF : x.softFreeEnergy K hK ξ = x.softFreeEnergy K' hK' ξ' := by
    funext π t; exact x.softFreeEnergy_congr K hK ξ K' hK' ξ' h π t
  unfold SoftYields
  rw [hb, hF]

/-- **On certain outcomes a soft turn is `Turn`'s turn.** -/
theorem softYields_point [Fintype U] [DecidableEq U] (o : ℕ → O) (t : ℕ) (ht : t < T)
    (r : TurnOutput U) :
    x.SoftYields x.gen.model.A x.gen.model.A_nonneg (pointStream o) t ht r ↔ x.Yields o t ht r := by
  have hb : x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream o) = x.beliefUnder o := by
    funext π t; exact x.softBeliefUnder_point o π t
  have hF : x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o) = x.freeEnergy o := by
    funext π t; exact x.softFreeEnergy_point o π t
  unfold SoftYields
  rw [hb, hF]
  exact (x.yields_iff_yieldsFrom o t ht r).symm

end Trial

end DarkTower.AIF
