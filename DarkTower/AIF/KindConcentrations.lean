import DarkTower.AIF.Forgetting
import DarkTower.AIF.LikelihoodPrecision

/-!
# Stopping and forgetting with several kinds of outcome

Diagram queue DQ11, criterion `r54 Q2 step 2`.  `KindConcentrations` adds
transition, first-state and habit counts to `KindCounts`.  Its trial reads
all of those counts, uses the existing likelihood precision, and is used
with `Trial.Stopped`.  `learnForgetting` forgets each table once and adds
the sufficient statistics of the stopped run.

The learned tables are positive.  At rate one the per-kind likelihood and
preference tables are `KindCounts.learn`; for one kind, every table has the
same entrywise formula as `Concentrations.learnForgetting`.
`learnStopped` supplies the state, transition and posterior statistics from
an actual stopped run at its stopping temperature and stopping step.

## Declared

* There is one forgetting rate per table, shared across kinds, following
  the reference's single forgetting parameter.  Per-kind rates are a later
  extension.
* Whether novelty and learning are made precise is the choice already made
  by `KindCounts.trialζ`; this module does not change it.
* With one kind at precision one, `trialζ` and `oneKind.trialOf` have the
  same tables but different observation types: `Unit → O` and `O`.  They
  become the same only after transport through evaluation at `()`; literal
  equality is not a well-typed statement and is not asserted here.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision
open Modalities

universe u

variable {S M U : Type*} {O : M → Type u} [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] [∀ m, Fintype (O m)] {T : ℕ}

/-- Per-kind likelihood and preference counts, together with the transition,
first-state and habit counts of a complete generative model. -/
structure KindConcentrations (S : Type*) {M : Type*} (O : M → Type u) (U : Type*) (T : ℕ) where
  kinds : KindCounts S O
  b : U → S → S → ℝ
  b_pos : ∀ u s s', 0 < b u s s'
  d : S → ℝ
  d_pos : ∀ s, 0 < d s
  e : Habit (Policy U T)

namespace KindConcentrations

variable (c : KindConcentrations S O U T)

/-- Replace a forward model's transition and first-state distributions by
the ones read from these counts.  Its likelihood is retained only because
`ForwardModel` carries one; the kinds trial replaces it. -/
noncomputable def forward {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] [Nonempty S]
    (F : ForwardModel S O₀ U) : ForwardModel S O₀ U where
  A := F.A
  A_nonneg := F.A_nonneg
  A_colsum := F.A_colsum
  B := fun u s s' => c.b u s s' / ∑ z, c.b u s z
  B_nonneg := fun u s s' => div_nonneg (c.b_pos u s s').le
    (Finset.sum_nonneg fun z _ => (c.b_pos u s z).le)
  B_rowsum := fun u s => by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun z _ => c.b_pos u s z) Finset.univ_nonempty).ne'
  q₀ := fun s => c.d s / ∑ z, c.d z
  q₀_nonneg := fun s => div_nonneg (c.d_pos s).le
    (Finset.sum_nonneg fun z _ => (c.d_pos z).le)
  q₀_sum := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun z _ => c.d_pos z) Finset.univ_nonempty).ne'

/-- The kinds trial at precision `ζ`, with transitions, initial state and
habit read from these counts. -/
noncomputable def trialζ [∀ m, DecidableEq (O m)] [∀ m, Nonempty (O m)]
    {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] [Nonempty S]
    (ζ : M → S → ℝ) (F : ForwardModel S O₀ U) (β : PolicyTemperature) (hT : 0 < T) :
    Trial S (∀ m, O m) U T :=
  c.kinds.trialζ ζ (c.forward F) c.e β hT

/-- This is `KindCounts.trialζ` with the transition, first-state and habit
arguments read from `KindConcentrations`. -/
theorem trialζ_eq_kindCounts [∀ m, DecidableEq (O m)] [∀ m, Nonempty (O m)]
    {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] [Nonempty S]
    (ζ : M → S → ℝ) (F : ForwardModel S O₀ U) (β : PolicyTemperature) (hT : 0 < T) :
    c.trialζ ζ F β hT = c.kinds.trialζ ζ (c.forward F) c.e β hT := rfl

/-- Forget once and add the sufficient statistics of steps `0 … n`.
`N` is the transition statistic and `q` the final policy posterior. -/
def learnForgetting [Fintype U] (ρ : ForgetRates) (n : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (ℓ : ℕ → ∀ m, O m → ℝ) (hℓ : ∀ τ m o, 0 ≤ ℓ τ m o)
    (X : ℕ → S → ℝ) (hX : ∀ τ s, 0 ≤ X τ s)
    (N : U → S → S → ℝ) (hN : ∀ u s s', 0 ≤ N u s s')
    (q : Policy U T → ℝ) (hq : ∀ π, 0 ≤ q π) : KindConcentrations S O U T where
  kinds := {
    a := fun m s o => ρ.a.val * c.kinds.a m s o +
      η * ∑ τ ∈ Finset.range (n + 1), ℓ τ m o * X τ s
    a_pos := fun m s o => add_pos_of_pos_of_nonneg (mul_pos ρ.a.pos (c.kinds.a_pos m s o))
      (mul_nonneg hη (Finset.sum_nonneg fun τ _ => mul_nonneg (hℓ τ m o) (hX τ s)))
    c := fun m o => ρ.c.val * c.kinds.c m o + η * ∑ τ ∈ Finset.range (n + 1), ℓ τ m o
    c_pos := fun m o => add_pos_of_pos_of_nonneg (mul_pos ρ.c.pos (c.kinds.c_pos m o))
      (mul_nonneg hη (Finset.sum_nonneg fun τ _ => hℓ τ m o)) }
  b := fun u s s' => ρ.b.val * c.b u s s' + η * N u s s'
  b_pos := fun u s s' => add_pos_of_pos_of_nonneg (mul_pos ρ.b.pos (c.b_pos u s s'))
    (mul_nonneg hη (hN u s s'))
  d := fun s => ρ.d.val * c.d s + X 0 s
  d_pos := fun s => add_pos_of_pos_of_nonneg (mul_pos ρ.d.pos (c.d_pos s)) (hX 0 s)
  e := ⟨fun π => ρ.e.val * c.e.weight π + η * q π,
    fun π => add_nonneg (mul_nonneg ρ.e.pos.le (c.e.nonneg π)) (mul_nonneg hη (hq π))⟩

/-- **What a stopped kinds trial learns**: forgetting once, with state
estimates, transition statistics and the policy posterior taken from the
actual stopped run at its stop temperature and stop step.  The received
vectors are parameters because the stopped run records whole observations;
hard point vectors and partial per-kind vectors are different record-side
readings of that observation stream. -/
noncomputable def learnStopped [Fintype U] [DecidableEq U]
    [∀ m, DecidableEq (O m)] [∀ m, Nonempty (O m)]
    {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] [Nonempty S]
    (ζ : M → S → ℝ) (F : ForwardModel S O₀ U) (β : PolicyTemperature) (hT : 0 < T)
    {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
    (ξ : ℕ → Ω → ℝ) {test : (S → ℝ) → Prop}
    (h : (c.trialζ ζ F β hT).Stopped K hK ξ test)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (ℓ : ℕ → ∀ m, O m → ℝ) (hℓ : ∀ τ m o, 0 ≤ ℓ τ m o) :
    KindConcentrations S O U T :=
  c.learnForgetting ρ h.stop η hη ℓ hℓ
    ((c.trialζ ζ F β hT).softStateEstimateUpTo K hK ξ h.stopTemperature h.stop)
    ((c.trialζ ζ F β hT).softStateEstimateUpTo_nonneg K hK ξ h.stopTemperature h.stop)
    ((c.trialζ ζ F β hT).softTransitionCountUpTo K hK ξ h.stopTemperature h.stop)
    ((c.trialζ ζ F β hT).softTransitionCountUpTo_nonneg K hK ξ h.stopTemperature h.stop)
    ((c.trialζ ζ F β hT).softPosteriorAt K hK ξ h.stopTemperature h.stop)
    ((c.trialζ ζ F β hT).softPosteriorAt_nonneg K hK ξ h.stopTemperature h.stop)

@[simp] theorem learnStopped_a [Fintype U] [DecidableEq U]
    [∀ m, DecidableEq (O m)] [∀ m, Nonempty (O m)]
    {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] [Nonempty S]
    (ζ : M → S → ℝ) (F : ForwardModel S O₀ U) (β : PolicyTemperature) (hT : 0 < T)
    {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
    (ξ : ℕ → Ω → ℝ) {test : (S → ℝ) → Prop}
    (h : (c.trialζ ζ F β hT).Stopped K hK ξ test)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (ℓ : ℕ → ∀ m, O m → ℝ) (hℓ : ∀ τ m o, 0 ≤ ℓ τ m o) (m s o) :
    (c.learnStopped ζ F β hT K hK ξ h ρ η hη ℓ hℓ).kinds.a m s o =
      ρ.a.val * c.kinds.a m s o + η * ∑ τ ∈ Finset.range (h.stop + 1),
        ℓ τ m o * (c.trialζ ζ F β hT).softStateEstimateUpTo K hK ξ
          h.stopTemperature h.stop τ s := rfl

@[simp] theorem learnForgetting_a [Fintype U] (ρ : ForgetRates) (n : ℕ) (η : ℝ) (hη)
    (ℓ) (hℓ) (X) (hX) (N) (hN) (q) (hq) (m s o) :
    (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).kinds.a m s o =
      ρ.a.val * c.kinds.a m s o + η * ∑ τ ∈ Finset.range (n + 1), ℓ τ m o * X τ s := rfl

@[simp] theorem learnForgetting_c [Fintype U] (ρ : ForgetRates) (n : ℕ) (η : ℝ) (hη)
    (ℓ) (hℓ) (X) (hX) (N) (hN) (q) (hq) (m o) :
    (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).kinds.c m o =
      ρ.c.val * c.kinds.c m o + η * ∑ τ ∈ Finset.range (n + 1), ℓ τ m o := rfl

/-- Every learned count remains positive (the habit remains nonnegative). -/
theorem learnForgetting_pos [Fintype U] (ρ : ForgetRates) (n : ℕ) (η : ℝ) (hη)
    (ℓ) (hℓ) (X) (hX) (N) (hN) (q) (hq) :
    (∀ m s o, 0 < (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).kinds.a m s o) ∧
    (∀ m o, 0 < (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).kinds.c m o) ∧
    (∀ u s s', 0 < (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).b u s s') ∧
    (∀ s, 0 < (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).d s) ∧
    (∀ π, 0 ≤ (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).e.weight π) :=
  ⟨(c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).kinds.a_pos,
    (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).kinds.c_pos,
    (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).b_pos,
    (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).d_pos,
    (c.learnForgetting ρ n η hη ℓ hℓ X hX N hN q hq).e.nonneg⟩

/-- At rate one, the likelihood table is exactly `KindCounts.learn`. -/
theorem learnForgetting_one_a [Fintype U] (n : ℕ) (η : ℝ) (hη)
    (ℓ) (hℓ) (X) (hX) (N) (hN) (q) (hq) :
    (c.learnForgetting ForgetRates.one n η hη ℓ hℓ X hX N hN q hq).kinds.a =
      (c.kinds.learn n η hη ℓ hℓ X hX).a := by
  funext m s o
  simp [learnForgetting, ForgetRates.one, ForgetRate.one, KindCounts.learn]

/-- At rate one, the preference table is exactly `KindCounts.learn`. -/
theorem learnForgetting_one_c [Fintype U] (n : ℕ) (η : ℝ) (hη)
    (ℓ) (hℓ) (X) (hX) (N) (hN) (q) (hq) :
    (c.learnForgetting ForgetRates.one n η hη ℓ hℓ X hX N hN q hq).kinds.c =
      (c.kinds.learn n η hη ℓ hℓ X hX).c := by
  funext m o
  simp [learnForgetting, ForgetRates.one, ForgetRate.one, KindCounts.learn]

section OneKind

variable {O₁ : Type*} [Fintype O₁] [DecidableEq O₁]
  (c₁ : KindConcentrations S (fun _ : Unit => O₁) U T)

/-- Forgetting the singleton kind index gives ordinary concentrations. -/
def oneKind : Concentrations S O₁ U T where
  a := ⟨fun o s => c₁.kinds.a () s o, fun o s => c₁.kinds.a_pos () s o⟩
  b := c₁.b
  b_pos := c₁.b_pos
  c := c₁.kinds.c ()
  c_pos := c₁.kinds.c_pos ()
  d := c₁.d
  d_pos := c₁.d_pos
  e := c₁.e

/-- **With one kind, all five learned tables agree entrywise with
`Concentrations.learnForgetting`.** -/
theorem oneKind_learnForgetting_tables [Fintype U] [DecidableEq U] [Nonempty S] [Nonempty O₁]
    (ρ : ForgetRates) (x : Trial S O₁ U T) (η : ℝ) (hη : 0 ≤ η)
    {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
    (ξ : ℕ → Ω → ℝ) (ℓ : ℕ → O₁ → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)
    (β : PolicyTemperature) (n : ℕ) :
    let X := x.softStateEstimateUpTo K hK ξ β n
    let N := x.softTransitionCountUpTo K hK ξ β n
    let q := x.softPosteriorAt K hK ξ β n
    let ck := c₁.learnForgetting ρ n η hη (fun t _ => ℓ t) (fun t _ => hℓ t)
      X (x.softStateEstimateUpTo_nonneg K hK ξ β n)
      N (x.softTransitionCountUpTo_nonneg K hK ξ β n)
      q (x.softPosteriorAt_nonneg K hK ξ β n)
    let co := c₁.oneKind.learnForgetting ρ x η hη K hK ξ ℓ hℓ β n
    (∀ s o, ck.kinds.a () s o = co.a.conc o s) ∧
    (∀ o, ck.kinds.c () o = co.c o) ∧
    (∀ u s s', ck.b u s s' = co.b u s s') ∧
    (∀ s, ck.d s = co.d s) ∧
    (∀ π, ck.e.weight π = co.e.weight π) := by
  dsimp only
  refine ⟨?_, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  intro s o
  change ρ.a.val * c₁.kinds.a () s o + η *
      ∑ τ ∈ Finset.range (n + 1), ℓ τ o * x.softStateEstimateUpTo K hK ξ β n τ s =
    (DirichletLearning.accumulate (c₁.oneKind.forget ρ).a
      (x.softPairsUpTo K hK ξ ℓ β n η)
      (x.softPairsUpTo_nonneg K hK ξ ℓ hℓ β n η hη)).conc o s
  rw [DirichletLearning.accumulate_conc]
  unfold Trial.softPairsUpTo
  rw [List.map_ofFn, List.sum_ofFn, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range
      (fun τ => η * (ℓ τ o * x.softStateEstimateUpTo K hK ξ β n τ s))]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => by simp [Function.comp]; ring

end OneKind

end KindConcentrations

end DarkTower.AIF
