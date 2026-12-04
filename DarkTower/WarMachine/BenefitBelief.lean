import DarkTower.WarMachine.OutcomeModalities

/-!
# R1 as a belief over benefit rungs, carried and updated, entering G as a modality

**Superseded in part (2026-11-25, literature check):** carrying the *current* state in
Dirichlet counts is not the literature's form (counts are `d`, the prior over a trial's
initial state, Da Costa 2020 App. A.1). The state belief is now the slow level of a deep
temporal model, `R1DeepTemporal`. Still used from here: `Rung`, `climb`, `predictRung`,
`withRung`, `risk_with_rung`. See `~/notes/claude-14/causal/R1-literature-alignment-2026-11-25.md`.

Contract R1 (futon2 `docs/futon-aif-completeness.md`): "a belief distribution over
hidden state, carried across ticks, with mean *and* precision ... updated
tick-over-tick rather than recomputed."

What the running War Machine does (survey 2026-11-25,
`~/notes/claude-14/causal/R1-usage-in-WM-2026-11-25.md`): the belief that is carried
and updated (`futon2.aif.belief`, 417 stack sections) has no route into G, and the
belief G uses is a point mass rebuilt from current facts
(`SelectionGOverCascades`: `initial := point ...`), with no precision and no update.

This module states the replacement for one factor of the hidden state, the benefits
of the Cascade Live registry, and nothing else:

* the hidden state of a benefit is its rung (`Rung`, the reach side of the evidential
  ladder);
* R1 holds Dirichlet counts per benefit and rung: the mean is `belief`, the precision
  is `total`; counts are strictly positive, so no rung is ever certain;
* a policy that serves benefit `b` with reliability θ moves it up one rung with
  probability θ (`climb`); the predicted rung is `predictRung`, so the prediction
  depends on the policy (C516 measured Q(o|π) constant in π for the old belief);
* the benefit rung is a further outcome modality: joined to any lane's outcome
  prediction by `withRung`, its risk adds (`risk_with_rung`, from
  `OutcomeModalities.risk_prod`) when the prediction factorises;
* `observe` adds one count for the observed rung: the observed rung's mass rises,
  the precision rises by one, other benefits are untouched. R1 is carried, not
  recomputed.

One implementation (Joe, 2026-11-24/25): selection and execution use the same `R1`,
`predictRung` and `withRung`; the lanes differ only in their own outcome factor. Not
yet done here: making the rung a factor of `CandidateN`'s hidden state, so that B
acts on tokens and rungs jointly; this module states the factor at outcome level,
under the factorisation (mean-field) assumption that `risk_prod` needs.
-/

namespace DarkTower.WarMachine.BenefitBelief

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.OutcomeModalities

/-- The reach side of the evidential ladder, weakest first. -/
inductive Rung
  | none
  | available
  | used
  | witnessed
  | realised
  deriving DecidableEq, Fintype, Repr

instance : Inhabited Rung := ⟨.none⟩

/-- One rung up; the top rung stays. -/
def Rung.up : Rung → Rung
  | .none => .available
  | .available => .used
  | .used => .witnessed
  | .witnessed => .realised
  | .realised => .realised

theorem sum_rung (f : Rung → ℝ) :
    ∑ k, f k = f .none + f .available + f .used + f .witnessed + f .realised := by
  rw [show (Finset.univ : Finset Rung) =
      {Rung.none, .available, .used, .witnessed, .realised} from by decide]
  simp [Finset.sum_insert, add_assoc]

noncomputable section

variable {B : Type*}

/-- R1: Dirichlet counts over rungs, per benefit. -/
structure R1 (B : Type*) where
  counts : B → Rung → ℝ
  pos : ∀ b k, 0 < counts b k

/-- Precision of the belief about one benefit. -/
def total (r : R1 B) (b : B) : ℝ := ∑ k, r.counts b k

theorem total_pos (r : R1 B) (b : B) : 0 < total r b :=
  Finset.sum_pos (fun k _ => r.pos b k) Finset.univ_nonempty

/-- The belief about one benefit: the Dirichlet mean. -/
def belief (r : R1 B) (b : B) : ProbabilityKernel Unit Rung :=
  finiteKernel (fun _ k => r.counts b k / total r b)
    (fun _ k => div_nonneg (r.pos b k).le (total_pos r b).le)
    (fun _ => by rw [← Finset.sum_div]; exact div_self (total_pos r b).ne')

theorem belief_mass_pos (r : R1 B) (b : B) (k : Rung) : 0 < (belief r b).mass () k :=
  div_pos (r.pos b k) (total_pos r b)

/-- **The point mass G uses today is not an R1 belief.** Every rung keeps positive
mass under an R1 belief, so no R1 equals the point mass `SelectionGOverCascades`
starts from: the precision that the contract asks for is what rules it out. -/
theorem belief_ne_point (r : R1 B) (b : B) (k : Rung) : belief r b ≠ point k := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j, j ≠ k := by
    by_cases hk : k = .none
    · exact ⟨.available, by simp [hk]⟩
    · exact ⟨.none, fun e => hk e.symm⟩
  have hpos := belief_mass_pos r b j
  rw [h] at hpos
  simp [point, finiteKernel, hj] at hpos

/-- A policy serving the benefit with reliability θ moves it up one rung with
probability θ; the top rung stays. -/
def climb (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ProbabilityKernel Rung Rung :=
  finiteKernel
    (fun k k' => if k = .realised then (if k' = .realised then 1 else 0)
      else if k' = k.up then θ else if k' = k then 1 - θ else 0)
    (by intro k k'; show (0 : ℝ) ≤ ite _ _ _; split_ifs <;> linarith)
    (by intro k; cases k <;> simp [sum_rung, Rung.up])

/-- The predicted rung of benefit `b` under a policy that serves it with reliability θ. -/
def predictRung (r : R1 B) (b : B) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ProbabilityKernel Unit Rung :=
  push (belief r b) (climb θ h0 h1)

theorem predictRung_realised (r : R1 B) (b : B) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (predictRung r b θ h0 h1).mass () .realised =
      (belief r b).mass () .realised + θ * (belief r b).mass () .witnessed := by
  simp [predictRung, push, climb, finiteKernel, sum_rung, Rung.up]
  ring

/-- **The prediction depends on the policy.** Serving the benefit (θ > 0) raises the
predicted mass on the top rung above the current belief; with θ = 0 it is unchanged. -/
theorem serving_raises_realised (r : R1 B) (b : B) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hθ : 0 < θ) :
    (belief r b).mass () .realised < (predictRung r b θ h0 h1).mass () .realised := by
  rw [predictRung_realised]
  have := belief_mass_pos r b .witnessed
  nlinarith

theorem not_serving_keeps_realised (r : R1 B) (b : B) :
    (predictRung r b 0 le_rfl zero_le_one).mass () .realised =
      (belief r b).mass () .realised := by
  rw [predictRung_realised]; ring

/-- Join a lane's outcome prediction with the predicted rung (one more modality). -/
def withRung {O : Type*} [Fintype O] (q : ProbabilityKernel Unit O)
    (p : ProbabilityKernel Unit Rung) : ProbabilityKernel Unit (O × Rung) :=
  prodKernel q p

/-- With a factorised prediction, the rung modality adds its own risk to the lane's. -/
theorem risk_with_rung {O : Type*} [Fintype O] (q c : ProbabilityKernel Unit O)
    (p cR : ProbabilityKernel Unit Rung) (hq : admissible q c) (hp : admissible p cR) :
    riskSum (withRung q p) (prodKernel c cR) = riskSum q c + riskSum p cR :=
  risk_prod q c p cR hq hp

/-! ## Carry and update -/

variable [DecidableEq B]

/-- Observing benefit `b` at rung `k` adds one count there. -/
def observe (r : R1 B) (b : B) (k : Rung) : R1 B where
  counts := fun b' k' => if b' = b ∧ k' = k then r.counts b' k' + 1 else r.counts b' k'
  pos := by
    intro b' k'
    split_ifs
    · linarith [r.pos b' k']
    · exact r.pos b' k'

/-- Precision rises by one for the observed benefit. -/
theorem total_observe (r : R1 B) (b : B) (k : Rung) :
    total (observe r b k) b = total r b + 1 := by
  unfold total observe
  simp only [true_and]
  have h : ∀ x, (if x = k then r.counts b x + 1 else r.counts b x) =
      r.counts b x + (if x = k then 1 else 0) := by
    intro x; split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  simp

/-- Other benefits are untouched. -/
theorem observe_other (r : R1 B) (b b' : B) (k : Rung) (h : b' ≠ b) :
    belief (observe r b k) b' = belief r b' := by
  have hc : (observe r b k).counts b' = r.counts b' := by
    funext k'; simp [observe, h]
  unfold belief total
  simp only [hc]

/-- **Updated, not recomputed:** the observed rung's mass rises. -/
theorem observe_raises (r : R1 B) (b : B) (k : Rung) :
    (belief r b).mass () k < (belief (observe r b k) b).mass () k := by
  have hT := total_pos r b
  have hc := r.pos b k
  have hlt : r.counts b k < total r b := by
    unfold total
    have hk : ∃ j, j ≠ k := by
      by_cases h : k = .none
      · exact ⟨.available, by simp [h]⟩
      · exact ⟨.none, fun e => h e.symm⟩
    obtain ⟨j, hj⟩ := hk
    calc r.counts b k < r.counts b k + r.counts b j := by linarith [r.pos b j]
      _ = ∑ x ∈ {k, j}, r.counts b x := by
          rw [Finset.sum_pair (Ne.symm hj)]
      _ ≤ ∑ x, r.counts b x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => (r.pos b x).le)
  show r.counts b k / total r b <
    (observe r b k).counts b k / total (observe r b k) b
  rw [total_observe]
  simp only [observe, and_self, if_true]
  rw [div_lt_div_iff₀ hT (by linarith)]
  nlinarith

end
end DarkTower.WarMachine.BenefitBelief
