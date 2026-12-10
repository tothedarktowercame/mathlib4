import DarkTower.WarMachine.CascadeCoApplyGNovelty
import DarkTower.WarMachine.PreferenceSurpriseUncertain
import DarkTower.WarMachine.SelectionGainModality

/-!
# G′: planning by the chance the wants are met

Proposal: `~/notes/claude-14/P-planning-objective-2026-11-25.md` (Joe, 2026-11-25: "let's develop the
lean side fully"). This module states the replacement for the pragmatic (risk) term of G beside the
existing one, so the two can be compared before anything in the machine changes.

**Wants as effects.** `WantEffect O`: a value `c(o) ∈ [0, 1]` per outcome, 1 for an outcome that
meets every want clause, smaller for outcomes the wants count as worse. Not a distribution (see
`PreferenceSurpriseUncertain.rankings_disagree` for why the distribution reading misleads once
reliabilities are below 1).

**The pragmatic term.** `wantTerm q c := −log Σ_o q(o)·c(o)`: minus the log of the (soft) chance
that the wants are met under the prediction `q`. Literature: the surprise of the preferences
(Tull, Kleiner & St Clere Smithe 2023, Cor. 38 `refs/tull2023.txt:1894`, Prop. 37 `refs/tull2023.txt:1880`); Parr & Friston 2019's generalised free
energy (preferences as the prior over future outcomes).

*What the two planning papers do and do not supply* (read in full 2026-12-04; quotations and
locations in futon `storage/cascade-live/literature/aif/R1-L1-reading.md`). Neither Parr & Friston
2019 nor Millidge, Tschantz & Buckley 2021 states the formula `−log Σ_o q(o)·c(o)`; the form is this
module's, with Tull et al. as its source. The two papers are cited for where preferences are
placed, and they place them differently. Parr & Friston put preferred outcomes inside the
generative model ("priors over outcomes become an explicit component of the generative model",
abstract) and note that this bends predictions: "hidden state beliefs in the future are biased
towards these preferred outcomes". Millidge et al. (p. 10) instead compare two models, "the
agent's veridicial generative model of what is likely to happen, and a biased generative model of
what it desires to happen". `wantTerm` follows the second placement in one respect only: the
prediction `q` is taken as given and is not altered by the wants. A `WantEffect` is not Millidge
et al.'s biased generative model; it is a value in [0, 1] per outcome and not a distribution.
Neither paper includes beliefs about parameters in its objective; the novelty subtracted at the
cascade level is cited from Da Costa et al. 2020 in `PatternThetaNovelty`.

**The epistemic term stays explicit.** `stepG' q a c := wantTerm (q pushed through a) c + ambiguity
q a`, the same split as `CascadeEFE.stepG` (risk + ambiguity) with risk replaced; novelty is
subtracted at the cascade level exactly as in `CascadeCoApplyGNovelty.scoreCascadeCoN`. Millidge,
Tschantz & Buckley 2021: the epistemic part is a design choice, so it is kept by statement, not by
derivation.

Theorems:
* `wantTerm_nonneg`: G′'s pragmatic term is never negative (values are at most 1).
* `wantTerm_zero_of_certain`: it is 0 when the prediction puts all mass on outcomes meeting every
  want.
* `wantTerm_point_eq_risk`: on a certain prediction it equals the risk of that prediction against the
  same values read as a distribution, `−log c(o)` — so for θ = 1 the machine's ranking is unchanged
  wherever the values sum to one.
  This is a bridge in the special case of a certain prediction, not an identity with the
  literature's risk term in general: generalised free energy's pragmatic term takes the expectation
  of the log preference, where `wantTerm` takes the log after averaging.
* `stepG'_eq_stepG_of_point`: the step-level agreement.
* `wantTerm_prod`: G′'s pragmatic term composes over independent parts.
* `reliability_helps`: for one clause, a more reliable pattern has a smaller pragmatic term whenever
  meeting the clause is preferred (general form of `surprise_prefers_reliable`).
* Zero want values are allowed. A plan whose expected want chance is zero is refused as
  `.inadmissibleRisk`; its `−log 0` is never ranked.
* `scoreCascadeCo'`, `scoreCascadeCoN'`: G′ over a candidate cascade, with the same refusals as G
  and the same novelty subtraction.
-/

namespace DarkTower.WarMachine.WantFreeEnergy

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.OutcomeModalities
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.CascadeCoApplyGNovelty
open DarkTower.WarMachine.PreferenceSurprise
open DarkTower.WarMachine.PreferenceSurpriseUncertain
open DarkTower.WarMachine.Proof2.ContainmentOrder
open DarkTower.WarMachine.CTauClassPreference

noncomputable section

/-- Wants as an effect on outcomes: each value in `[0, 1]`. -/
structure WantEffect (O : Type*) where
  c : O → ℝ
  nonneg : ∀ o, 0 ≤ c o
  le_one : ∀ o, c o ≤ 1

variable {X : Type*} {O : Type} [Fintype X] [Fintype O]

/-- The (soft) chance that the wants are met under prediction `q`. -/
def chance (q : ProbabilityKernel Unit O) (w : WantEffect O) : ℝ := ∑ o, q.mass () o * w.c o

/-- The chance is positive as soon as one outcome has positive predicted mass and a positive
want value. -/
theorem chance_pos (q : ProbabilityKernel Unit O) (w : WantEffect O)
    (h : ∃ o, 0 < q.mass () o ∧ 0 < w.c o) : 0 < chance q w := by
  obtain ⟨o, ho, hw⟩ := h
  calc 0 < q.mass () o * w.c o := mul_pos ho hw
    _ ≤ chance q w := by
      unfold chance
      exact Finset.single_le_sum (fun i _ => mul_nonneg (q.nonnegative () i) (w.nonneg i))
        (Finset.mem_univ o)

theorem chance_le_one (q : ProbabilityKernel Unit O) (w : WantEffect O) : chance q w ≤ 1 := by
  unfold chance
  calc ∑ o, q.mass () o * w.c o ≤ ∑ o, q.mass () o :=
        Finset.sum_le_sum fun o _ =>
          mul_le_of_le_one_right (q.nonnegative () o) (w.le_one o)
    _ = 1 := kernel_sum q ()

/-- The pragmatic term of G′. -/
def wantTerm (q : ProbabilityKernel Unit O) (w : WantEffect O) : ℝ := - Real.log (chance q w)

theorem wantTerm_eq_prefSurprise (q : ProbabilityKernel Unit O) (w : WantEffect O) :
    wantTerm q w = prefSurprise q w.c := rfl

theorem wantTerm_nonneg (q : ProbabilityKernel Unit O) (w : WantEffect O)
    (h : 0 < chance q w) : 0 ≤ wantTerm q w := by
  unfold wantTerm
  have := Real.log_nonpos h.le (chance_le_one q w)
  linarith

/-- If every outcome the plan can produce meets every want, the pragmatic term is 0. -/
theorem wantTerm_zero_of_certain (q : ProbabilityKernel Unit O) (w : WantEffect O)
    (h : ∀ o, q.mass () o ≠ 0 → w.c o = 1) : wantTerm q w = 0 := by
  unfold wantTerm chance
  have : ∑ o, q.mass () o * w.c o = ∑ o, q.mass () o := by
    apply Finset.sum_congr rfl; intro o _
    by_cases hq : q.mass () o = 0
    · simp [hq]
    · rw [h o hq, mul_one]
  rw [this, kernel_sum q (), Real.log_one, neg_zero]

/-- **Agreement with risk on a certain prediction.** -/
theorem wantTerm_point_eq_risk [DecidableEq O] (o : O) (w : WantEffect O) :
    wantTerm (point o) w = - Real.log (w.c o) := by
  rw [wantTerm_eq_prefSurprise, surprise_point]

/-- Two independent want parts as one want: values multiply. -/
def WantEffect.prod {A B : Type*} (w₁ : WantEffect A) (w₂ : WantEffect B) : WantEffect (A × B) where
  c := fun ab => w₁.c ab.1 * w₂.c ab.2
  nonneg := fun ab => mul_nonneg (w₁.nonneg ab.1) (w₂.nonneg ab.2)
  le_one := fun ab => by
    have := w₁.le_one ab.1; have := w₂.le_one ab.2
    have := w₂.nonneg ab.2
    nlinarith [w₁.nonneg ab.1]

/-- **G′'s pragmatic term composes over independent parts** (`PreferenceSurprise.prefSurprise_prod`). -/
theorem wantTerm_prod {A B : Type} [Fintype A] [Fintype B] (q₁ : ProbabilityKernel Unit A)
    (q₂ : ProbabilityKernel Unit B) (w₁ : WantEffect A) (w₂ : WantEffect B)
    (h₁ : 0 < chance q₁ w₁) (h₂ : 0 < chance q₂ w₂) :
    wantTerm (prodKernel q₁ q₂) (w₁.prod w₂) = wantTerm q₁ w₁ + wantTerm q₂ w₂ := by
  rw [wantTerm_eq_prefSurprise, wantTerm_eq_prefSurprise, wantTerm_eq_prefSurprise]
  exact prefSurprise_prod q₁ q₂ w₁.c w₂.c h₁ h₂

/-- G′ for one step: the want term of the predicted outcome, plus ambiguity. -/
def stepG' (q : ProbabilityKernel Unit X) (a : ProbabilityKernel X O) (w : WantEffect O) : ℝ :=
  wantTerm (push q a) w + CascadeEFE.ambiguity q a

/-- **RETIRED 2026-12-07 — does not describe what a click computes.** Replaced
for that purpose by
`DarkTower.WarMachine.WantFreeEnergyIndexed.totalGIndexed'`. The successor
accepts the click's step-indexed observation family;
`WantFreeEnergyClocked.totalG_clocked_eq_indexed` proves the indexed total
equals a fixed likelihood on clock-extended state, while this unclocked
single-kernel function genuinely differs for `H > 1`. Kept because other
modules use it and it remains a true statement about its own model.

G′ over a horizon. -/
def totalG' (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X) (a : ProbabilityKernel X O)
    (T : ℕ) (w : Fin T → WantEffect O) : ℝ :=
  ∑ t : Fin T, stepG' (prediction q b (t.val + 1)) a (w t)

/-- **Step-level agreement**: when the predicted outcome is certain and the risk is taken against the
want values as a distribution, G′ and G coincide at that step. -/
theorem stepG'_eq_stepG_of_point [DecidableEq O] (q : ProbabilityKernel Unit X)
    (a : ProbabilityKernel X O) (w : WantEffect O) (C : ProbabilityKernel Unit O) (o : O)
    (hpt : push q a = point o) (hC : C.mass () o = w.c o)
    (h : PreferenceRiskSeparation.riskAdmissible (push q a) C) :
    stepG' q a w = stepG q a C h := by
  unfold stepG' stepG
  congr 1
  rw [riskSum_eq_risk (push q a) C h]
  rw [hpt, wantTerm_point_eq_risk, SelectionGainModality.riskSum_point, hC]

/-- **More reliable is better** for a clause whose being met is preferred. -/
theorem reliability_helps (θ₁ θ₂ : ℝ) (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ ≤ 1)
    (w : WantEffect Bool) (hpref : w.c false < w.c true)
    (hpos : 0 < θ₁ * w.c true + (1 - θ₁) * w.c false) :
    wantTerm (PreferenceSurpriseUncertain.bern θ₂ (by linarith) h2) w <
      wantTerm (PreferenceSurpriseUncertain.bern θ₁ h0 (by linarith)) w := by
  unfold wantTerm chance PreferenceSurpriseUncertain.bern
  simp only [finiteKernel, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  have hlt : θ₁ * w.c true + (1 - θ₁) * w.c false < θ₂ * w.c true + (1 - θ₂) * w.c false := by
    nlinarith
  have := Real.log_lt_log hpos hlt
  linarith

/-! ## G′ over a candidate cascade, with G's refusals -/

/-- G′ with the transition supplied, refusing nothing here: every plan has a positive chance under
`WantEffect` (values are positive). -/
def scoreWithKernel' {V : Type*} [Fintype V] [DecidableEq V]
    (initial : ProbabilityKernel Unit (Finset V)) (observation : ProbabilityKernel (Finset V) O)
    (transition : ProbabilityKernel (Finset V) (Finset V)) (H : ℕ)
    (w : Fin H → WantEffect O) : Except CascadeCoApplyG.Refusal ℝ :=
  if ∀ t, 0 < chance (push (prediction initial transition (t.val + 1)) observation) (w t)
  then .ok (totalG' initial transition observation H w)
  else .error .inadmissibleRisk

/-- G′ over a co-application candidate, with G's structural refusals. -/
def scoreCascadeCo' {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (candidate : Candidate ι V O) (H : ℕ) (w : Fin H → WantEffect O) : Except CascadeCoApplyG.Refusal ℝ := by
  classical
  exact match candidate.patterns with
  | none => .error .missingInterpretation
  | some pat => if _ : acyclicDescent (containmentOrder pat) then
      scoreWithKernel' candidate.initial candidate.observation (coKernel pat) H w
    else .error .cyclicContainment

/-- **RETIRED 2026-12-07 — does not describe what a click computes.** Replaced
for that purpose by
`DarkTower.WarMachine.WantFreeEnergyIndexed.scoreCascadeCoNIndexed'`. The
matching indexed scorer states the click's step-varying observation family;
`scoreCascadeCoNIndexed_const` proves it reduces to this older function for a
constant observation kernel. Kept because other modules use it and it remains
a true statement about its own model.

G′ minus expected parameter novelty, as `scoreCascadeCoN` does for G. -/
def scoreCascadeCoN' {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (candidate : CandidateN ι V O) (H : ℕ) (w : Fin H → WantEffect O) :
    Except CascadeCoApplyG.Refusal ℝ :=
  match scoreCascadeCo' candidate.toCandidate H w with
  | .error e => .error e
  | .ok g => match candidate.patterns with
    | none => .error .missingInterpretation
    | some pat => .ok (g - totalNovelty pat candidate.counts candidate.initial H)

/-- G′ never refuses a well-formed candidate on its wants: the chance is always positive. -/
theorem scoreCascadeCo'_ok {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V)
    (hpat : candidate.patterns = some pat) (hacyc : acyclicDescent (containmentOrder pat))
    (H : ℕ) (w : Fin H → WantEffect O)
    (hchance : ∀ t, 0 < chance (push (prediction candidate.initial (coKernel pat) (t.val + 1))
      candidate.observation) (w t)) :
    scoreCascadeCo' candidate H w = .ok (totalG' candidate.initial (coKernel pat)
      candidate.observation H w) := by
  classical
  unfold scoreCascadeCo'
  simp [hpat, hacyc, scoreWithKernel', hchance]

/-! ## The click's class-emission want schedule -/

def clickTerminalWant : WantEffect EndingClass where
  c | .focused => 11 / 23 | .related => 7 / 23 | .unrelated => 1 / 23
    | .stopTheLine => 1 / 23 | .notYetEvaluated => 3 / 23
  nonneg := by intro o; cases o <;> norm_num
  le_one := by intro o; cases o <;> norm_num

def clickWaitingWant : WantEffect EndingClass where
  c | .notYetEvaluated => 1 | _ => 0
  nonneg := by intro o; cases o <;> norm_num
  le_one := by intro o; cases o <;> norm_num

def clickWantSchedule (H : ℕ) (t : Fin H) : WantEffect EndingClass :=
  if t.val + 1 = H then clickTerminalWant else clickWaitingWant

def clickTerminalPrediction : ProbabilityKernel Unit EndingClass :=
  finiteKernel (fun _ o => if o = .focused then 1 / 4 else if o = .stopTheLine then 3 / 4 else 0)
    (by intro _ o; split_ifs <;> norm_num)
    (by
      intro _
      rw [show (Finset.univ : Finset EndingClass) =
        {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by native_decide]
      simp
      norm_num)

theorem click_terminal_chance : chance clickTerminalPrediction clickTerminalWant = 7 / 46 := by
  unfold chance clickTerminalPrediction clickTerminalWant
  rw [show (Finset.univ : Finset EndingClass) =
    {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by native_decide]
  simp [finiteKernel]
  norm_num

end
end DarkTower.WarMachine.WantFreeEnergy
