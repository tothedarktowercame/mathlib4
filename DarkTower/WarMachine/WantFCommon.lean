import DarkTower.WarMachine.WantChoice

/-!
# At the want choice F is common to every cascade, so it cancels, and precision does not move

**Status (claude-11, 2026-12-09, on Joe's ruling): NOT evidence that the War Machine conforms.**
The theorems below are true under the hypothesis `hF` (F constant on the candidates). That
hypothesis is a misreading of the model and is withdrawn. F_π is the free energy of each policy
given the outcomes already observed (Parr et al. 2022, eq. B.4); rival policies are scored on the
same observations and differ through B_π, so once any outcome is observed F differs between them.
With F constant, π = π₀ and the precision update is zero, which contradicts R14 ("γ is inferred
from outcomes"; futon3 `library/aif/policy-precision-commitment-temperature.flexiarg`). The
want step's cascades are moreover disjoint pieces of one mission, not rival policies. What this
module does show is the failure mode: freezing F freezes precision. The futon2 change it was
used to justify (R8 5b, `fee27e9c0`) is reverted; see futon2 `CLAUDE.md` section I-AIF and
`holes/labs/wm-contract/OPTIONS-wm.md`, row "F at a choice, overturned".

The posterior over policies with every term (Parr et al. 2022, eq. B.9; Friston et al. 2017,
eq. 2.7) is `π = σ(ln E − F − γ G)`, and the precision update is
`β = β_prior + (π − π₀) · G` with `π₀ = σ(−γ G)` (Friston et al. 2017, eq. 2.7 and eq. 2.8).

Literature (futon2 `holes/labs/wm-contract/refs/`):

* parr2022.txt eq. (B.4), line 12560: `F_π = s_π1 · (ln s_π1 − ln A · o_1 − ln D) + Σ_τ s_πτ ·
  (ln s_πτ − ln A · o_τ − ln B_πτ s_πτ−1)`. Every policy is scored on the same observations
  `o_τ` of the trial; policies differ only through their transitions `B_π`.
* parr2022.txt eq. (B.9), line 12663: `π = σ(ln E − F − G)`.
* friston2017.txt eq. (2.7), lines 665–683: `π = σ(−F − γ·G)`, `β = β + (π − π₀)·G`,
  `π₀ = σ(−γ·G)`; lines 716–721: "at the end of each sequence of observations (i.e., trial of
  observation epochs), the expected (concentration) parameters are updated to mediate
  learning over trials".

The modelling step, stated here as the hypothesis `hF` and not derived: a War Machine click is
one trial, and its want choice is made before any observation of that trial. So `F_π` at the
choice holds no observation, only the prior over the initial state, and that prior (which
patterns stand) does not depend on which cascade is chosen. `F` is then one number `c` for
every candidate. Past clicks reach the choice through the concentration counts learned
between trials, which change `G`, not through `F` (futon2 `OPTIONS-wm.md`, row "The status of
F at a want choice", 2026-12-09).

What this module states, for a finite nonempty set of candidates, with `E` uniform (absent):

* `posteriorF_eq_posterior`: if `F` is constant on the candidates, the posterior with `F`
  equals the posterior without it, at every precision `γ`.
* `precisionTerm_eq_zero`: then `(π − π₀) · G = 0`, so the precision update leaves `β` at its
  prior (the carried value).
* `IsChosen.posteriorF_lt`: the strict minimiser of `G` is strictly the most likely candidate
  under the posterior with `F`, for every `γ > 0`. The choice reads every term of the
  posterior and is still the strict minimum of `G`.
-/

namespace DarkTower.WarMachine.WantFCommon

open Finset DarkTower.WarMachine.WantChoice

variable {ι : Type*}

/-- The posterior over the candidates with the free energy term: `exp(−F p − γ G p)` over the
sum (Parr B.9 with `E` uniform). -/
noncomputable def posteriorF (γ : ℝ) (F G : ι → ℝ) (s : Finset ι) (p : ι) : ℝ :=
  Real.exp (-F p - γ * G p) / ∑ q ∈ s, Real.exp (-F q - γ * G q)

/-- With `F` constant on the candidates, the posterior with `F` is the posterior without it. -/
theorem posteriorF_eq_posterior (γ c : ℝ) (F G : ι → ℝ) (s : Finset ι)
    (hF : ∀ q ∈ s, F q = c) {p : ι} (hp : p ∈ s) :
    posteriorF γ F G s p = posterior γ G s p := by
  unfold posteriorF posterior
  have hsum : ∑ q ∈ s, Real.exp (-F q - γ * G q) =
      Real.exp (-c) * ∑ q ∈ s, Real.exp (-γ * G q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [hF q hq, ← Real.exp_add]
    ring_nf
  rw [hsum, hF p hp]
  have hc : Real.exp (-c) ≠ 0 := (Real.exp_pos _).ne'
  rw [show -c - γ * G p = -c + -γ * G p by ring, Real.exp_add, mul_div_mul_left _ _ hc]

/-- The precision update term `(π − π₀) · G` of Friston 2017 eq. 2.7. -/
noncomputable def precisionTerm (γ : ℝ) (F G : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ p ∈ s, (posteriorF γ F G s p - posterior γ G s p) * G p

/-- With `F` constant on the candidates the precision update term is zero, so `β` stays at its
prior. -/
theorem precisionTerm_eq_zero (γ c : ℝ) (F G : ι → ℝ) (s : Finset ι)
    (hF : ∀ q ∈ s, F q = c) : precisionTerm γ F G s = 0 := by
  unfold precisionTerm
  refine Finset.sum_eq_zero (fun p hp => ?_)
  rw [posteriorF_eq_posterior γ c F G s hF hp, sub_self, zero_mul]

/-- The strict minimiser of `G` is strictly the most likely candidate under the posterior with
a common `F`, at every `γ > 0`. -/
theorem IsChosen.posteriorF_lt {γ c : ℝ} (hγ : 0 < γ) {F G : ι → ℝ} {s : Finset ι}
    (hF : ∀ q ∈ s, F q = c) {p : ι} (hp : IsChosen G s p) {q : ι} (hq : q ∈ s) (hqp : q ≠ p) :
    posteriorF γ F G s q < posteriorF γ F G s p := by
  rw [posteriorF_eq_posterior γ c F G s hF hq, posteriorF_eq_posterior γ c F G s hF hp.1]
  exact hp.posterior_lt hγ hq hqp

end DarkTower.WarMachine.WantFCommon
