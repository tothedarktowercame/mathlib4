import DarkTower.WarMachine.R1DeepTemporalB17

/-!
# Argued records as Pearl virtual evidence

A record is *argued* when it is an agent's reading ("this item is at WITNESS") rather than a
check. Jacobs 2019 ("The Mathematics of Changing one's Mind, via Jeffrey's or via Pearl's update
rule", JAIR; futon2 refs `jacobs2019`) distinguishes two ways to take in such soft evidence:
Jeffrey's rule adopts the reading as a new state of affairs ("correction"), and is the rule for
replacing one's belief with another agent's; Pearl's virtual evidence factors the reading in as a
likelihood ("improvement"), and iterated Pearl updates commute (Jacobs, Prop. 4.3(3)).

R1 takes argued records by Pearl's rule (M-cascade-live-causal, answers Q3): a reader who claims
rung `k₀` with reliability `r` contributes the likelihood `r` at `k₀` and `1 − r` elsewhere
(`readingChannel`). Then, from `R1DeepTemporal`:

* `coin_reader_moves_nothing`: a reader with reliability 1/2 is a flat likelihood, so the belief
  does not move; agreement that would be given whatever the truth is not evidence (Joe,
  2026-11-24: "a second reader is, in itself, not a big benefit").
* `perfect_reader_pins`: reliability 1 makes the claimed rung certain (a check, not a reading).
* `reading_raises_claimed`: any reliability above 1/2 raises the claimed rung's probability,
  whenever that rung was neither impossible nor certain.
* Pearl updates commute, so several readings in one click are taken once each in any order
  (`R1DeepTemporal.update_cons`).
-/

namespace DarkTower.WarMachine.R1ArguedRecords

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.BenefitBelief
open DarkTower.WarMachine.R1DeepTemporal

noncomputable section

/-- A reader's claim about a benefit's rung, with the reading's reliability `r`, as a channel
from the true rung to "the reader says k₀" (`true`) or not (`false`). -/
def readingChannel (k₀ : Rung) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ProbabilityKernel Rung Bool :=
  finiteKernel
    (fun k b => if b then (if k = k₀ then r else 1 - r)
      else (if k = k₀ then 1 - r else r))
    (by intro k b; cases b <;> split_ifs <;> linarith)
    (by intro k; split_ifs <;> simp)

theorem says_mass (k₀ k : Rung) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (readingChannel k₀ r h0 h1).mass k true = if k = k₀ then r else 1 - r := by
  simp [readingChannel, finiteKernel]

/-- **A coin-flip reader is not evidence.** -/
theorem coin_reader_moves_nothing (s : SlowBelief) (k₀ : Rung)
    (hZ : 0 < evid s.p (readingChannel k₀ (1 / 2) (by norm_num) (by norm_num)) [true]) :
    (update s (readingChannel k₀ (1 / 2) (by norm_num) (by norm_num)) [true] hZ).p = s.p :=
  update_flat s _ true (1 / 2) (by norm_num)
    (by intro k; rw [says_mass]; split_ifs <;> norm_num) hZ

/-- **A perfect reader is a check.** -/
theorem perfect_reader_pins (s : SlowBelief) (k₀ : Rung)
    (hZ : 0 < evid s.p (readingChannel k₀ 1 zero_le_one le_rfl) [true]) (j : Rung) :
    (update s (readingChannel k₀ 1 zero_le_one le_rfl) [true] hZ).p j =
      if j = k₀ then 1 else 0 :=
  update_pinned s _ true k₀ (by intro i hi; rw [says_mass]; simp [hi]) hZ j

/-- **A better-than-chance reader raises the claimed rung**, unless it was impossible or certain. -/
theorem reading_raises_claimed (s : SlowBelief) (k₀ : Rung) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hr : 1 / 2 < r) (hpos : 0 < s.p k₀) (hnc : s.p k₀ < 1)
    (hZ : 0 < evid s.p (readingChannel k₀ r h0 h1) [true]) :
    s.p k₀ < (update s (readingChannel k₀ r h0 h1) [true] hZ).p k₀ := by
  have hev : evid s.p (readingChannel k₀ r h0 h1) [true] = s.p k₀ * r + (1 - s.p k₀) * (1 - r) := by
    unfold evid lik
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, says_mass]
    have hsplit : ∑ k, s.p k * (if k = k₀ then r else 1 - r) =
        s.p k₀ * r + (∑ k, s.p k - s.p k₀) * (1 - r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      simp only [if_true]
      rw [Finset.sum_congr rfl (g := fun k => s.p k * (1 - r))]
      · rw [← Finset.sum_mul]; ring
      · intro k hk; rw [if_neg (Finset.ne_of_mem_erase hk)]
    rw [hsplit, s.sum_one]
  show s.p k₀ < s.p k₀ * lik (readingChannel k₀ r h0 h1) [true] k₀ /
    evid s.p (readingChannel k₀ r h0 h1) [true]
  have hl : lik (readingChannel k₀ r h0 h1) [true] k₀ = r := by
    simp [lik, says_mass]
  rw [hl, lt_div_iff₀ hZ, hev]
  nlinarith [mul_pos (mul_pos hpos (sub_pos.mpr hnc)) (by linarith : (0:ℝ) < 2 * r - 1)]

end
end DarkTower.WarMachine.R1ArguedRecords

namespace DarkTower.WarMachine.R1ArguedRecords

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.BenefitBelief
open DarkTower.WarMachine.R1DeepTemporal

noncomputable section

/-- Witness for the Clojure readback: from the uniform belief, a reader with reliability 3/4
claiming REALISED moves it from 1/5 to 3/7. -/
theorem witness_three_quarters_realised :
    (update R1DeepTemporalB17.uniform (readingChannel .realised (3 / 4) (by norm_num) (by norm_num))
      [true] (by
        unfold evid lik; rw [sum_rung]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, says_mass]
        simp [R1DeepTemporalB17.uniform]; norm_num)).p .realised = 3 / 7 := by
  show R1DeepTemporalB17.uniform.p .realised *
      lik (readingChannel .realised (3 / 4) (by norm_num) (by norm_num)) [true] .realised /
      evid R1DeepTemporalB17.uniform.p (readingChannel .realised (3 / 4) (by norm_num) (by norm_num))
        [true] = 3 / 7
  unfold evid lik; rw [sum_rung]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, says_mass]
  simp [R1DeepTemporalB17.uniform]; norm_num

end
end DarkTower.WarMachine.R1ArguedRecords
