import DarkTower.WarMachine.R1ThreeAxes

/-!
# Witnesses for the three-axis R1 readback

Numbers the Clojure port (`futon2.aif.r1-three-axes`) must reproduce exactly.

* From the uniform belief over the 15 states, a reading with reliability 3/4 that availability is
  PENDING (likelihood 3/4 where it is, 1/4 elsewhere) moves PENDING's marginal from 1/5 to 3/7.
* The same reading leaves the reach marginal at 1/3 for each reach state (the reading says
  nothing about reach, and the uniform prior makes reach independent of availability).
-/

namespace DarkTower.WarMachine.R1ThreeAxesWitness

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.R1ThreeAxes

noncomputable section

def uniform : Belief BenefitState where
  p := fun _ => 1 / 15
  nonneg := fun _ => by norm_num
  sum_one := by simp [card_benefitState]

/-- A reader claiming availability PENDING with reliability 3/4. -/
def pendingReading : ProbabilityKernel BenefitState Bool :=
  finiteKernel
    (fun s b => if b then (if s.avail = .pending then 3 / 4 else 1 / 4)
      else (if s.avail = .pending then 1 / 4 else 3 / 4))
    (by intro s b; cases b <;> split_ifs <;> norm_num)
    (by intro s; split_ifs <;> norm_num)

theorem sum_indicator (P : BenefitState → Prop) [DecidablePred P] (c : ℝ) :
    ∑ x, (if P x then c else 0) = ((Finset.univ.filter P).card : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

theorem card_pending :
    (Finset.univ.filter (fun x : BenefitState => x.avail = .pending)).card = 3 := by decide
theorem card_not_pending :
    (Finset.univ.filter (fun x : BenefitState => ¬ x.avail = .pending)).card = 12 := by decide
theorem card_pending_reach (r : Reach) :
    (Finset.univ.filter (fun x : BenefitState => x.avail = .pending ∧ x.reach = r)).card = 1 := by
  cases r <;> decide
theorem card_not_pending_reach (r : Reach) :
    (Finset.univ.filter (fun x : BenefitState => ¬ x.avail = .pending ∧ x.reach = r)).card = 4 := by
  cases r <;> decide

theorem lik_pending (x : BenefitState) :
    lik pendingReading [true] x = if x.avail = .pending then 3 / 4 else 1 / 4 := by
  simp [lik, pendingReading, finiteKernel]

theorem evid_pending : evid uniform.p pendingReading [true] = 7 / 20 := by
  have h : ∀ x : BenefitState, uniform.p x * lik pendingReading [true] x =
      (if x.avail = .pending then 1 / 15 * (3 / 4) else 0) +
      (if ¬ x.avail = .pending then 1 / 15 * (1 / 4) else 0) := by
    intro x; rw [lik_pending]; simp only [uniform]; split_ifs <;> simp_all
  unfold evid
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib, sum_indicator, sum_indicator,
    card_pending, card_not_pending]
  norm_num

theorem evid_pending' : evid (fun _ : BenefitState => (15 : ℝ)⁻¹) pendingReading [true] = 7 / 20 := by
  have := evid_pending; simp only [uniform, one_div] at this; exact this

theorem witness_pending_marginal :
    availMarginal (update uniform pendingReading [true]
      (by rw [evid_pending]; norm_num)) .pending = 3 / 7 := by
  have h : ∀ x : BenefitState,
      (if x.avail = .pending then
        (update uniform pendingReading [true] (by rw [evid_pending]; norm_num)).p x else 0) =
      (if x.avail = .pending then 1 / 15 * (3 / 4) / (7 / 20) else 0) := by
    intro x; simp only [update, post, lik_pending, uniform]; split_ifs <;> simp_all [evid_pending']
  unfold availMarginal
  rw [Finset.sum_congr rfl (fun x _ => h x), sum_indicator, card_pending]
  norm_num

theorem witness_reach_unmoved (r : Reach) :
    reachMarginal (update uniform pendingReading [true]
      (by rw [evid_pending]; norm_num)) r = 1 / 3 := by
  have h : ∀ x : BenefitState,
      (if x.reach = r then
        (update uniform pendingReading [true] (by rw [evid_pending]; norm_num)).p x else 0) =
      (if x.avail = .pending ∧ x.reach = r then 1 / 15 * (3 / 4) / (7 / 20) else 0) +
      (if ¬ x.avail = .pending ∧ x.reach = r then 1 / 15 * (1 / 4) / (7 / 20) else 0) := by
    intro x; simp only [update, post, lik_pending, uniform]; split_ifs <;> simp_all [evid_pending']
  unfold reachMarginal
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib, sum_indicator, sum_indicator,
    card_pending_reach, card_not_pending_reach]
  norm_num

end
end DarkTower.WarMachine.R1ThreeAxesWitness
