import DarkTower.AIF.Stopping
import DarkTower.AIF.LevelRecordOfRun
import DarkTower.AIF.ScaledLikelihood

/-!
# Stopping on the first-state estimate

Stop when one minus the largest entry is at most the supplied bound.
The examples use a provisional 1/8. No situated plan trial is run here.
-/

namespace DarkTower.AIF
open PolicyPrecision PolicyHorizon PolicyRollout
noncomputable section

def settledWithin {S : Type*} (bound : ℝ) (b : S → ℝ) : Prop :=
  ∃ s, 1 - b s ≤ bound

theorem settledWithin_point {S : Type*} {d : ℝ} (hd : 0 ≤ d) {b : S → ℝ}
    (s : S) (hs : b s = 1) : settledWithin d b := ⟨s, by rw [hs, sub_self]; exact hd⟩

theorem unsettled_half {S : Type*} [Fintype S] {d : ℝ} (hd : d < 1/2) (b : S → ℝ)
    (_sum : ∑ s, b s = 1) (h : ∀ s, b s ≤ 1/2) : ¬ settledWithin d b := by
  rintro ⟨s, hs⟩
  linarith [h s]

theorem settledWithin_mono {S : Type*} {a b : ℝ} (h : a ≤ b) {p : S → ℝ}
    (hp : settledWithin a p) : settledWithin b p :=
  hp.imp fun _ hs => hs.trans h

theorem stop_zero_of_point {S O U Ω : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    [DecidableEq O] [Fintype U] [DecidableEq U] [Fintype Ω] {T : ℕ} {x : Trial S O U T}
    {K : S → Ω → ℝ} {hK : ∀ s z, 0 ≤ K s z} {ξ : ℕ → Ω → ℝ}
    {d : ℝ} (hd : 0 ≤ d) (r : x.Stopped K hK ξ (settledWithin d))
    (s : S) (hs : x.softStateEstimateUpTo K hK ξ (r.temperatureAt 0) 0 0 s = 1) :
    r.stop = 0 :=
  Nat.eq_zero_of_le_zero (r.stop_le_of_test 0 (settledWithin_point hd s hs))

namespace StopExample

def β : PolicyTemperature := ⟨1, one_pos⟩
def trial (a b : Bool) (reset : Bool) : Trial Bool Bool Unit 1 :=
  ⟨⟨⟨fun _ s => noTransition (if reset then false else s), fun _ _ => noTransition_nonneg _,
      fun _ _ => noTransition_rowsum _, noTransition, noTransition_nonneg, noTransition_rowsum,
      fun s => (noTransition a s + noTransition b s) / 2,
      fun s => by unfold noTransition; split_ifs <;> norm_num,
      by rw [← Finset.sum_div, Finset.sum_add_distrib, noTransition_rowsum, noTransition_rowsum]; norm_num⟩,
    Preference.constant (fun _ => 1) (fun _ => zero_le_one), Habit.uniform _⟩,
    β, Nat.one_pos, fun _ _ => 0, fun _ _ => le_rfl⟩

def K (s z : Bool) : ℝ := if s = z then 1 else 1/9
theorem pos (s z : Bool) : 0 < K s z := by unfold K; split_ifs <;> norm_num
def hk (s z : Bool) := (pos s z).le
def ξ (n : ℕ) (s : Bool) : ℝ := if n = 0 ∨ s = false then 1 else 0
def A := trial false true false
def B := trial false false false
def control := trial false true true
def neutral (_ : ℕ) (_ : Bool) : ℝ := 1

theorem finiteG (a b r : Bool) (v : ℕ → Bool → ℝ) (t : ℕ) (p : Policy Unit 1) :
    (trial a b r).gFrom ((trial a b r).softBeliefUnder K hk v) p t ≠ ⊤ := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((trial a b r).softBeliefUnder_isSome_of_pos K hk v pos p t)
  unfold Trial.gFrom
  rw [hq]
  split_ifs with ht
  · interval_cases t
    simp [expectedFreeEnergy, horizonEFE, stepTerm, stepRisk, trial, Preference.shift,
      Preference.constant, Trial.noveltyFrom, Trial.noveltyStep]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  · simp
theorem masses (a b r : Bool) (v : ℕ → Bool → ℝ) (t : ℕ) (p : Policy Unit 1) :
    let x := trial a b r
    x.softPosteriorAt K hk v β t p = 1 ∧ (x.priorFrom (x.softBeliefUnder K hk v) β t p).toReal = 1 := by
  let x := trial a b r
  let g u := x.gFrom (x.softBeliefUnder K hk v) u t
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (x.softBeliefUnder_isSome_of_pos K hk v pos p t)
  have sum (f : Policy Unit 1 → EReal) (hf : ∀ u, f u ≠ ⊥) (hp : f p ≠ ⊤) :
      (extendedPolicyPosterior β x.gen.E f g p).toReal = 1 := by
    have h := PrecisionExists.sum_toReal_posterior β x.gen.E f g hf (fun u => x.gFrom_ne_bot _ u t)
      ⟨p, (PrecisionExists.weightOf_ne_zero_iff _ _ _).mpr ⟨one_ne_zero, hp, finiteG a b r v t p⟩⟩
    rwa [Fintype.sum_unique] at h
  exact ⟨sum _ (fun u => x.softFreeEnergy_ne_bot K hk v u t)
    (x.softFreeEnergy_ne_top_of_some K hk v p t hq), sum _ (by simp) (by simp)⟩

theorem estimate (a b r : Bool) (v : ℕ → Bool → ℝ) (n t : ℕ) (s : Bool) :
    (trial a b r).softStateEstimateUpTo K hk v β n t s =
      (trial a b r).softSmoothedMassUpTo K v n (fun _ => ()) t s := by
  simp [Trial.softStateEstimateUpTo, fun p => (masses a b r v n p).1]

theorem firstA :
    A.softStateEstimateUpTo K hk ξ β 0 0 = (fun _ => 1/2) ∧
    A.softStateEstimateUpTo K hk ξ β 1 0 = (fun s => if s then 1/10 else 9/10) := by
  constructor <;> funext s <;> cases s <;>
    rw [A, estimate] <;> norm_num [Trial.softSmoothedMassUpTo, Smoothing.smoothed, Smoothing.evidence,
      Smoothing.bwd, Smoothing.fwd, Trial.streamLikelihood, softLikelihood, K, ξ, trial, noTransition]

theorem firstB : B.softStateEstimateUpTo K hk ξ β 0 0 false = 1 := by
  rw [B, estimate]
  norm_num [Trial.softSmoothedMassUpTo, Smoothing.smoothed, Smoothing.evidence,
    Smoothing.bwd, Smoothing.fwd, Trial.streamLikelihood, softLikelihood, K, ξ, trial, noTransition]

theorem K50 :
    control.softStateEstimateUpTo K hk neutral β 1 1 = (fun s => if s then 0 else 1) ∧
    control.softStateEstimateUpTo K hk neutral β 1 0 = (fun _ => 1/2) := by
  constructor <;> funext s <;> cases s <;>
    rw [control, estimate] <;> norm_num [Trial.softSmoothedMassUpTo, Smoothing.smoothed, Smoothing.evidence,
      Smoothing.bwd, Smoothing.fwd, Trial.streamLikelihood, softLikelihood, K, neutral, trial, noTransition]

theorem settled (a b r : Bool) :
    let x := trial a b r
    x.SettledFrom (x.softBeliefUnder K hk ξ) (x.softFreeEnergy K hk ξ) β 0 := by
  have h := masses a b r ξ 0 (default : Policy Unit 1)
  simp only [Trial.SettledFrom, Trial.precisionErrorFrom, Fintype.sum_unique, Trial.softPosteriorAt] at h ⊢
  rw [h.1, h.2]
  simp [trial]

theorem tests : ¬ settledWithin (1/8) (A.softStateEstimateUpTo K hk ξ β 0 0) ∧
    settledWithin (1/8) (A.softStateEstimateUpTo K hk ξ β 1 0) ∧
    ¬ settledWithin (1/8) (control.softStateEstimateUpTo K hk neutral β 1 0) := by
  rw [firstA.1, firstA.2, K50.2]
  have no := unsettled_half (S := Bool) (by norm_num : (1:ℝ)/8 < 1/2)
    (fun _ => 1/2) (by norm_num) (fun _ => le_rfl)
  exact ⟨no, ⟨false, by norm_num⟩, no⟩

def runA : A.Stopped K hk ξ (settledWithin (1/8)) where
  stop := 1
  stop_le := le_rfl
  turn _ _ := ⟨β, ()⟩
  stopTemperature := β
  yields t h := by interval_cases t; exact ⟨settled _ _ _, fun u => by cases u; exact le_rfl⟩
  settled := (A.settledFrom_last_iff _ _ _).mpr rfl
  not_before t h := by interval_cases t; exact tests.1
  met h := (lt_irrefl _ h).elim

def runB : B.Stopped K hk ξ (settledWithin (1/8)) where
  stop := 0
  stop_le := Nat.zero_le _
  turn _ h := (Nat.not_lt_zero _ h).elim
  stopTemperature := β
  yields _ h := (Nat.not_lt_zero _ h).elim
  settled := settled _ _ _
  not_before _ h := (Nat.not_lt_zero _ h).elim
  met _ := settledWithin_point (by norm_num) false firstB

theorem stops : runA.stop = 1 ∧ runB.stop = 0 :=
  ⟨rfl, stop_zero_of_point (by norm_num) runB false firstB⟩

end StopExample
end
end DarkTower.AIF
