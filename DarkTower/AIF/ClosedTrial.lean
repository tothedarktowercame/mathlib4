import DarkTower.AIF.EmbeddedPointEvidence

/-!
A trial can use just the retained states and outcomes when the initial
mass, transitions from retained sources and readings there stay inside.
The restricted rows need no renormalisation. The carrier changes, so
consumers need the embedding. This file gives no general score comparison,
situated plan result, stopped run or learning rule.
-/
namespace DarkTower.AIF.ClosedTrial
open EmbeddedPointEvidence PolicyRollout ExactBeliefTrajectory PolicyPrecision
noncomputable section

variable {S R O P U : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P] {T : ℕ}

structure Closed (i : S ↪ R) (j : O ↪ P) (y : Trial R P U T) : Prop where
  initial : ∀ r, r ∉ Set.range i → y.gen.model.q₀ r = 0
  step : ∀ u s r, r ∉ Set.range i → y.gen.model.B u (i s) r = 0
  read : ∀ s o, o ∉ Set.range j → y.gen.model.A (i s) o = 0

variable (i : S ↪ R) (j : O ↪ P) (y : Trial R P U T) (h : Closed i j y)

def restrict (C : Preference O) : Trial S O U T :=
  let m := y.gen.model
  { gen := ⟨{
      q₀ := fun s => m.q₀ (i s)
      q₀_nonneg := fun s => m.q₀_nonneg (i s)
      q₀_sum := (sumImage i m.q₀ h.initial).symm.trans m.q₀_sum
      B := fun u s r => m.B u (i s) (i r)
      B_nonneg := fun u s r => m.B_nonneg u (i s) (i r)
      B_rowsum := fun u s => (sumImage i _ (h.step u s)).symm.trans (m.B_rowsum u (i s))
      A := fun s o => m.A (i s) (j o)
      A_nonneg := fun s o => m.A_nonneg (i s) (j o)
      A_colsum := fun s => (sumImage j _ (h.read s)).symm.trans (m.A_colsum (i s))
    }, C, y.gen.E⟩
    betaPrior := y.betaPrior
    horizon_pos := y.horizon_pos
    novelty := fun o s => y.novelty (j o) (i s)
    novelty_nonneg := fun o s => y.novelty_nonneg (j o) (i s) }

theorem embedded (C : Preference O) : Embedded i j (restrict i j y h C) y :=
  ⟨rfl, ⟨fun _ => rfl, h.initial⟩, fun u s => ⟨fun _ => rfl, h.step u s⟩,
    fun s => ⟨fun _ => rfl, h.read s⟩⟩

namespace Example

/-- Start at false, then move to true and stay there. The third state is unreachable. -/
def full : Trial (Option Bool) (Option Bool) Unit 1 :=
  let t := EmbeddedPointEvidence.Example.toy (some false) (some false)
  { t with gen := { t.gen with model := { t.gen.model with
      B := fun _ _ => noTransition (some true)
      B_nonneg := fun _ _ => noTransition_nonneg _
      B_rowsum := fun _ _ => noTransition_rowsum _ } } }

def keep : Bool ↪ Option Bool := EmbeddedPointEvidence.Example.inc
abbrev outcomes := Function.Embedding.refl (Option Bool)

theorem closed : Closed keep outcomes full where
  initial r hr := by
    have ne : some false ≠ r := fun e => hr ⟨false, e⟩
    simp [full, EmbeddedPointEvidence.Example.toy, noTransition, ne]
  step _ _ r hr := if_neg (fun e => hr ⟨true, e⟩)
  read _ o ho := (ho ⟨o, rfl⟩).elim

def small := restrict keep outcomes full closed full.gen.C

theorem firstMove (σ : ℕ → Unit) :
    rolloutState small.gen.model σ 1 true = rolloutState full.gen.model σ 1 (some true) ∧
    rolloutState full.gen.model σ 1 (some true) = 1 := by
  have mass : rolloutState full.gen.model σ 1 (some true) = 1 := by
    rw [rolloutState_succ, rolloutState_zero]
    have row (u s) : full.gen.model.B u s (some true) = 1 := by simp [full, noTransition]
    simp only [row, one_mul, full.gen.model.q₀_sum]
  have copy := predicted ((embedded keep outcomes full closed full.gen.C).step (σ 0))
    (embedded keep outcomes full closed full.gen.C).initial
  exact ⟨(copy.1 true).symm, mass⟩

theorem firstEvidence (π : Policy Unit 1) :
    small.freeEnergy (fun _ => some false) π 0 = full.freeEnergy (fun _ => some false) π 0 ∧
    full.freeEnergy (fun _ => some false) π 0 = 0 := by
  refine ⟨(transport (embedded keep outcomes full closed full.gen.C) (fun _ => some false) π 0).2.symm, ?_⟩
  have prob : observationProbability full.gen.model.A noTransition (some false) full.gen.model.q₀ = 1 := by
    norm_num [observationProbability, predictedState_noTransition, full, EmbeddedPointEvidence.Example.toy, noTransition]
  cases hb : full.beliefUnder (fun _ => some false) π 0 with
  | none =>
    rw [Trial.beliefUnder, bayesUpdate_eq_none_iff] at hb
    change observationProbability full.gen.model.A noTransition (some false) full.gen.model.q₀ = 0 at hb
    exact (one_ne_zero (prob.symm.trans hb)).elim
  | some _ =>
    rw [Trial.freeEnergy, full.stepFreeEnergy_zero _ _ hb, prob]
    simp

theorem unreachable (σ : ℕ → Unit) (n : ℕ) : rolloutState full.gen.model σ n none = 0 := by
  cases n with
  | zero => exact closed.initial none (by rintro ⟨b, hb⟩; cases b <;> cases hb)
  | succ n => simp [rolloutState_succ, full, noTransition]

def onlyFalse : Unit ↪ Option Bool := ⟨fun _ => some false, fun _ _ _ => Subsingleton.elim _ _⟩

theorem retainsInitial (r : Option Bool) (hr : r ∉ Set.range onlyFalse) : full.gen.model.q₀ r = 0 := by
  have ne : some false ≠ r := fun e => hr ⟨(), e⟩
  simp [full, EmbeddedPointEvidence.Example.toy, noTransition, ne]

theorem escapes : full.gen.model.B () (onlyFalse ()) (some true) = 1 ∧
    some true ∉ Set.range onlyFalse := by
  simp [full, noTransition, Set.range, onlyFalse]

theorem notClosed : ¬ Closed onlyFalse outcomes full := by
  intro hc
  exact one_ne_zero (escapes.1.symm.trans (hc.step () () (some true) escapes.2))

end Example
end
end DarkTower.AIF.ClosedTrial
