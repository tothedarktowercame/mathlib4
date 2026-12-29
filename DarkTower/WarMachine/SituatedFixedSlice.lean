import DarkTower.AIF.CascadeFixedHabit
import DarkTower.WarMachine.SituatedBuildRunModel
import DarkTower.WarMachine.SituatedPlanSeparation

/-!
# Situated plans with fixed context

The two trials use the same plan habit, readers, hidden prior, temperature
and horizon. Lifting the start and finish preserves their initial, transition
and observation probabilities. The full model gives zero mass outside the
lifted states and observations on these rows. F, G and posterior comparisons
are later units.
-/

namespace DarkTower.WarMachine.SituatedFixedSlice
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.CascadeBuild.FixedSupport
open DarkTower.WarMachine.CascadeBuild DarkTower.AIF.PolicyPrecision DarkTower.AIF.PolicyRollout
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {C V I J X O E : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
  [Fintype O] [DecidableEq O] [Fintype E] {T H : ℕ}

def state (c : Finset C) (s : SituatedBuildState V I J X) : SituatedBuildState (C ⊕ V) I J X :=
  (lift c s.start, lift c s.finish, s.build)

def obs (c : Finset C) (o : SituatedOpenOutcome V I J) : SituatedOpenOutcome (C ⊕ V) I J :=
  ((lift c o.1.1, o.1.2), o.2)

abbrev Plan (V I J X : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] (H : ℕ) :=
  Trial (SituatedBuildState V I J X) (SituatedOpenOutcome V I J) (Move I J) H

def Paired (c : Finset C) (x : Plan (C ⊕ V) I J X H) (y : Plan V I J X H) : Prop :=
  x.gen.E = y.gen.E ∧
  (∀ s, x.gen.model.q₀ (state c s) = y.gen.model.q₀ s) ∧
  (∀ m s r, x.gen.model.B m (state c s) (state c r) = y.gen.model.B m s r) ∧
  (∀ s o, x.gen.model.A (state c s) (obs c o) = y.gen.model.A s o) ∧
  (∀ s, x.gen.model.q₀ s ≠ 0 → s ∈ Set.range (state c)) ∧
  (∀ m s r, x.gen.model.B m (state c s) r ≠ 0 → r ∈ Set.range (state c)) ∧
  (∀ s o, x.gen.model.A (state c s) o ≠ 0 → o ∈ Set.range (obs c)) ∧
  (∀ o s, x.novelty o s = 0) ∧ (∀ o s, y.novelty o s = 0)

theorem kernelFrozen (Q : EndPrediction (C ⊕ V) I J)
    (hQ : ∀ p s f, 0 < Q.mass p s f → ∀ x, Sum.inl x ∈ f ↔ Sum.inl x ∈ s)
    (m : Move I J) (s r : SituatedBuildState (C ⊕ V) I J X)
    (h : 0 < situatedBuildKernel Q m s r) (x : C) :
    (Sum.inl x ∈ r.start ↔ Sum.inl x ∈ s.finish) ∧
    (Sum.inl x ∈ r.finish ↔ Sum.inl x ∈ s.finish) := by
  refine ⟨by rw [situatedBuildKernel_start Q m h], ?_⟩
  unfold situatedBuildKernel at h
  split_ifs at h <;> first | exact hQ _ _ _ h x | simp at h

theorem initialFrozen (Q : EndPrediction (C ⊕ V) I J)
    (hQ : ∀ p s f, 0 < Q.mass p s f → ∀ x, Sum.inl x ∈ f ↔ Sum.inl x ∈ s)
    (Rd : Readers I J E X) (σ : Finset (C ⊕ V)) (d : Hidden I X → ℝ)
    (hd : ∀ h, 0 ≤ d h) (hs : ∑ h, d h = 1) (s : SituatedBuildState (C ⊕ V) I J X)
    (h : 0 < (Rd.situatedOpenModel Q σ d hd hs).q₀ s) (x : C) :
    (Sum.inl x ∈ s.start ↔ Sum.inl x ∈ σ) ∧ (Sum.inl x ∈ s.finish ↔ Sum.inl x ∈ σ) := by
  refine ⟨by rw [(Rd.situatedOpenModel_q₀_start Q σ d hd hs h).1], ?_⟩
  change 0 < (if s.start = σ ∧ s.build.1 = start then Q.mass start σ s.finish * d s.build.2 else 0) at h
  split_ifs at h
  · apply hQ start σ s.finish _ x
    by_contra! h0
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg h0 (hd _))
  · simp at h

omit [Fintype C] [Fintype V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] in
private theorem onSlice (c : Finset C) (s : Finset V) (r : SituatedBuildState (C ⊕ V) I J X)
    (h : ∀ x, (Sum.inl x ∈ r.start ↔ Sum.inl x ∈ lift c s) ∧
      (Sum.inl x ∈ r.finish ↔ Sum.inl x ∈ lift c s)) : r ∈ Set.range (state c) := by
  let right (a : Finset (C ⊕ V)) := a.preimage Sum.inr Sum.inr_injective.injOn
  have eq (a : Finset (C ⊕ V)) (ha : ∀ x, Sum.inl x ∈ a ↔ Sum.inl x ∈ lift c s) :
      lift c (right a) = a := by
    ext (x|x)
    · simp [ha, lift]
    · simp [lift, right]
  exact ⟨(right r.start, right r.finish, r.build), Prod.ext (eq _ fun x => (h x).1)
    (Prod.ext (eq _ fun x => (h x).2) rfl)⟩

theorem pairedTrials (c : Finset C) (Q : EndPrediction (C ⊕ V) I J) (R : EndPrediction V I J)
    (hQ : ∀ p s f, Q.mass p (lift c s) (lift c f) = R.mass p s f)
    (hf : ∀ p s f, 0 < Q.mass p s f → ∀ x, Sum.inl x ∈ f ↔ Sum.inl x ∈ s)
    (Rd : Readers I J E X) (s : Finset V) (d : Hidden I X → ℝ)
    (hd : ∀ h, 0 ≤ d h) (hs : ∑ h, d h = 1)
    (A : Preference (SituatedOpenOutcome (C ⊕ V) I J)) (B : Preference (SituatedOpenOutcome V I J))
    (e : Habit (Policy (Move I J) H)) (β : PolicyTemperature) (ht : 0 < H) :
    Paired c (situatedOpenBuildTrial Rd Q (lift c s) d hd hs A e β ht)
      (situatedOpenBuildTrial Rd R s d hd hs B e β ht) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro r
    simp [situatedOpenBuildTrial, Readers.situatedOpenModel, state, SituatedBuildState.start,
      SituatedBuildState.finish, SituatedBuildState.build, (liftInjective c).eq_iff, hQ]
  · intro m r t
    simp [situatedOpenBuildTrial, Readers.situatedOpenModel, situatedBuildKernel, state,
      SituatedBuildState.start, SituatedBuildState.finish, SituatedBuildState.build,
      (liftInjective c).eq_iff, hQ]
  · intro r o
    simp [situatedOpenBuildTrial, Readers.situatedOpenModel, Readers.situatedOpenA, state, obs,
      SituatedBuildState.start, SituatedBuildState.build, (liftInjective c).eq_iff, Prod.ext_iff]
  · intro r hr
    exact onSlice c s r (initialFrozen Q hf Rd _ d hd hs r
      (lt_of_le_of_ne ((Rd.situatedOpenModel Q (lift c s) d hd hs).q₀_nonneg r) hr.symm))
  · intro m r t hr
    exact onSlice c r.finish t (kernelFrozen Q hf m (state c r) t
      (lt_of_le_of_ne (situatedBuildKernel_nonneg Q m (state c r) t) hr.symm))
  · intro r o ho
    have eq := Rd.situatedOpenA_snapshot_of_pos
      (lt_of_le_of_ne (Rd.situatedOpenA_nonneg (state c r) o) ho.symm)
    exact ⟨((r.start, r.build.1), o.2), Prod.ext eq.symm rfl⟩

theorem habitPaired (sq : I → DoubleSquare (C ⊕ V)) (c : Finset C) (h : Fixed c sq)
    (M : Finset (C ⊕ V) → ForwardModel (Finset (C ⊕ V)) O (Finset I))
    (N : Finset V → ForwardModel (Finset V) O (Finset I))
    (hm : Exact sq M) (hn : Exact (reduce ∘ sq) N) (ht : 0 < T)
    (Rd : Readers I J E X) (s : Finset V) (d : Hidden I X → ℝ)
    (hd : ∀ h, 0 ≤ d h) (hs : ∑ h, d h = 1)
    (A : Preference (SituatedOpenOutcome (C ⊕ V) I J)) (B : Preference (SituatedOpenOutcome V I J))
    (e : Habit (Policy (Move I J) H)) (β : PolicyTemperature) (hh : 0 < H) :
    Paired c (situatedOpenBuildTrial Rd (habitEnd sq ht M) (lift c s) d hd hs A e β hh)
      (situatedOpenBuildTrial Rd (habitEnd (reduce ∘ sq) ht N) s d hd hs B e β hh) :=
  pairedTrials c _ _ (endRow sq c h M N hm hn ht) (endFrozen sq c h M hm ht)
    Rd s d hd hs A B e β hh

open SituatedPlanSeparation (readers trial good)

def full : Plan Example.F Unit Empty Unit 2 :=
  situatedOpenBuildTrial readers (habitEnd Example.sq (by decide : 0 < 1) Example.model)
    (lift {()} ∅) (fun h => if h = SituatedPlanSeparation.hidden then 1 else 0)
    (by intro h; split_ifs <;> norm_num) (by simp) (canonicalPlan {.inr ()})
    (buildHabit good (Habit.uniform _)) ⟨1, by norm_num⟩ (by decide)

theorem instancePair : Paired {()} full trial := by
  have pair := habitPaired Example.sq {()} Example.fixed Example.model CertainSquare.model
    Example.exactModel Example.exactReduced (by decide : 0 < 1) readers (J := Empty) ∅
    (fun h => if h = SituatedPlanSeparation.hidden then 1 else 0)
    (by intro h; split_ifs <;> norm_num) (by simp) (canonicalPlan {.inr ()})
    (canonicalPlan {()}) (buildHabit good (Habit.uniform _)) ⟨1, by norm_num⟩ (by decide : 0 < 2)
  rw [Example.reduced] at pair
  exact pair

end
end DarkTower.WarMachine.SituatedFixedSlice
