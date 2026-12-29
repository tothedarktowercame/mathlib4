import DarkTower.AIF.Turn

/-!
# Point evidence on an embedded state space

When the full model copies the reduced model on the image and gives no mass
outside it, exact Bayes preserves corresponding beliefs and refuses the same
lifted observations. Accumulated F agrees at every turn. An observation
outside the image is impossible. G and the policy posterior are later units.
-/

namespace DarkTower.AIF.EmbeddedPointEvidence
open PolicyRollout ExactBeliefTrajectory PolicyPrecision
open scoped Classical
noncomputable section
variable {S R O P U : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P] {T : ℕ}

def Copies (i : S ↪ R) (p : S → ℝ) (q : R → ℝ) :=
  (∀ s, q (i s) = p s) ∧ ∀ r, r ∉ Set.range i → q r = 0

def Aligned (i : S ↪ R) (p : Option (Belief S)) (q : Option (Belief R)) :=
  match p, q with
  | none, none => True
  | some a, some b => Copies i a.p b.p
  | _, _ => False
structure Embedded (i : S ↪ R) (j : O ↪ P) (x : Trial S O U T) (y : Trial R P U T) : Prop where
  habit : y.gen.E = x.gen.E
  initial : Copies i x.gen.model.q₀ y.gen.model.q₀
  step : ∀ u s, Copies i (x.gen.model.B u s) (y.gen.model.B u (i s))
  read : ∀ s, Copies j (x.gen.model.A s) (y.gen.model.A (i s))
omit [DecidableEq S] in
theorem sumImage (i : S ↪ R) (f : R → ℝ) (h : ∀ r, r ∉ Set.range i → f r = 0) :
    ∑ r, f r = ∑ s, f (i s) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image i)), Finset.sum_image i.injective.injOn]
  simpa [Set.mem_range] using h

variable {i : S ↪ R} {j : O ↪ P} {x : Trial S O U T} {y : Trial R P U T}
  (h : Embedded i j x y)
omit [DecidableEq S] in
theorem predicted {a : S → S → ℝ} {b : R → R → ℝ} (hb : ∀ s, Copies i (a s) (b (i s)))
    {p : S → ℝ} {q : R → ℝ} (hp : Copies i p q) :
    Copies i (predictedState a p) (predictedState b q) := by
  have eq (r : R) : predictedState b q r = ∑ s, b (i s) r * p s := by
    rw [predictedState, sumImage i _ (fun t ht => by rw [hp.2 t ht, mul_zero])]
    simp only [hp.1]
  exact ⟨fun s => by rw [eq, predictedState]; simp only [fun t => (hb t).1],
    fun r hr => by simp [eq, fun t => (hb t).2 r hr]⟩

include h
theorem update {a : S → S → ℝ} {b : R → R → ℝ} (ha : ∀ s t, 0 ≤ a s t) (hb : ∀ s t, 0 ≤ b s t)
    (ht : ∀ s, Copies i (a s) (b (i s))) (o : O) (p : Belief S) (q : Belief R)
    (hp : Copies i p.p q.p) :
    Aligned i (bayesUpdate x.gen.model a ha o p) (bayesUpdate y.gen.model b hb (j o) q) ∧
    observationProbability y.gen.model.A b (j o) q.p = observationProbability x.gen.model.A a o p.p := by
  have pr := predicted ht hp
  have ev : observationProbability y.gen.model.A b (j o) q.p = observationProbability x.gen.model.A a o p.p := by
    unfold observationProbability
    rw [sumImage i _ (fun r hr => by rw [pr.2 r hr, mul_zero])]
    simp only [pr.1, fun s => (h.read s).1]
  refine ⟨?_, ev⟩
  cases u : bayesUpdate x.gen.model a ha o p with
  | none =>
    simp [Aligned, (bayesUpdate_eq_none_iff _ _ _ _ _).mpr (ev.trans ((bayesUpdate_eq_none_iff _ _ _ _ _).mp u))]
  | some r =>
    have z := mt (bayesUpdate_eq_none_iff _ _ _ _ _).mpr (by rw [u]; simp)
    cases v : bayesUpdate y.gen.model b hb (j o) q with
    | none => exact (z (ev.symm.trans ((bayesUpdate_eq_none_iff _ _ _ _ _).mp v))).elim
    | some s =>
      have l := bayesUpdate_eq_some _ _ _ _ _ _ u
      have m := bayesUpdate_eq_some _ _ _ _ _ _ v
      simp [exactBeliefUpdate, exactUpdate, ev, z] at l m
      rw [Aligned, ← l, ← m]
      exact ⟨fun t => by simp [(h.read t).1, pr.1], fun t ht' => by simp [pr.2 t ht']⟩

theorem transport (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    Aligned i (x.beliefUnder o π t) (y.beliefUnder (j ∘ o) π t) ∧
    y.freeEnergy (j ∘ o) π t = x.freeEnergy o π t := by
  induction t with
  | zero =>
    have idRow (s : S) : Copies i (noTransition s) (noTransition (i s)) :=
      ⟨fun r => by simp [noTransition, i.injective.eq_iff],
        fun r hr => if_neg (fun e => hr ⟨s, e⟩)⟩
    have u := update h noTransition_nonneg noTransition_nonneg idRow (o 0)
      (initialBeliefAsBelief x.gen.model) (initialBeliefAsBelief y.gen.model) h.initial
    have al : Aligned i (x.beliefUnder o π 0) (y.beliefUnder (j ∘ o) π 0) := u.1
    refine ⟨al, ?_⟩
    cases l : x.beliefUnder o π 0 <;> cases r : y.beliefUnder (j ∘ o) π 0 <;>
      simp only [l, r, Aligned] at al
    · rw [x.freeEnergy_of_beliefUnder_none _ _ _ l, y.freeEnergy_of_beliefUnder_none _ _ _ r]
    · rw [Trial.freeEnergy, Trial.freeEnergy, x.stepFreeEnergy_zero _ _ l, y.stepFreeEnergy_zero _ _ r]
      exact congrArg (fun z => (↑(-Real.log z) : EReal)) u.2
  | succ t ih =>
    cases l : x.beliefUnder o π t <;> cases r : y.beliefUnder (j ∘ o) π t <;>
      simp only [l, r, Aligned, false_and] at ih
    · rw [Trial.freeEnergy, Trial.freeEnergy, ih.2]
      simp [Trial.stepFreeEnergy, l, r, Trial.beliefUnder, Aligned]
    · rename_i p q
      have u := update h (x.gen.model.B_nonneg (x.actionAt π t))
        (y.gen.model.B_nonneg (x.actionAt π t)) (h.step _) (o (t+1)) p q ih.1
      have al : Aligned i (x.beliefUnder o π (t+1)) (y.beliefUnder (j ∘ o) π (t+1)) := by
        rw [x.beliefUnder_succ _ _ _ l, y.beliefUnder_succ _ _ _ r]
        exact u.1
      refine ⟨al, ?_⟩
      cases l' : x.beliefUnder o π (t+1) <;> cases r' : y.beliefUnder (j ∘ o) π (t+1) <;>
        simp only [l', r', Aligned] at al
      · rw [x.freeEnergy_of_beliefUnder_none _ _ _ l', y.freeEnergy_of_beliefUnder_none _ _ _ r']
      · rw [Trial.freeEnergy, Trial.freeEnergy, ih.2, x.stepFreeEnergy_succ _ _ _ l l',
            y.stepFreeEnergy_succ _ _ _ r r']
        exact congrArg (fun z => x.freeEnergy o π t + (↑(-Real.log z) : EReal)) u.2

omit h
namespace Example
def toy {A : Type} [Fintype A] [DecidableEq A] (a b : A) : Trial A A Unit 1 :=
  ⟨⟨⟨fun _ => noTransition, fun _ => noTransition_nonneg, fun _ => noTransition_rowsum,
      noTransition, noTransition_nonneg, noTransition_rowsum,
      fun s => (noTransition a s + noTransition b s) / 2,
      fun s => by unfold noTransition; split_ifs <;> norm_num,
      by rw [← Finset.sum_div, Finset.sum_add_distrib, noTransition_rowsum, noTransition_rowsum]; norm_num⟩,
    Preference.constant (fun _ => 1) (fun _ => zero_le_one), Habit.uniform _⟩,
    ⟨1, one_pos⟩, Nat.one_pos, fun _ _ => 0, fun _ _ => le_rfl⟩

def inc : Bool ↪ Option Bool := ⟨some, fun _ _ h => Option.some.inj h⟩
def small := toy false true
def large := toy (some false) (some true)

theorem embedded : Embedded inc inc small large := by
  refine ⟨rfl, ⟨?_, ?_⟩, fun _ s => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩ <;>
    simp [toy, small, large, inc, noTransition, Set.range] <;> aesop

theorem finite (π : Policy Unit 1) :
    large.freeEnergy (fun _ => some true) π 0 = small.freeEnergy (fun _ => true) π 0 ∧
    small.freeEnergy (fun _ => true) π 0 = ↑(Real.log 2) := by
  refine ⟨(transport embedded (fun _ => true) π 0).2, ?_⟩
  cases hb : small.beliefUnder (fun _ => true) π 0 with
  | none =>
    rw [Trial.beliefUnder, bayesUpdate_eq_none_iff] at hb
    norm_num [observationProbability, predictedState_noTransition, small, toy, noTransition, initialBeliefAsBelief] at hb
  | some _ =>
    rw [Trial.freeEnergy, small.stepFreeEnergy_zero _ _ hb]
    norm_num [observationProbability, predictedState_noTransition, small, toy, noTransition]; simp

theorem outside (π : Policy Unit 1) : large.freeEnergy (fun _ => none) π 0 = ⊤ := by
  apply large.freeEnergy_of_beliefUnder_none
  rw [Trial.beliefUnder, bayesUpdate_eq_none_iff]
  simp [observationProbability, predictedState_noTransition, large, toy, noTransition, initialBeliefAsBelief]

end Example
end
end DarkTower.AIF.EmbeddedPointEvidence
