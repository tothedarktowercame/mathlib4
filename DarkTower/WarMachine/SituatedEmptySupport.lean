import DarkTower.AIF.ClosedTrialScores
import DarkTower.AIF.CascadeBuildGeneratedEndCompare
import DarkTower.WarMachine.SituatedBuildRunModel

/-!
With no squares or joinings, an empty start and a point prediction at
the empty finish, three states suffice. Keeping outcomes and preferences
gives equal soft scores and posterior. Lean takes the whole partial, so
the hypothesis covers every partial. Clojure passes only selected squares
and start. Its q was checked by runtime evaluation, independently of this proof.
For other predictions compute closure from the rows. Catalogues with squares,
stopped runs and learning are outside this result.
-/
namespace DarkTower.WarMachine.SituatedEmptySupport
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyRollout PolicyPrecision ClosedTrial
open scoped Classical
noncomputable section
variable {V E O : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype O] [DecidableEq O] {T : ℕ}

abbrev State (V : Type) := SituatedBuildState V Empty Empty Unit
abbrev Outcome (V : Type) := SituatedOpenOutcome V Empty Empty
def kept (V : Type) := {s : State V | s.1 = ∅ ∧ s.2.1 = ∅}
def accessible (V : Type) := {o : Outcome V | o.1.1 = ∅ ∧ o.2.1 = none ∧
    (o.2.2 = none ↔ o.1.2.phase ≠ .justHanded)}
def incl {α : Type} (s : Set α) : s ↪ α := ⟨Subtype.val, Subtype.val_injective⟩

theorem noOp (sq : Empty → DoubleSquare V) (M : Finset V → ForwardModel (Finset V) O (Finset Empty))
    (ht : 0 < T) (hs : ∀ s f, (M s).q₀ f = if f = s then 1 else 0)
    (hb : ∀ s, (M s).B = cascadeStep sq) (p : Partial Empty Empty) (s f : Finset V) :
    (habitEnd sq ht M).mass p s f = if f = s then 1 else 0 := by
  have id (c : Finset Empty) (t : Finset V) : (M s).B c t f = if f = t then 1 else 0 := by
    rw [hb]
    exact cascadeStep_of_none sq c (Finset.eq_empty_of_forall_notMem fun i => i.elim) f
  have roll (π : Policy (Finset Empty) T) (n : ℕ) :
      rolloutState (M s) (policySeq ht π) n f = if f = s then 1 else 0 := by
    induction n with
    | zero => exact hs _ _
    | succ n ih => rw [rolloutState_succ]; simp [id, ih]
  change ∑ π, generatedWeights sq p s π * rolloutState (M s) (policySeq ht π) T f = _
  simp_rw [roll, ← Finset.sum_mul, generatedWeights_sum, one_mul]

variable (Rd : Readers Empty Empty E Unit) (Q : EndPrediction V Empty Empty)
  (d : Hidden Empty Unit → ℝ) (hd : ∀ h, 0 ≤ d h) (hs : ∑ h, d h = 1)
  (C : Preference (Outcome V)) (H : Habit (Policy (Move Empty Empty) T)) (β : PolicyTemperature) (ht : 0 < T)
abbrev full := CascadeBuild.situatedOpenBuildTrial Rd Q ∅ d hd hs C H β ht
local notation "Y" => full Rd Q d hd hs C H β ht
variable (h : ∀ p f, Q.mass p ∅ f = if f = ∅ then 1 else 0)
include h
theorem apparatus : Closed (incl (kept V)) (Function.Embedding.refl _) Y := by
  refine ⟨?_, ?_, fun _ o ho => (ho ⟨o, rfl⟩).elim⟩
  · intro r hr
    change (if r.start = ∅ ∧ r.build.1 = start then Q.mass start ∅ r.finish * d r.build.2 else 0) = 0
    rw [h]; split_ifs with a b
    · exact (hr ⟨⟨r, a.1, b⟩, rfl⟩).elim
    · simp
    · rfl
  · intro u s r hr
    change situatedBuildKernel Q u s.val r = 0
    have e : s.val.finish = ∅ := s.property.2
    unfold situatedBuildKernel
    rw [e, h]; split_ifs with a b c
    · exact (hr ⟨⟨r, a, c⟩, rfl⟩).elim
    · rfl
    · rfl
    · rfl

theorem cut : Closed (incl (kept V)) (incl (accessible V)) Y := by
  have hc := apparatus Rd Q d hd hs C H β ht h
  refine ⟨hc.initial, hc.step, ?_⟩
  intro s o ho
  change Rd.situatedOpenA s.val o = 0
  have e : s.val.start = ∅ := s.property.1
  have last : s.val.build.1.last = none := by cases s.val.build.1.last with | none => rfl | some a => exact a.elim
  by_cases eq : o.1 = (s.val.start, s.val.build.1)
  · have h1 := congrArg Prod.fst eq
    have h2 := congrArg Prod.snd eq
    have bad : ¬ (o.2.1 = none ∧ (o.2.2 = none ↔ s.val.build.1.phase ≠ .justHanded)) := by
      intro z
      exact ho ⟨⟨o, h1.trans e, z.1, by rw [h2]; exact z.2⟩, rfl⟩
    simp only [Readers.situatedOpenA, eq, if_true, one_mul, Readers.fitA, last, Readers.reviewA]
    cases hv : o.2.1 with
    | some v => simp [noneDueMass]
    | none =>
      have bad' := fun a => bad ⟨hv, a⟩
      cases hw : o.2.2 <;> by_cases q : s.val.build.1.phase = .justHanded <;>
        simp [q, hw, noneDueMass, dueMass] at bad' ⊢
  · simp [Readers.situatedOpenA, eq]
abbrev small (h : ∀ p f, Q.mass p ∅ f = if f = ∅ then 1 else 0) :=
  restrict (incl (kept V)) _ Y (apparatus Rd Q d hd hs C H β ht h) C

theorem scores {l : ℝ} (hl : 0 < l) (ξ : ℕ → Finset V → ℝ) (p : Policy (Move Empty Empty) T)
    (t : ℕ) (b : PolicyTemperature) :
    let x := small Rd Q d hd hs C H β ht h
    let L := softEndKernel (I := Empty) (J := Empty) (X := Unit) l
    let K := fun s : kept V => L s.val
    let hk := fun (s : kept V) z => (softEndKernel_pos hl s.val z).le
    let hn := fun r z => (softEndKernel_pos hl r z).le
    (Y).softFreeEnergy L hn ξ p t = x.softFreeEnergy K hk ξ p t ∧
    (Y).gFrom ((Y).softBeliefUnder L hn ξ) p t = x.gFrom (x.softBeliefUnder K hk ξ) p t ∧
    (Y).posteriorFrom ((Y).softBeliefUnder L hn ξ) ((Y).softFreeEnergy L hn ξ) b t p =
      x.posteriorFrom (x.softBeliefUnder K hk ξ) (x.softFreeEnergy K hk ξ) b t p :=
  (ClosedTrialScores.same _ Y (apparatus Rd Q d hd hs C H β ht h) _ (softEndKernel_pos hl)
    (fun _ _ => rfl) ξ p t b).2

omit h
def atPhase (V : Type) (p : Phase) : kept V :=
  ⟨(∅, ∅, ⟨∅, ∅, p, none⟩, fun i => i.elim, ()), rfl, rfl⟩

theorem three (V : Type) [Fintype V] : Fintype.card (kept V) = 3 := by
  let e : Phase ≃ kept V := {
    toFun := atPhase V
    invFun := fun s => s.val.2.2.1.phase
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨a, b, ⟨u, v, p, i⟩, g⟩, ha, hb⟩
      have hi : i = none := by cases i with | none => rfl | some x => exact x.elim
      simp only [atPhase, Subtype.mk.injEq, Prod.mk.injEq]
      exact ⟨ha.symm, hb.symm, by rw [Subsingleton.elim u ∅, Subsingleton.elim v ∅, hi], Subsingleton.elim _ _⟩ }
  rw [← Fintype.card_congr e]; decide
namespace Example
def readers : Readers Empty Empty Unit Unit where
  reader i := i.elim
  reader_nonneg i := i.elim
  reader_sum i := i.elim
  ran := fun _ _ _ _ => 1
  ran_nonneg := fun _ _ _ _ => zero_le_one
  ran_sum := by simp
  review := fun _ _ _ _ => 1/3
  review_nonneg := fun _ _ _ _ => by norm_num
  review_sum := by norm_num [show Fintype.card Verdict = 3 by decide]
def point (f : Finset Unit) : EndPrediction Unit Empty Empty where
  mass := fun _ _ z => if z = f then 1 else 0
  nonneg := fun _ _ _ => ite_nonneg zero_le_one le_rfl
  rowsum := by simp
abbrev test (q : EndPrediction Unit Empty Empty) :=
  full readers q (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (Preference.constant (fun _ => 1) (fun _ => zero_le_one)) (Habit.uniform _) ⟨1, one_pos⟩ Nat.one_pos
def trial := restrict (incl (kept Unit)) _ (test (point ∅))
  (apparatus _ _ _ _ _ _ _ _ _ (fun _ _ => rfl)) (test (point ∅)).gen.C
theorem first : trial.gen.model.q₀ (atPhase Unit .building) = 1 := by
  simp [trial, restrict, test, full, CascadeBuild.situatedOpenBuildTrial, Readers.situatedOpenModel,
    incl, atPhase, SituatedBuildState.start, SituatedBuildState.build, SituatedBuildState.finish, start, point]
theorem control : ¬ Closed (incl (kept Unit)) (Function.Embedding.refl _) (test (point {()})) := by
  intro hc
  let r : State Unit := (∅, {()}, start, fun i => i.elim, ())
  have hz := hc.initial r (by
    rintro ⟨s, e⟩
    simpa [r] using (congrArg Prod.fst (congrArg Prod.snd e)).symm.trans s.property.2)
  simp [r, test, full, CascadeBuild.situatedOpenBuildTrial, Readers.situatedOpenModel,
    SituatedBuildState.start, SituatedBuildState.build, SituatedBuildState.finish, point] at hz
