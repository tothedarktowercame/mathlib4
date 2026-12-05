import DarkTower.WarMachine.Proof2.ContainmentOrder

/-!
# A fitted square as an applied pattern; joins on shared tokens; the want it names

DRAFT for Joe's reading (claude-27, 2026-12-05). Nothing is built on this module yet.

**What it states.** A design pattern is a square (`ThreeHalvesBlend.Square`): a ground and two
inputs with a blend (Goguen 1999, Appendix B, Definitions 6 and 7, `refs/goguen1999.txt:1505-1514`;
houseboat and boathouse as two blends of one pair of inputs, `refs/goguen1999.txt:982-985`; the
computational form is Eppe et al. 2018,
`refs/eppe2018.txt:332-336`, the blend as a colimit over maps "between the generic space and the
input concepts"). Joe's reading (2026-10-16, 2026-12-02, 2026-12-05): IF and HOWEVER are the two
inputs, two conditions that hold together and trace a tension; BECAUSE is the ground, a regularity,
"the causal engine that produces the THEN"; THEN is the blend, what the regularity yields under
both conditions. When a pattern is fitted to a piece of work, each of these is stated for that
work.

This module says what such a fitted square is *as a unit of a cascade*, in the vocabulary the
score already uses (`CascadeTransition.InterpretedPattern`):

* it needs the particulars its IF and its HOWEVER say hold: both, because both inputs of a blend
  are present (HOWEVER is not a list of things that must be absent);
* it makes the tokens of its THEN's checks;
* it fires with the chance that its ground's regularity is in effect on this work;
* separately, it may name tokens whose presence spoils what it yields. These do not come from
  HOWEVER. In the worked example (futon2
  `holes/labs/E-interpret-at-the-click/stop-5a-glued-squares-M-typed-memories.edn`) the one such
  token comes from a pattern recruited because it bears against the plan.

**Joining.** Two fitted squares join when one makes a token the other needs. That is exactly the
containment order the co-application score already uses (`Proof2.ContainmentOrder`), so no second
order is introduced (`feeds_iff_containmentOrder`). A family of fitted squares is joinable when no
token has two makers and the joins have no cycle. These are the two combinatorial conditions that
single out string diagrams among hypergraph cospans: acyclicity (Fritz and Liang 2022,
Definition 3.5, `refs/fritzliang2022.txt:492-495`) and left monogamy (Definition 3.6,
`refs/fritzliang2022.txt:506-514`). The causal reading is Lorenz and Tull 2023 (arXiv:2304.07638):
an open causal model is a causal model in which the input variables have no mechanism
(Definition 50, `refs/lorenztull2023.txt:2098-2114`), and two are composed in sequence "by
plugging them together whenever the outputs O of D match the inputs I of D′"
(`refs/lorenztull2023.txt:2211-2216`), which on the underlying graphs is identification of
outputs with inputs, "formally, via pushout" (Remark 59, `refs/lorenztull2023.txt:2268-2272`).
Read this way a fitted square is a small open model: what its IF and HOWEVER say holds are its
inputs, its THEN's tokens are its outputs, and `feeds` says an output of one is an input of
another. The gluing in `futon3c/src/futon3c/diagramprover/causal/open_theory.clj` joins any number
at once along shared names and refuses on a second maker or a cycle; it is not their binary
composition, and this module claims no more than the two conditions above.

**The want.** A want is a set of tokens. It is named by a family of fitted squares when every one
of its tokens is among the tokens some square's THEN makes. A token that is neither held already
nor made by the square that fires is not held afterwards (`not_mem_after_step`), so a want that no
THEN names cannot be brought about by the cascade.

**Left open on purpose.** How the chance `inEffect` is obtained; whether an absence must hold only
when the square fires (as `guard` has it) or throughout; what a square's ground contributes beyond
that chance. The literature read so far does not settle these and the module does not either.
-/

namespace DarkTower.WarMachine.FittedSquarePattern

open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.ContainmentOrder

variable {ι V : Type*} [Fintype V] [DecidableEq V]

/-- A square fitted to one piece of work, as far as a cascade needs it. -/
structure FittedSquare (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The particulars the fitted IF says hold. -/
  ifHolds : Finset V
  /-- The particulars the fitted HOWEVER says hold. -/
  howeverHolds : Finset V
  /-- The tokens of the fitted THEN's checks. -/
  yields : Finset V
  /-- Tokens whose presence spoils what the square yields. Not from HOWEVER. -/
  spoiledBy : Finset V
  /-- The chance that the ground's regularity is in effect on this work. -/
  inEffect : ℝ
  inEffect_nonneg : 0 ≤ inEffect
  inEffect_le_one : inEffect ≤ 1

/-- The fitted square as the unit the score consumes. -/
def applied (q : FittedSquare V) : InterpretedPattern V where
  consumes := q.ifHolds ∪ q.howeverHolds
  produces := q.yields
  forbids := q.spoiledBy
  theta := q.inEffect
  theta_nonneg := q.inEffect_nonneg
  theta_le_one := q.inEffect_le_one

/-- A fitted square can fire exactly when its IF holds, its HOWEVER holds, nothing that spoils it
is present, and its THEN is not already achieved. -/
theorem guard_applied_iff (q : FittedSquare V) (s : Finset V) :
    CascadeTransition.guard (applied q) s ↔
      q.ifHolds ⊆ s ∧ q.howeverHolds ⊆ s ∧ Disjoint q.spoiledBy s ∧ ¬ q.yields ⊆ s := by
  unfold CascadeTransition.guard applied
  simp only [Finset.union_subset_iff]
  tauto

/-- HOWEVER is something that holds: a square whose HOWEVER names a particular that is absent
cannot fire. -/
theorem not_guard_of_however_missing (q : FittedSquare V) (s : Finset V) {t : V}
    (ht : t ∈ q.howeverHolds) (hs : t ∉ s) : ¬ CascadeTransition.guard (applied q) s := by
  intro h
  exact hs (((guard_applied_iff q s).1 h).2.1 ht)

/-- One step of a fitted square leaves a state unchanged or adds exactly its THEN's tokens. -/
theorem step_cases (q : FittedSquare V) (s s' : Finset V)
    (h : patternKernel (applied q) s s' ≠ 0) : s' = s ∪ q.yields ∨ s' = s := by
  by_contra hne
  have hne := not_or.mp hne
  apply h
  unfold patternKernel
  simp [applied, hne.1, hne.2]

/-- A token that is neither held nor among the square's THEN tokens is not held after the square
fires. -/
theorem not_mem_after_step (q : FittedSquare V) (s s' : Finset V) {t : V}
    (hs : t ∉ s) (hy : t ∉ q.yields) (h : patternKernel (applied q) s s' ≠ 0) : t ∉ s' := by
  rcases step_cases q s s' h with rfl | rfl
  · simp [hs, hy]
  · exact hs

/-- Square `a` feeds square `b` when `a`'s THEN makes a token that `b`'s IF or HOWEVER needs. -/
def feeds (sq : ι → FittedSquare V) (a b : ι) : Prop :=
  a ≠ b ∧ ((sq a).yields ∩ ((sq b).ifHolds ∪ (sq b).howeverHolds)).Nonempty

/-- The order between fitted squares is the containment order of their applied patterns: the
order the co-application score already uses. -/
theorem feeds_iff_containmentOrder (sq : ι → FittedSquare V) (a b : ι) :
    feeds sq a b ↔ containmentOrder (fun i => applied (sq i)) a b :=
  Iff.rfl

/-- No token has two makers (left monogamy, Fritz and Liang 2022, Definition 3.6). -/
def OneMaker (sq : ι → FittedSquare V) : Prop :=
  ∀ a b, a ≠ b → Disjoint (sq a).yields (sq b).yields

/-- A family of fitted squares can be joined into one cascade: one maker per token, and no cycle
among the joins (Fritz and Liang 2022, Definitions 3.5 and 3.6). -/
def Joinable (sq : ι → FittedSquare V) : Prop :=
  OneMaker sq ∧ acyclicDescent (feeds sq)

/-- A want is named by the family when each of its tokens is made by some square's THEN. -/
def WantNamed [Fintype ι] (sq : ι → FittedSquare V) (want : Finset V) : Prop :=
  want ⊆ Finset.univ.biUnion (fun i => (sq i).yields)

/-- If a want is not named, it has a token that no square's step can add. -/
theorem exists_unmade_of_not_wantNamed [Fintype ι] (sq : ι → FittedSquare V) (want : Finset V)
    (h : ¬ WantNamed sq want) : ∃ t ∈ want, ∀ i, t ∉ (sq i).yields := by
  unfold WantNamed at h
  rw [Finset.not_subset] at h
  obtain ⟨t, ht, hn⟩ := h
  refine ⟨t, ht, fun i hi => hn ?_⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi⟩

end DarkTower.WarMachine.FittedSquarePattern
