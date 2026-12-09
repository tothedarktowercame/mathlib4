/-
Copyright (c) 2026 Joseph Corneli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Lattice

/-!
# Benefit and disbenefit as changes in what holders can do

Written by claude-27 as draft 2 on 2026-11-30 (`~/notes/claude-27/cascade-live/`), and moved here
unchanged apart from the enclosing namespace on 2026-12-09 at Joe's instruction, as the starting
point for reasoning about business models: who is benefited or harmed by an arrangement, and
which capabilities a population can hold in common. Words as Joe uses them (2026-11-30):

* a holder's *functioning* is their own working that turns what they have access to into
  things done or undergone (the body's ability to absorb water);
* their *access* is what they can reach (fresh water);
* their *capability* is what the two give together (quenching thirst). A thirsty person with
  no water has the functioning and lacks the capability.

A transfer changes access. Cultivation changes functioning. Either can change capability.

Draft 1 had an abstract set of "valued" outcomes to rule out the weapon given to a thief.
Draft 2 drops it. An *act* changes the whole world of holders. It is a benefit to a holder whose
capability grows and a disbenefit to one whose capability shrinks. The weapon is a real gain in
the thief's capability; what is wrong with it is said about the acts it makes possible: they
are disbenefits to others.
-/

namespace DarkTower.BusinessModels

namespace BenefitShape

variable {Holder Resource Outcome : Type*}

/-- One holder: what they can reach, and their own working that turns it into outcomes. -/
structure Holding (Resource Outcome : Type*) where
  access : Set Resource
  functioning : Set Resource → Set Outcome

/-- What the holder can do: their functioning applied to what they can reach. -/
def Holding.capability (h : Holding Resource Outcome) : Set Outcome :=
  h.functioning h.access

/-- Every holder's situation. -/
abbrev World (Holder Resource Outcome : Type*) := Holder → Holding Resource Outcome

/-- An act changes the world. -/
abbrev Act (Holder Resource Outcome : Type*) :=
  World Holder Resource Outcome → World Holder Resource Outcome

/-- The act is a benefit to `p` in world `w`: `p` can do strictly more afterwards. -/
def Benefits (a : Act Holder Resource Outcome) (w : World Holder Resource Outcome)
    (p : Holder) : Prop :=
  (w p).capability ⊂ (a w p).capability

/-- The act is a disbenefit to `p`: something `p` could do, `p` can no longer do. -/
def Harms (a : Act Holder Resource Outcome) (w : World Holder Resource Outcome)
    (p : Holder) : Prop :=
  ¬ (w p).capability ⊆ (a w p).capability

/-- The same act cannot be both to the same holder. -/
theorem not_benefits_and_harms (a : Act Holder Resource Outcome)
    (w : World Holder Resource Outcome) (p : Holder) :
    ¬ (Benefits a w p ∧ Harms a w p) :=
  fun ⟨hb, hh⟩ => hh hb.1

/-- A capability is described by the acts it lets its holder take. `enables h o a` reads:
holder `h`, being able to achieve outcome `o`, can take act `a`. An outcome is *dangerous in
`h`'s hands* when some act it enables is a disbenefit to someone else. -/
def Dangerous (enables : Holder → Outcome → Act Holder Resource Outcome → Prop)
    (w : World Holder Resource Outcome) (h : Holder) (o : Outcome) : Prop :=
  ∃ a, enables h o a ∧ ∃ p, p ≠ h ∧ Harms a w p

/-- The weapon given to the thief. An act can be a benefit to its recipient in the plain sense
(the recipient can do more) and at the same time add an outcome that is dangerous in their
hands. The two facts are independent, so both have to be recorded. -/
theorem benefit_can_add_danger
    (enables : Holder → Outcome → Act Holder Resource Outcome → Prop)
    (give : Act Holder Resource Outcome) (w : World Holder Resource Outcome)
    (thief : Holder) (armed : Outcome)
    (hnew : armed ∈ (give w thief).capability) (hold : armed ∉ (w thief).capability)
    (hkeep : (w thief).capability ⊆ (give w thief).capability)
    (hdanger : Dangerous enables (give w) thief armed) :
    Benefits give w thief ∧ Dangerous enables (give w) thief armed :=
  ⟨⟨hkeep, fun hback => hold (hback hnew)⟩, hdanger⟩

/-- A transfer to `p`: one more resource within reach; functioning unchanged. -/
def transfer [DecidableEq Holder] (p : Holder) (r : Resource) : Act Holder Resource Outcome :=
  fun w q => if q = p then { w q with access := insert r (w q).access } else w q

/-- Cultivation of `p`: access unchanged; functioning changes. -/
def cultivate [DecidableEq Holder] (p : Holder) (f : Set Resource → Set Outcome) :
    Act Holder Resource Outcome :=
  fun w q => if q = p then { w q with functioning := f } else w q

/-- Neither a transfer to `p` nor cultivation of `p` is, by itself, a disbenefit to anyone
else: the disbenefit, if any, comes from what `p` then does. -/
theorem transfer_harms_no_other [DecidableEq Holder] (p q : Holder) (r : Resource)
    (w : World Holder Resource Outcome) (hq : q ≠ p) :
    ¬ Harms (transfer p r) w q := by
  simp [Harms, transfer, hq]

theorem cultivate_harms_no_other [DecidableEq Holder] (p q : Holder)
    (f : Set Resource → Set Outcome) (w : World Holder Resource Outcome) (hq : q ≠ p) :
    ¬ Harms (cultivate p f) w q := by
  simp [Harms, cultivate, hq]

/-- The glass of water: the thirsty person's functioning is intact; one resource comes within
reach, and an outcome becomes achievable that was not. -/
theorem water [DecidableEq Holder] (p : Holder) (water : Resource) (quenched : Outcome)
    (w : World Holder Resource Outcome)
    (hmono : (w p).functioning (w p).access ⊆ (w p).functioning (insert water (w p).access))
    (hnew : quenched ∈ (w p).functioning (insert water (w p).access))
    (hold : quenched ∉ (w p).capability) :
    Benefits (transfer p water) w p := by
  refine ⟨?_, fun hback => hold ?_⟩
  · simpa [transfer, Holding.capability] using hmono
  · apply hback
    simpa [transfer, Holding.capability] using hnew

end BenefitShape

/-!
## Draft 3: the gain has to last (Joe, 2026-11-30: the "dark room in disguise")

"Can do strictly more afterwards" is too weak: the thief with a gun can rob a shop, and can
shoot himself. Counting what is *possible* cannot see the problem, because every old option is
still there. The problem appears only when we follow where the holder actually goes: their own
way of choosing, applied step after step. So a holder's life is given here with that way of
choosing already folded in (`next`), and capability is read along the path.
-/

namespace Horizon

variable {State Outcome : Type*}

/-- A holder's life: what they can do in each state, and the state their own way of choosing
takes them to next. -/
structure Life (State Outcome : Type*) where
  capability : State → Set Outcome
  next : State → State

/-- What the holder can do `n` steps on from `s`. -/
def Life.later (L : Life State Outcome) (s : State) (n : ℕ) : Set Outcome :=
  L.capability (L.next^[n] s)

/-- Starting from `s'` and not `s`, the holder can do strictly more right now. -/
def GainNow (L : Life State Outcome) (s s' : State) : Prop :=
  L.capability s ⊂ L.capability s'

/-- A lasting benefit: from some time on, the holder can always do strictly more than they
would have. -/
def LastingBenefit (L : Life State Outcome) (s s' : State) : Prop :=
  ∃ N, ∀ n ≥ N, L.later s n ⊂ L.later s' n

/-- A dark room in disguise: more now, and from some time on always strictly less. -/
def DarkRoom (L : Life State Outcome) (s s' : State) : Prop :=
  GainNow L s s' ∧ ∃ N, ∀ n ≥ N, L.later s' n ⊂ L.later s n

/-- A dark room is never a lasting benefit. -/
theorem darkRoom_not_lasting (L : Life State Outcome) (s s' : State)
    (h : DarkRoom L s s') : ¬ LastingBenefit L s s' := by
  rintro ⟨N, hN⟩
  obtain ⟨_, M, hM⟩ := h
  have h1 := hN (max N M) (le_max_left _ _)
  have h2 := hM (max N M) (le_max_right _ _)
  exact h1.2 h2.1

/-! ### The thief and the gun, as the smallest life that shows it -/

inductive S | free | armed | jailed
inductive O | work | rob

/-- Unarmed, he works and stays free. Armed, he can also rob; he does, and is jailed, where he
can do neither. -/
def thief : Life S O where
  capability
    | .free => {O.work}
    | .armed => {O.work, O.rob}
    | .jailed => ∅
  next
    | .free => .free
    | .armed => .jailed
    | .jailed => .jailed

theorem thief_free (n : ℕ) : thief.next^[n] S.free = S.free :=
  Function.iterate_fixed rfl n

theorem thief_armed (n : ℕ) : thief.next^[n + 1] S.armed = S.jailed := by
  rw [Function.iterate_succ_apply]
  exact Function.iterate_fixed rfl n

/-- Handing him the gun is a gain now and a dark room. -/
theorem gun_is_darkRoom : DarkRoom thief S.free S.armed := by
  refine ⟨⟨?_, fun h => ?_⟩, 1, fun n hn => ?_⟩
  · intro x hx
    exact Or.inl hx
  · have : O.rob ∈ ({O.work} : Set O) := h (Or.inr rfl)
    cases this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show thief.capability (thief.next^[m + 1] S.armed) ⊂ thief.capability (thief.next^[m + 1] S.free)
    rw [thief_armed, thief_free]
    exact Set.empty_ssubset.mpr ⟨O.work, rfl⟩

theorem gun_is_not_a_benefit : ¬ LastingBenefit thief S.free S.armed :=
  darkRoom_not_lasting _ _ _ gun_is_darkRoom

end Horizon

/-!
## Draft 4: exercising a capability is not gaining one (Joe, 2026-11-30)

The thirsty person who has water: drinking lets them do more, but "in a first order way. It
doesn't add any new capability, it just means that they can exercise their existing
capabilities." So two things were being called capability: what can be done at once in the
present state (`now`), and what the holder can get to by their own steps (`standing`). A
benefit is growth in the second.
-/

namespace Standing

variable {State Outcome : Type*}

/-- A holder: what they can do at once in each state, and the steps they can take unaided. -/
structure Holder (State Outcome : Type*) where
  now : State → Set Outcome
  own : State → State → Prop

/-- `t` can be got to from `s` by the holder's own steps. -/
def Holder.reach (H : Holder State Outcome) : State → State → Prop :=
  Relation.ReflTransGen H.own

/-- The holder's standing capability at `s`: everything they can do in some state they can get
to unaided. -/
def Holder.standing (H : Holder State Outcome) (s : State) : Set Outcome :=
  {o | ∃ t, H.reach s t ∧ o ∈ H.now t}

/-- Exercising adds nothing: after any of the holder's own steps, their standing capability is
no larger than it was. -/
theorem exercise_adds_nothing (H : Holder State Outcome) {s t : State} (h : H.reach s t) :
    H.standing t ⊆ H.standing s := by
  rintro o ⟨u, htu, ho⟩
  exact ⟨u, h.trans htu, ho⟩

/-- If the holder can also get back (drink, and be thirsty again tomorrow), it is exactly the
same. -/
theorem exercise_keeps (H : Holder State Outcome) {s t : State} (h : H.reach s t)
    (back : H.reach t s) : H.standing t = H.standing s :=
  Set.Subset.antisymm (exercise_adds_nothing H h) (exercise_adds_nothing H back)

/-- A benefit: the standing capability strictly grows. -/
def Benefit (H : Holder State Outcome) (s s' : State) : Prop :=
  H.standing s ⊂ H.standing s'

/-- So a benefit is never something the holder could have got to by exercising what they
already had. -/
theorem benefit_is_not_exercise (H : Holder State Outcome) {s s' : State}
    (hb : Benefit H s s') : ¬ H.reach s s' :=
  fun h => hb.2 (exercise_adds_nothing H h)

end Standing

/-!
## Draft 5: gaining by one's own activity (Joe, 2026-11-30, after Spinoza)

Draft 4's last theorem proves too much. Read as "what the holder could in principle get to",
standing capability never grows by the holder's own activity, so self-teaching would be no
gain. Joe: Spinoza would deny that while still denying free will; self-teaching is
demonstrably a gain of capability.

Denying free will is already how `Horizon.Life` is built: the holder's way of choosing is
folded into `next`, and there is one path. On that path the question is not what could have
been reached but what the holder can actually do at each time. A gain by one's own activity is
then the same statement as a lasting benefit from someone else, with the holder's own earlier
state as the baseline.
-/

namespace Horizon

variable {State Outcome : Type*}

/-- The holder gains by their own activity: from some time on, they can always do strictly
more than they can at `s`. -/
def SelfGain (L : Life State Outcome) (s : State) : Prop :=
  ∃ N, ∀ n ≥ N, L.capability s ⊂ L.later s n

/-! ### Drinking: exercise. Thirsty and hydrated alternate; nothing lasts. -/

inductive D | thirsty | hydrated
inductive A | drink | walk

def drinker : Life D A where
  capability
    | .thirsty => {A.drink}
    | .hydrated => {A.drink, A.walk}
  next
    | .thirsty => .hydrated
    | .hydrated => .thirsty

theorem drinker_cycle (m : ℕ) : drinker.next^[2 * m] D.thirsty = D.thirsty := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed rfl m

/-- Drinking makes more possible for a while (hydrated, one can also walk), and is not a gain:
the holder is thirsty again, infinitely often. -/
theorem drinking_is_not_a_gain : ¬ SelfGain drinker D.thirsty := by
  rintro ⟨N, hN⟩
  have h := hN (2 * N) (by omega)
  unfold Life.later at h
  rw [drinker_cycle] at h
  exact (ssubset_irrefl _) h

/-! ### Learning: the same holder, by their own steps, ends able to do more, and stays so. -/

inductive Lr | novice | skilled
inductive W | read | write

def learner : Life Lr W where
  capability
    | .novice => {W.read}
    | .skilled => {W.read, W.write}
  next
    | .novice => .skilled
    | .skilled => .skilled

theorem learner_skilled (n : ℕ) : learner.next^[n + 1] Lr.novice = Lr.skilled := by
  rw [Function.iterate_succ_apply]
  exact Function.iterate_fixed rfl n

/-- Self-teaching is a gain, with nobody else involved and no choice in the model. -/
theorem self_teaching_is_a_gain : SelfGain learner Lr.novice := by
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show learner.capability Lr.novice ⊂ learner.capability (learner.next^[m + 1] Lr.novice)
  rw [learner_skilled]
  refine ⟨fun x hx => Or.inl hx, fun h => ?_⟩
  have : W.write ∈ ({W.read} : Set W) := h (Or.inr rfl)
  cases this

end Horizon

/-!
## Draft 6: no protagonist is needed (Joe, 2026-11-30)

"An ant colony has the capability to make an ant hill, but no single ant has that capability.
So, capability can in this way be referred entirely to construction."

Nothing in `Horizon` or `Standing` mentions a self: a `Life` is states, what can be done in
each, and how it goes on. What the earlier sections called a holder is the place where a
construction runs. Here that place is an assembly of parts, and the capability of an assembly
is not made up of the capabilities of its parts.
-/

namespace Assembly

variable {Part Outcome : Type*}

/-- What each assembly of parts can do. -/
abbrev Can (Part Outcome : Type*) := Set Part → Set Outcome

/-- An outcome belongs to the assembly and to none of its parts taken alone. -/
def Collective (can : Can Part Outcome) (S : Set Part) (o : Outcome) : Prop :=
  o ∈ can S ∧ ∀ p ∈ S, o ∉ can {p}

/-- If an outcome is collective, no way of sharing the assembly's capability out among its
members accounts for it. -/
theorem collective_not_from_parts (can : Can Part Outcome) (S : Set Part) (o : Outcome)
    (h : Collective can S o) : o ∉ ⋃ p ∈ S, can {p} := by
  simp only [Set.mem_iUnion, not_exists]
  exact fun p hp => h.2 p hp

/-! ### The colony -/

inductive Ant | a | b
inductive Built | hill

/-- Two ants together build a hill; fewer build nothing. -/
def colony : Can Ant Built :=
  fun S => {o | o = Built.hill ∧ Ant.a ∈ S ∧ Ant.b ∈ S}

theorem hill_is_collective : Collective colony Set.univ Built.hill := by
  refine ⟨⟨rfl, trivial, trivial⟩, fun p _ h => ?_⟩
  obtain ⟨_, ha, hb⟩ := h
  cases p
  · exact absurd hb (by simp)
  · exact absurd ha (by simp)

end Assembly

/-!
## Draft 7: the population level (Joe, 2026-11-30)

"Nothing we've said denies that individuals in a normal sense exist, nor that they cannot
benefit ... What it says is that the 'capability' route to benefit is overall a population
level of analysis."

One member who can is a witness. The population's capability is that every member can. A member
may also have something only because others lack it.
-/

namespace Population

variable {Member Outcome : Type*}

/-- Some member of `P` can: a witness. -/
def Witnessed (can : Member → Set Outcome) (P : Set Member) (o : Outcome) : Prop :=
  ∃ m ∈ P, o ∈ can m

/-- Every member of `P` can: the population's capability. -/
def Held (can : Member → Set Outcome) (P : Set Member) (o : Outcome) : Prop :=
  ∀ m ∈ P, o ∈ can m

/-- A capability of a population with anyone in it has a witness. -/
theorem held_witnessed (can : Member → Set Outcome) (P : Set Member) (o : Outcome)
    (hne : P.Nonempty) (h : Held can P o) : Witnessed can P o :=
  let ⟨m, hm⟩ := hne
  ⟨m, hm, h m hm⟩

/-- A witness does not make a capability: one member who cannot is enough to refute it,
however many can. -/
theorem witness_is_not_capability (can : Member → Set Outcome) (P : Set Member) (o : Outcome)
    (m : Member) (hm : m ∈ P) (hno : o ∉ can m) : ¬ Held can P o :=
  fun h => hno (h m hm)

/-- `o` is had at others' expense under `rule`: `rule` says who can have `o` given who else has
it, and it never allows everyone in `P` at once. -/
def Exclusive (rule : Set Member → Prop) (P : Set Member) : Prop :=
  ¬ rule P

/-- What is exclusive can be witnessed and can never become the population's capability under
that rule. -/
theorem exclusive_never_held (rule : Set Member → Prop) (P : Set Member)
    (can : Member → Set Outcome) (o : Outcome)
    (hrule : ∀ Q : Set Member, (∀ m ∈ Q, o ∈ can m) → rule Q)
    (hex : Exclusive rule P) : ¬ Held can P o :=
  fun h => hex (hrule P h)

/-- A capability proper: the population is not empty, and every member can. With nobody in the
population the second half holds for no reason, so it is excluded (Joe, 2026-11-30: "shrink to
a population of 0 then ... we could talk about something, but not about a 'capability'"). -/
def Capability (can : Member → Set Outcome) (P : Set Member) (o : Outcome) : Prop :=
  P.Nonempty ∧ Held can P o

theorem no_capability_of_nobody (can : Member → Set Outcome) (o : Outcome) :
    ¬ Capability can (∅ : Set Member) o :=
  fun h => Set.not_nonempty_empty h.1

/-- And without the exclusion it would hold, emptily, for everything. -/
theorem held_of_nobody (can : Member → Set Outcome) (o : Outcome) :
    Held can (∅ : Set Member) o :=
  fun _ hm => absurd hm (Set.notMem_empty _)

end Population

end DarkTower.BusinessModels
