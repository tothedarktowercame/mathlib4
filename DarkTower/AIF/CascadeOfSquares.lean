import DarkTower.AIF.Construction
import DarkTower.WarMachine.ThreeHalvesBlend

/-!
# A cascade as squares joined at corners

Two modules describe a pattern as a square, from two sides, and nothing joined
them.

* `WarMachine.ThreeHalvesBlend` (October 2026) has the **pattern**: a `Square`
  of four theories, ground `G`, inputs `I₁` and `I₂`, blend `B`, with the four
  maps between them, on Goguen's 3/2 carrier (ordered partial maps). Squares
  are joined there by a `Gluing`: an isomorphism between a whole part of one
  square and a whole part of another.
* `AIF.Construction` (December 2026) has the **fit**: a `DoubleSquare` of four
  sets of particulars, joined by `Meets`: the THEN of one square yields a
  particular that a corner of another needs.

Under the reading IF = `I₁`, HOWEVER = `I₂`, BECAUSE = `G`, THEN = `B`
(Joe, 2026-10-16), this module puts the two together.

* An **occurrence** (`Occurrence`) is a square together with, for each of its
  four parts, which particular each element of that part is fitted to. That
  is the eight things of a doubled square: four parts and four sets of data.
  `Occurrence.holds` is the set of particulars a part is fitted to, which is
  what `DoubleSquare` records.
* A **joining** (`Joining`) is a partial map from the blend of one square
  into one receiving corner of another. It need not be total, onto, or an
  isomorphism: it says which elements of what the first pattern yields are
  taken as which elements of what the second needs. A `Gluing` out of a blend
  is the special case where the map is an isomorphism of the whole part.
* A joining **agrees** with the fit (`Joining.Agrees`) when joined elements
  are fitted to corresponding particulars. With correspondence taken as
  equality this is the shared datum, three things at the corner; with any
  other relation it is two data judged to correspond, four at the corner.
* When a joining agrees by equality and joins anything, the two fitted
  squares share a particular at that corner (`holds_inter_nonempty`): that is
  `Construction.Meets`.

## The picture

The cover of Alexander, Ishikawa and Silverstein, *A Pattern Language Which
Generates Multi-Service Centers* (Center for Environmental Structure, 1968),
reprinted as Figure 1 of Moran, "(Artificial, Intelligent) Architecture"
(Architectural Record, March 1971, p. 133: "Cascade of 64 patterns"), draws a
cascade as circles joined by arrows: one circle at the top, two at the bottom,
and in between circles with several arrows in and several out, with no arrow
leading back. Here a circle is an occurrence and an arrow is a joining
(`arrow`). Several arrows into one circle are several joinings into its three
receiving corners, and several may land on one corner, each supplying some of
that corner's elements. So a corner fed by more than one arrow is itself put
together from what feeds it. A `Gluing`, being an isomorphism of whole parts,
cannot express that; a `Joining` can.

`IsCascade` asks for what the picture shows: no arrow leads back (`acyclic`),
the whole is in one piece (`connected`), and every element of every receiving
corner is either supplied by a joining or marked as coming from the situation
(`covered`). The picture has one top circle; that is not asked for here, since
the situation can supply several squares directly.

Moran also reports that the Center had come to "view the structure in terms of
a set of conceptual design units with the patterns serving as complete links
between these concepts". That is the same structure read the other way round:
the particulars are the points, and each square links three sets of them to a
fourth.

## Two joinings into one corner

When two joinings land on the same corner, what they supply together depends
on how their images overlap (Joe, 2026-12-13: "in some cases the joining is
just a parallel data transfer, not a blend ... a 'degenerate' blend is one
that strictly juxtaposes the inputs, whereas another degenerate one is one
that simply identifies them").

* `overlap j k` is the set of corner elements both supply. It plays the part
  of the ground of a blend of the two: what the two inputs have in common.
* **Juxtaposed** (`Juxtaposed`): the overlap is empty. Each supplies its own
  elements and nothing is identified. This is a parallel transfer of data.
  What they supply together has as many elements as the two separately
  (`card_supplied_of_juxtaposed`).
* **Identified** (`Identified`): the images are equal. Each supplies exactly
  what the other does (`card_supplied_of_identified`).
* Anything in between is a blend in the proper sense: some elements are
  identified and some are not. In every case the count is
  `card_supplied_add_card_overlap`: together = one + other − overlap.
* The two degenerate cases coincide only when neither joining supplies
  anything (`image_empty_of_juxtaposed_of_identified`).

`Construction.IsCascade` requires that no particular has two makers. On this
side that forces every pair of joinings into one corner to be juxtaposed
(`juxtaposed_of_disjoint_yields`): the December cascade is the case in which
every corner with several feeders is a parallel transfer and no blending
happens at a corner.

In the connectives of BV logic as read in `futon5a/holes/excursions/
E-the-dark-tower-2.md`, juxtaposition is the tensor (the feeders cannot
influence one another). Identification, an order between the feeders (seq)
and a choice between them (either one suffices) are different things that an
overlap alone does not tell apart; they are not stated here.

Particulars are kept in a `Finset`, so two feeders fitted to the same
particular count once. Where two sources that say the same thing should count
twice (two independent reviews), a set is the wrong carrier and a multiset is
needed; that is not stated here either.

## Not done

* That a `Gluing` out of a blend gives a `Joining` is not proved here:
  `Gluing.wellFormed` is private to its module.
* Nothing relates a corner fed by several joinings to a 3/2-colimit of what
  feeds it (Goguen 1999, Appendix B, Theorem 13, which is stated for connected
  diagrams).
* The order of application and what `Construction` proves about a cascade
  (`actionsNow`, `follow`) are not restated for this form.
-/

namespace DarkTower.AIF.CascadeOfSquares

open DarkTower.WarMachine
open DarkTower.WarMachine.ThreeHalvesBlend
open DarkTower.AIF

variable {V : Type*} [DecidableEq V]

/-- The part of a square a receiving corner is: IF is the first input,
HOWEVER the second, BECAUSE the ground. THEN, the blend, receives nothing. -/
def cornerRole : Corner → Role
  | .condition => .I₁
  | .however => .I₂
  | .because => .G

/-- A pattern used on particulars: the square, and for each of its four parts
the particular each element of the part is fitted to, if any. -/
structure Occurrence (V : Type*) where
  square : Square
  fit : Role → Nat → Option V

namespace Occurrence

/-- The particulars a part is fitted to. -/
def holds (o : Occurrence V) (r : Role) : Finset V :=
  (o.square.object r).elems.biUnion fun x => (o.fit r x).toFinset

/-- Every element of every part has a particular. An occurrence that is not
fitted names a part with no match, and the citation is void. -/
def Fitted (o : Occurrence V) : Prop :=
  ∀ r, ∀ x ∈ (o.square.object r).elems, (o.fit r x).isSome

theorem mem_holds {o : Occurrence V} {r : Role} {x : Nat} {v : V}
    (hx : x ∈ (o.square.object r).elems) (hv : o.fit r x = some v) : v ∈ o.holds r := by
  unfold holds
  exact Finset.mem_biUnion.mpr ⟨x, hx, by simp [hv]⟩

end Occurrence

/-- A joining: which elements of what square `src` yields are taken as which
elements of corner `corner` of square `tgt`. -/
structure Joining where
  src : Nat
  tgt : Nat
  corner : Corner
  map : PMap
  deriving DecidableEq

namespace Joining

/-- The map is a partial map from the blend of the source square to the named
part of the target square, and the two squares are different. -/
def WellFormed (sq : Nat → Square) (j : Joining) : Prop :=
  j.src ≠ j.tgt ∧ j.map.wellFormed (sq j.src).B ((sq j.tgt).object (cornerRole j.corner)) = true

instance (sq : Nat → Square) (j : Joining) : Decidable (j.WellFormed sq) := by
  unfold WellFormed; infer_instance

/-- The joining agrees with the fit, up to the correspondence `R` between
particulars: joined elements are fitted to corresponding particulars. -/
def Agrees (occ : Nat → Occurrence V) (R : V → V → Prop) (j : Joining) : Prop :=
  ∀ p ∈ j.map.rel, ∀ v w, (occ j.src).fit .B p.1 = some v →
    (occ j.tgt).fit (cornerRole j.corner) p.2 = some w → R v w

end Joining

/-- **A joining that agrees by equality is a meeting.** If the joining joins
at least one element, both occurrences are fitted, and joined elements are
fitted to the same particular, then what the source's THEN is fitted to and
what the target's corner is fitted to have a particular in common. -/
theorem holds_inter_nonempty (occ : Nat → Occurrence V) (j : Joining)
    (hw : j.WellFormed fun i => (occ i).square) (hne : j.map.rel.Nonempty)
    (hs : (occ j.src).Fitted) (ht : (occ j.tgt).Fitted) (ha : j.Agrees occ Eq) :
    ((occ j.src).holds .B ∩ (occ j.tgt).holds (cornerRole j.corner)).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  have hmem := (PMap.wellFormed_parts hw.2).1 p hp
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs .B p.1 hmem.1)
  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp (ht (cornerRole j.corner) p.2 hmem.2)
  have hvw : v = w := ha p hp v w hv hw'
  refine ⟨v, Finset.mem_inter.mpr ⟨Occurrence.mem_holds hmem.1 hv, ?_⟩⟩
  exact Occurrence.mem_holds hmem.2 (hvw ▸ hw')

/-! ## Two joinings into one corner -/

namespace Joining

/-- The elements of the corner that the joining supplies. -/
def image (j : Joining) : Finset Nat := j.map.rel.image Prod.snd

/-- The corner elements both joinings supply: what the two have in common. -/
def overlap (j k : Joining) : Finset Nat := j.image ∩ k.image

/-- What the two supply together. -/
def supplied (j k : Joining) : Finset Nat := j.image ∪ k.image

/-- A parallel transfer: no corner element is supplied by both. -/
def Juxtaposed (j k : Joining) : Prop := Disjoint j.image k.image

/-- Each supplies exactly what the other does. -/
def Identified (j k : Joining) : Prop := j.image = k.image

theorem juxtaposed_iff_overlap_empty (j k : Joining) :
    j.Juxtaposed k ↔ j.overlap k = ∅ := Finset.disjoint_iff_inter_eq_empty

/-- Together = one + other − overlap. -/
theorem card_supplied_add_card_overlap (j k : Joining) :
    (j.supplied k).card + (j.overlap k).card = j.image.card + k.image.card :=
  Finset.card_union_add_card_inter _ _

theorem card_supplied_of_juxtaposed {j k : Joining} (h : j.Juxtaposed k) :
    (j.supplied k).card = j.image.card + k.image.card :=
  Finset.card_union_of_disjoint h

theorem card_supplied_of_identified {j k : Joining} (h : j.Identified k) :
    (j.supplied k).card = j.image.card := by
  unfold supplied; rw [← h, Finset.union_self]

/-- The two degenerate cases coincide only when nothing is supplied. -/
theorem image_empty_of_juxtaposed_of_identified {j k : Joining}
    (hj : j.Juxtaposed k) (hi : j.Identified k) : j.image = ∅ := by
  unfold Juxtaposed at hj
  rw [← hi] at hj
  exact Finset.eq_empty_of_forall_notMem fun y hy => Finset.disjoint_left.mp hj hy hy

end Joining

/-- **Where no particular has two makers, joinings into one corner are
juxtaposed.** If two fitted squares yield disjoint sets of particulars, and
two joinings from them into the same corner of a third fitted square agree
with the fit by equality, then no element of that corner is supplied by
both. -/
theorem juxtaposed_of_disjoint_yields (occ : Nat → Occurrence V) (j k : Joining)
    (hjw : j.WellFormed fun i => (occ i).square) (hkw : k.WellFormed fun i => (occ i).square)
    (htgt : j.tgt = k.tgt) (hcor : j.corner = k.corner)
    (hjs : (occ j.src).Fitted) (hks : (occ k.src).Fitted) (ht : (occ j.tgt).Fitted)
    (hja : j.Agrees occ Eq) (hka : k.Agrees occ Eq)
    (hd : Disjoint ((occ j.src).holds .B) ((occ k.src).holds .B)) :
    j.Juxtaposed k := by
  unfold Joining.Juxtaposed
  rw [Finset.disjoint_left]
  intro y hyj hyk
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hyj
  obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp hyk
  have hpm := (PMap.wellFormed_parts hjw.2).1 p hp
  have hqm := (PMap.wellFormed_parts hkw.2).1 q hq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hjs .B p.1 hpm.1)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hks .B q.1 hqm.1)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (ht (cornerRole j.corner) p.2 hpm.2)
  have hvu : v = u := hja p hp v u hv hu
  have hu' : (occ k.tgt).fit (cornerRole k.corner) q.2 = some u := by
    rw [← htgt, ← hcor, hqy]; exact hu
  have hwu : w = u := hka q hq w u hw hu'
  have h1 : u ∈ (occ j.src).holds .B := hvu ▸ Occurrence.mem_holds hpm.1 hv
  have h2 : u ∈ (occ k.src).holds .B := hwu ▸ Occurrence.mem_holds hqm.1 hw
  exact Finset.disjoint_left.mp hd h1 h2

/-- An arrow of the picture: some joining runs from square `a` to square `b`. -/
def arrow (js : Finset Joining) (a b : Nat) : Prop :=
  ∃ j ∈ js, j.src = a ∧ j.tgt = b

/-- What the situation supplies directly: for each square and receiving
corner, the elements of that part taken from the situation and not from
another square. -/
abbrev FromSituation := Nat → Corner → Finset Nat

/-- **A cascade of squares**: `n` occurrences and a set of joinings among
them, such that every joining is well formed and agrees with the fit up to
`R`, no chain of arrows leads back to where it started, any two squares are
connected by arrows taken in either direction, and every element of every
receiving corner is supplied by a joining or by the situation. With no
squares this holds vacuously, as the "do nothing" cascade. -/
structure IsCascade (n : Nat) (occ : Nat → Occurrence V) (R : V → V → Prop)
    (js : Finset Joining) (sit : FromSituation) : Prop where
  inRange : ∀ j ∈ js, j.src < n ∧ j.tgt < n
  wellFormed : ∀ j ∈ js, j.WellFormed fun i => (occ i).square
  fitted : ∀ i < n, (occ i).Fitted
  agrees : ∀ j ∈ js, j.Agrees occ R
  acyclic : acyclicDescent (arrow js)
  connected : ∀ a < n, ∀ b < n,
    Relation.ReflTransGen (fun x y => arrow js x y ∨ arrow js y x) a b
  covered : ∀ i < n, ∀ c : Corner, ∀ y ∈ ((occ i).square.object (cornerRole c)).elems,
    y ∈ sit i c ∨ ∃ j ∈ js, j.tgt = i ∧ j.corner = c ∧ ∃ p ∈ j.map.rel, p.2 = y

/-- In a cascade, every joining that joins anything and agrees by equality
shows as a shared particular between the two fitted squares. -/
theorem IsCascade.shared_particular {n : Nat} {occ : Nat → Occurrence V}
    {js : Finset Joining} {sit : FromSituation} (h : IsCascade n occ Eq js sit)
    {j : Joining} (hj : j ∈ js) (hne : j.map.rel.Nonempty) :
    ((occ j.src).holds .B ∩ (occ j.tgt).holds (cornerRole j.corner)).Nonempty :=
  holds_inter_nonempty occ j (h.wellFormed j hj) hne
    (h.fitted _ (h.inRange j hj).1) (h.fitted _ (h.inRange j hj).2) (h.agrees j hj)

/-- No squares and no joinings: the "do nothing" cascade. -/
theorem isCascade_zero (occ : Nat → Occurrence V) (R : V → V → Prop) (sit : FromSituation) :
    IsCascade 0 occ R ∅ sit where
  inRange := fun j hj => absurd hj (Finset.notMem_empty j)
  wellFormed := fun j hj => absurd hj (Finset.notMem_empty j)
  fitted := fun i hi => absurd hi (Nat.not_lt_zero i)
  agrees := fun j hj => absurd hj (Finset.notMem_empty j)
  acyclic := by
    have key : ∀ a b, ¬ arrow (∅ : Finset Joining) a b := by
      rintro a b ⟨j, hj, -⟩; exact Finset.notMem_empty j hj
    intro x hx
    cases hx with
    | single h => exact key _ _ h
    | tail _ h => exact key _ _ h
  connected := fun a ha => absurd ha (Nat.not_lt_zero a)
  covered := fun i hi => absurd hi (Nat.not_lt_zero i)

/-! ## Checking a given cascade, and the order in which it fills -/

/-- If every arrow goes from a lower rank to a higher one, no chain of arrows
leads back. -/
theorem acyclic_of_rank (js : Finset Joining) (d : Nat → Nat)
    (h : ∀ j ∈ js, d j.src < d j.tgt) : acyclicDescent (arrow js) := by
  have key : ∀ a b, Reach (arrow js) a b → d a < d b := by
    intro a b hab
    induction hab with
    | single hr => obtain ⟨j, hj, rfl, rfl⟩ := hr; exact h j hj
    | tail _ hr ih => obtain ⟨j, hj, rfl, rfl⟩ := hr; exact lt_trans ih (h j hj)
  intro x hx
  exact lt_irrefl _ (key x x hx)

/-- If every square but the root is linked, in either direction, to a square
nearer the root, then any two squares are connected. -/
theorem connected_of_tree (n : Nat) (js : Finset Joining) (root : Nat) (parent dist : Nat → Nat)
    (h : ∀ i < n, i = root ∨ (parent i < n ∧ dist (parent i) < dist i ∧
      (arrow js i (parent i) ∨ arrow js (parent i) i))) :
    ∀ a < n, ∀ b < n, Relation.ReflTransGen (fun x y => arrow js x y ∨ arrow js y x) a b := by
  have toRoot : ∀ k, ∀ a < n, dist a ≤ k →
      Relation.ReflTransGen (fun x y => arrow js x y ∨ arrow js y x) a root := by
    intro k
    induction k with
    | zero =>
      intro a ha hd
      rcases h a ha with rfl | ⟨_, hlt, _⟩
      · exact Relation.ReflTransGen.refl
      · omega
    | succ k ih =>
      intro a ha hd
      rcases h a ha with rfl | ⟨hp, hlt, hlink⟩
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head hlink (ih (parent a) hp (by omega))
  have sym : ∀ x y, Relation.ReflTransGen (fun x y => arrow js x y ∨ arrow js y x) x y →
      Relation.ReflTransGen (fun x y => arrow js x y ∨ arrow js y x) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih
  intro a ha b hb
  exact (toRoot (dist a) a ha le_rfl).trans (sym _ _ (toRoot (dist b) b hb le_rfl))

/-- Square `i` can be applied once the squares in `done` have yielded: every
element of each of its receiving corners comes from the situation or from a
joining whose source is in `done`. -/
def canFire (occ : Nat → Occurrence V) (joins : List Joining) (sit : FromSituation)
    (done : Finset Nat) (i : Nat) : Bool :=
  [Corner.condition, Corner.however, Corner.because].all fun c =>
    decide (∀ y ∈ ((occ i).square.object (cornerRole c)).elems,
      y ∈ sit i c ∨ ∃ j ∈ joins, j.tgt = i ∧ j.corner = c ∧ j.src ∈ done ∧ ∃ p ∈ j.map.rel, p.2 = y)

/-- The squares that have yielded after `k` rounds, when in each round every
square that can be applied is applied. -/
def rounds (n : Nat) (occ : Nat → Occurrence V) (joins : List Joining) (sit : FromSituation) :
    Nat → Finset Nat
  | 0 => ∅
  | k + 1 => rounds n occ joins sit k ∪
      (Finset.range n).filter fun i => canFire occ joins sit (rounds n occ joins sit k) i

end DarkTower.AIF.CascadeOfSquares
