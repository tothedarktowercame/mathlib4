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

namespace Joining

/-- The map is a partial map from the blend of the source square to the named
part of the target square, and the two squares are different. -/
def WellFormed (sq : Nat → Square) (j : Joining) : Prop :=
  j.src ≠ j.tgt ∧ j.map.wellFormed (sq j.src).B ((sq j.tgt).object (cornerRole j.corner)) = true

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

end DarkTower.AIF.CascadeOfSquares
