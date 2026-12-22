/-!
# Cascade descent order

Generic vocabulary for relation reachability, acyclic descent, and the order
notions of below and meet. Strict rank increase along edges gives strict rank
increase along paths and rules out cycles.
-/

universe u

namespace DarkTower.AIF.Cascade.CascadeOrder

inductive Reach {α : Type u} (r : α → α → Prop) : α → α → Prop where
  | single : r a b → Reach r a b
  | tail : Reach r a b → r b c → Reach r a c

def acyclicDescent {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ x, ¬ Reach r x x

def Below {α : Type u} (r : α → α → Prop) (a b : α) : Prop :=
  a = b ∨ Reach r a b

def IsMeet {α : Type u} (r : α → α → Prop) (a b m : α) : Prop :=
  Below r m a ∧ Below r m b ∧
    ∀ z, Below r z a → Below r z b → Below r z m

def hasMeets {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ a b, ∃ m, IsMeet r a b m

theorem reach_increases_rank {α : Type u} (r : α → α → Prop)
    (rank : α → Nat) (edge_increases : ∀ a b, r a b → rank a < rank b)
    {a b : α} (path : Reach r a b) : rank a < rank b := by
  induction path with
  | single edge => exact edge_increases _ _ edge
  | tail path edge ih => exact Nat.lt_trans ih (edge_increases _ _ edge)

theorem acyclic_of_increasing_rank {α : Type u} (r : α → α → Prop)
    (rank : α → Nat) (edge_increases : ∀ a b, r a b → rank a < rank b) :
    acyclicDescent r := by
  intro x path
  exact (Nat.lt_irrefl (rank x))
    (reach_increases_rank r rank edge_increases path)

end DarkTower.AIF.Cascade.CascadeOrder

export DarkTower.AIF.Cascade.CascadeOrder (Reach acyclicDescent Below IsMeet hasMeets
  reach_increases_rank acyclic_of_increasing_rank Reach.single Reach.tail)
