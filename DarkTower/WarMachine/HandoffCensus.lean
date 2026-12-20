import Mathlib.Data.Finset.Card

/-!
# Generic handoff census assurance

This module is deliberately not AIF-specific.  A generated adapter supplies
the finite names discovered from exact source bytes, the registered names,
the verified names, and the two source digests.  The theorem below says what
the checker may claim once those finite inclusions have been established.

It does not claim that today's Clojure scanner exports these populations
faithfully; that boundary is discharged per generated, digest-bound census.
-/

namespace DarkTower.WarMachine.HandoffCensus

structure Census where
  discovered : Finset String
  registered : Finset String
  verified : Finset String
  sourceDigest : String
  registryDigest : String
  sourceBound : sourceDigest ≠ ""
  registryBound : registryDigest ≠ ""

def unregistered (c : Census) : Finset String := c.discovered \ c.registered

def unverified (c : Census) : Finset String := c.registered \ c.verified

theorem no_unregistered_iff (c : Census) :
    (unregistered c).card = 0 ↔ c.discovered ⊆ c.registered := by
  simp [unregistered]

theorem no_unverified_iff (c : Census) :
    (unverified c).card = 0 ↔ c.registered ⊆ c.verified := by
  simp [unverified]

theorem all_discovered_verified
    (c : Census)
    (registeredComplete : (unregistered c).card = 0)
    (verifiedComplete : (unverified c).card = 0) :
    c.discovered ⊆ c.verified := by
  exact (no_unregistered_iff c).mp registeredComplete |>.trans
    ((no_unverified_iff c).mp verifiedComplete)

end DarkTower.WarMachine.HandoffCensus
