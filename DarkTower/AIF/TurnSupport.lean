import DarkTower.AIF.Turn

/-! # Support agreement for ruled-out policies -/

namespace DarkTower.AIF

open DarkTower.WarMachine

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
variable {T : ℕ} (x : Trial S O U T) (o : ℕ → O)

/-- A policy ruled out by perception also has infinite expected free energy. -/
theorem expectedFreeEnergy_eq_top_of_freeEnergy_eq_top (π : Policy U T) (t : ℕ) :
    x.freeEnergy o π t = (⊤ : EReal) → x.expectedFreeEnergy o π t = (⊤ : EReal) := by
  intro h
  have hn := (x.freeEnergy_eq_top_iff o π t).mp h
  unfold expectedFreeEnergy
  rw [hn]

end Trial

end DarkTower.AIF
