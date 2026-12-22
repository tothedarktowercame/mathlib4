import DarkTower.AIF.Cascade.FittedSquarePattern
import DarkTower.WarMachine.Proof2.ContainmentOrder

/-! Compatibility exports for the generic fitted-square cascade carrier. -/

namespace DarkTower.WarMachine.FittedSquarePattern

export DarkTower.AIF.Cascade.FittedSquarePattern
  (FittedSquare applied guard_applied_iff not_guard_of_however_missing
   step_cases not_mem_after_step feeds feeds_iff_containmentOrder
   OneMaker Joinable WantNamed exists_unmade_of_not_wantNamed)

namespace FittedSquare
export DarkTower.AIF.Cascade.FittedSquarePattern.FittedSquare
  (mk ifHolds howeverHolds yields spoiledBy inEffect inEffect_nonneg inEffect_le_one)
end FittedSquare

end DarkTower.WarMachine.FittedSquarePattern
