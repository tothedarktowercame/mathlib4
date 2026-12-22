import DarkTower.AIF.Cascade.ContainmentOrder
import DarkTower.WarMachine.CascadeOrder
import DarkTower.WarMachine.CascadeTransition

/-! Compatibility exports for the generic cascade layer. -/

namespace DarkTower.WarMachine.Proof2.ContainmentOrder

export DarkTower.AIF.Cascade.ContainmentOrder
  (containmentOrder containmentOrder_irreflexive containmentOrder_token Stratification rank
   rank_lt_of_edge acyclicDescent_of_stratification upPattern downPattern cyclePat
   cycle_edge_up cycle_edge_down twoPatternCycleIsNotAcyclic noStratificationForTheCycle
   midPattern lowPattern chainPat chainStratification chainIsAcyclic chainHasOneDirection)

namespace Stratification
export DarkTower.AIF.Cascade.ContainmentOrder.Stratification
  (mk level pos raises)
end Stratification

end DarkTower.WarMachine.Proof2.ContainmentOrder
