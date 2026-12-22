import DarkTower.AIF.Cascade.FiniteListGraphClosure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Compatibility exports for finite edge-list graph closure. -/

namespace DarkTower.WarMachine.FiniteListGraphClosure

export DarkTower.AIF.Cascade.FiniteListGraphClosure
  (graph step close subset_step subset_close mem_close_card_iff_reachable
   empty_graph_closure reverse_order_chain_reaches_last
   edge_order_does_not_change_final_reachability graph_append graph_singleton
   reachable_sup_edge_eq_of_reachable reachable_sup_edge_congr forestStep greedyForest
   ForestInvariant empty_forest_invariant forestInvariant_step greedyForest_invariant
   greedyForest_isAcyclic greedyForest_reachable_iff greedyForest_edge_mem
   greedyForest_edge_ne edgeKeys edgeKeys_forestStep_nodup greedyForest_edgeKeys_nodup)

namespace ForestInvariant
export DarkTower.AIF.Cascade.FiniteListGraphClosure.ForestInvariant
  (mk acyclic reachability selected)
end ForestInvariant

end DarkTower.WarMachine.FiniteListGraphClosure
