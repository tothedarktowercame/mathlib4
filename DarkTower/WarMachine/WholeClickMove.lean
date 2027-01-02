import DarkTower.WarMachine.LifecycleCostLearning
import DarkTower.WarMachine.SituatedReplan

/-! The saved observation of one move, below the click loop. -/
namespace DarkTower.WarMachine.WholeClick
open LifecycleClick (SavedOn Action VerdictOn)
open LifecycleCostLearning (Receipt)
/-- Every move replans at this full provisional length, even the last one. -/
def plannedLength := 4

abbrev Comparison := SituatedPlanFuel.Decision plannedLength

structure MoveOn (V : Type) [Fintype V] [DecidableEq V] where
  action : Action
  verdict : VerdictOn V
  before : SavedOn V
  after : SavedOn V
  planTies : List (Option Action) := []
  holeTies : List Action := []
  receipt : Option Receipt := none
  comparison : Option Comparison := none
  withdrawal : Option LifecycleRetype.Withdrawal := none
  convention : Option String := none

end DarkTower.WarMachine.WholeClick
