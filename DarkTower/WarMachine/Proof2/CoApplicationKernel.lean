import DarkTower.AIF.Cascade.CoApplicationKernel
import DarkTower.WarMachine.CascadeTransition
import DarkTower.WarMachine.CascadeOrder

/-! Compatibility exports for the generic cascade layer. -/

namespace DarkTower.WarMachine.Proof2.CoApplicationKernel

export DarkTower.AIF.Cascade.CoApplicationKernel
  (Overlap hasRestrictedMeets MaximalCommon hasMeets_imp_hasRestrictedMeets not_reach_of_empty
   hasRestrictedMeets_of_empty enabledFrontier coApplyKernel frontierConflict chainCondition
   coApplyKernel_nonneg coApplyKernel_rowsum coApplyKernel_of_emptyFrontier
   coApplyKernel_of_singletonFrontier coApplyKernel_eq_cascadeKernel_of_chain)

namespace ConflictFixture
export DarkTower.AIF.Cascade.CoApplicationKernel.ConflictFixture
  (Tok Idx pat r not_reach frontier_eq conflict coApply_both list_pq_zero list_qp_zero
   not_overlap restricted_holds_unrestricted_fails h80_nonneg h80_le_one coApply_ne_zero)

namespace Tok
export DarkTower.AIF.Cascade.CoApplicationKernel.ConflictFixture.Tok
  (a b)
end Tok

namespace Idx
export DarkTower.AIF.Cascade.CoApplicationKernel.ConflictFixture.Idx
  (p q noConfusion)
end Idx
end ConflictFixture

namespace MissingMeetFixture
export DarkTower.AIF.Cascade.CoApplicationKernel.MissingMeetFixture
  (Idx r reach_shape acyclic overlap_AB below_p_A below_p_B below_q_A below_q_B no_meet_AB
   not_hasRestrictedMeets maximalCommon_p maximalCommon_q)

namespace Idx
export DarkTower.AIF.Cascade.CoApplicationKernel.MissingMeetFixture.Idx
  (A B p q noConfusion)
end Idx
end MissingMeetFixture

end DarkTower.WarMachine.Proof2.CoApplicationKernel
