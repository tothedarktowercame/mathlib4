import DarkTower.AIF.Cascade.ThreeHalvesBlend
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic
import DarkTower.WarMachine.FiniteListGraphClosure

/-! Compatibility exports and the recorded click-policy witness. -/

namespace DarkTower.WarMachine.ThreeHalvesBlend

export DarkTower.AIF.Cascade.ThreeHalvesBlend
  (Theory PMap Span Cone both_auxiliary_vacuous inconsistencyWitness_none_iff Mediator
   IsThreeHalvesPushout pushout_iff_coverage ConeQuality Role Square pastedDiamond prop8
   Gluing Policy GluingTriangleCertificate OrientedGluing GluingPathInfo
   typedEdge_proof_irrel orientedTypedEndpoints orientedTypedEndpoints_forward
   orientedTypedEndpoints_reverse OrientedForestAdjacencyWitness OrientedForestStepWitness
   OrientedStepsWalkResult OrientedStepsPathResult GluingCycleObligation
   RequiredCycleEdgeWitness GluingCoherenceCertificate components_cover Verdict
   verdict_cascade_iff applicationOrder_independent ApplicationOrderLaw
   ApplicationOrderCertificate genericTheory houseTheory boatTheory houseboatTheory
   boathouseTheory genericToHouse genericToBoat houseBoatSpan houseToHouseboat
   boatToHouseboat houseboatCone houseToBoathouse boatToBoathouse boathouseCone
   boathouseConeOtherSideAuxiliary boathouseConeNoAuxiliary splitHouseboatTheory
   houseToSplitHouseboat boatToSplitHouseboat splitHouseboatCone amphibiousRVTheory houseToRV
   boatToRV rvCone rvConeOtherSideAuxiliary rvConeNoAuxiliary onePointTheory houseToOnePoint
   boatToOnePoint onePointCone waterDroppingTheory waterDroppingCone landHouseboatTheory
   houseToLandHouseboat boatToLandHouseboat landHouseboatCone renamedHouseboatTheory
   houseToRenamedHouseboat boatToRenamedHouseboat renamedHouseboatCone
   witnessTheories_wellFormed witnessMaps_wellFormed genericToHouse_carries
   genericToBoat_carries houseToHouseboat_carries boatToHouseboat_carries
   houseToBoathouse_carries boatToBoathouse_carries houseboatCone_consistent
   boathouseCone_consistent boathouse_other_side_auxiliary_consistent
   boathouse_no_auxiliary_inconsistent split_houseboat_inconsistent addedWitnesses_wellFormed
   landHouseboat_consistent rv_no_auxiliary_inconsistent k1PushoutWitnesses
   rv_strictly_better_than_houseboat houseboat_strictly_better_than_waterDropping
   onePoint_below_named_witnesses houseboat_landHouseboat_incomparable
   houseboat_rv_not_isomorphic houseboat_self_isomorphic renamed_houseboat_isomorphic
   land_houseboat_not_isomorphic tokenTheory diamondPolicy
   diamondPolicyDisconnectedMinimise diamondPolicy_is_cascade diamondPolicy_constructionOrder
   disconnectedMinimise_is_bag diamond_application_order_witness
   ordered_diamond_certificate_valid reordered_same_population_but_invalid
   duplicate_square_invalid omitted_square_invalid unknown_square_invalid
   substituted_application_law_invalid self_authorized_application_order_invalid
   substituted_law_implementation_boundary pasteDiamondOne pasteDiamondTwo pasteComposite
   pastedDiamond_witness diamondOne_consistent diamondTwo_consistent composite_inconsistent
   composite_witness totalB₁DiamondTwo totalB₁_diamondTwo_inconsistent
   witness_none_without_wellFormed prop8DiamondOne prop8DiamondTwo prop8Composite
   prop8_fails_without_commutation)

namespace Theory
export DarkTower.AIF.Cascade.ThreeHalvesBlend.Theory
  (wellFormed mk elems axioms)
end Theory

namespace PMap
export DarkTower.AIF.Cascade.ThreeHalvesBlend.PMap
  (ext wellFormed carries identifications le comp id join empty wellFormed_parts le_refl
   le_trans comp_monotone wellFormed_of_parts comp_wellFormed wellFormed_of_le comp_assoc
   comp_right_id comp_left_id id_maximal id_not_greatest carries_monotone allGraphs mk rel)
end PMap

namespace Cone
export DarkTower.AIF.Cascade.ThreeHalvesBlend.Cone
  (route₁ route₂ consistent inconsistencyWitness isPushout quality qualityLE qualityLE_refl
   qualityLE_trans isoCones mk B b₁ b₂ aux₁ aux₂)
end Cone

namespace Square
export DarkTower.AIF.Cascade.ThreeHalvesBlend.Square
  (span cone commutes object mk G I₁ I₂ B a₁ a₂ b₁ b₂ aux₁ aux₂)
end Square

namespace Policy
export DarkTower.AIF.Cascade.ThreeHalvesBlend.Policy
  (wellFormed components typedComponentFin typedComponent mem_typedComponentFin_iff_reachable
   mem_typedComponent_iff_reachable indexedGluingForest_indices_nodup
   indexedGluingForest_index_unique typedEdges_indexedGluingForest
   indexedGluingForest_typedEndpointKeys_nodup typedGluingForestGraph
   admittedTypedGluingGraph typedGluingForestGraph_isAcyclic
   typedGluingForestGraph_reachable_iff admittedTyped_reachable_iff_nonempty_forestPath
   exists_typedGluingForest_path typedGluingForest_path_unique canonicalTypedGluingForestPath
   canonicalTypedGluingForestPath_unique canonicalTypedGluingForestPath_self gluingForest
   indexedGluingForest_member_wellFormed indexedGluingForest_member_original
   indexedGluingForest_member_lookup indexedGluingForest_member_emits_typedEdge
   mem_typedEdges_indexedGluingForest_iff indexedGluingForest_typedEndpointKey_unique
   exists_orientedForestAdjacencyWitness orientedForestAdjacencyWitness_unique
   orientedForestAdjacencyWitness orientedForestAdjacencyWitness_spec_unique
   gluingForest_edge_admitted requiredCycleEdges orientedGluing
   orientedGluing_of_forestAdjacencyWitness gluingForest_member_has_unique_entry
   orientedForestStepWitness orientedStepsOfWalk orientedStepsOfPath
   orientedStepsOfWalk_length orientedStepsOfPath_length gluingPathInfo gluingPathInfo_nil
   walkOfComposableOrientedSteps orientedForestAdjacencyWitness_endpointKey
   mem_orientedStepsOfWalk_indices_has_edge mem_walk_edges_has_orientedStepIndex
   walk_edges_nodup_of_orientedStep_indices_nodup pathOfComposableOrientedSteps
   orientedStepsOfWalk_indices_nodup_of_isTrail orientedStepsOfPath_indices_nodup
   orientedStepsOfPath_nil canonical_orientedSteps_unique
   gluingPathInfo_orientedStepsOfPath_nil orientedTransportFold
   gluingPathInfo_orientedStepsOfWalk gluingPathInfo_orientedStepsOfPath
   requiredCycleEdge_has_witness verdict constructionOrder mk squares gluings
   applicationOrder)
end Policy

namespace GluingTriangleCertificate
export DarkTower.AIF.Cascade.ThreeHalvesBlend.GluingTriangleCertificate
  (valid mk first second direct)
end GluingTriangleCertificate

namespace OrientedForestStepWitness
export DarkTower.AIF.Cascade.ThreeHalvesBlend.OrientedForestStepWitness
  (source target adj orientedGluing_info unique_of_endpoints mk ig member index_eq bounds
   endpoints_ne)
end OrientedForestStepWitness

namespace OrientedStepsWalkResult
export DarkTower.AIF.Cascade.ThreeHalvesBlend.OrientedStepsWalkResult
  (isTrail isPath mk source target walk source_eq target_eq steps_eq length_eq)
end OrientedStepsWalkResult

namespace OrientedStepsPathResult
export DarkTower.AIF.Cascade.ThreeHalvesBlend.OrientedStepsPathResult
  (path_unique eq_canonicalForestPath mk source target path source_eq target_eq steps_eq
   length_eq)
end OrientedStepsPathResult

namespace RequiredCycleEdgeWitness
export DarkTower.AIF.Cascade.ThreeHalvesBlend.RequiredCycleEdgeWitness
  (source target lookup directInfo admittedAdj forestReachable canonicalPath canonicalSteps
   canonicalSteps_indices_nodup canonicalPath_nonempty canonicalPathInfo mk ig admitted
   index_eq notRetained bounds)
end RequiredCycleEdgeWitness

namespace GluingCycleObligation
export DarkTower.AIF.Cascade.ThreeHalvesBlend.GluingCycleObligation
  (Valid Valid_forestPath_eq_canonical Valid_not_typed_selfLoop
   Valid_direct_eq_canonicalForestTransport Valid_directTransport_eq_canonicalForestTransport
   valid_sound mk edge forestPath)
end GluingCycleObligation

namespace GluingCoherenceCertificate
export DarkTower.AIF.Cascade.ThreeHalvesBlend.GluingCoherenceCertificate
  (valid Valid valid_sound valid_iff_Valid Valid_covers_required_canonicalPaths
   valid_covers_required_edges mk obligations)
end GluingCoherenceCertificate

namespace ApplicationOrderCertificate
export DarkTower.AIF.Cascade.ThreeHalvesBlend.ApplicationOrderCertificate
  (valid mk constructionOrder applicationOrder applicationSequence lawIdentity lawVersion
   lawAuthority lawReceipt selectorAuthority)
end ApplicationOrderCertificate

namespace Span
export DarkTower.AIF.Cascade.ThreeHalvesBlend.Span
  (mk G I₁ I₂ a₁ a₂)
end Span

namespace ConeQuality
export DarkTower.AIF.Cascade.ThreeHalvesBlend.ConeQuality
  (mk carries₁ carries₂ dom₁ dom₂ ident₁ ident₂)
end ConeQuality

namespace Gluing
export DarkTower.AIF.Cascade.ThreeHalvesBlend.Gluing
  (mk i rᵢ j rⱼ iso)
end Gluing

namespace GluingPathInfo
export DarkTower.AIF.Cascade.ThreeHalvesBlend.GluingPathInfo
  (mk source target transport)
end GluingPathInfo

namespace OrientedForestAdjacencyWitness
export DarkTower.AIF.Cascade.ThreeHalvesBlend.OrientedForestAdjacencyWitness
  (mk ig member bounds reversed endpoints)
end OrientedForestAdjacencyWitness

namespace ApplicationOrderLaw
export DarkTower.AIF.Cascade.ThreeHalvesBlend.ApplicationOrderLaw
  (mk identity version authority receipt decode accepts)
end ApplicationOrderLaw

namespace Role
export DarkTower.AIF.Cascade.ThreeHalvesBlend.Role
  (G I₁ I₂ B)
end Role

namespace Verdict
export DarkTower.AIF.Cascade.ThreeHalvesBlend.Verdict
  (bag cascade)
end Verdict

private def placeholderSquare (code : Nat) : Square :=
  let T := tokenTheory {code}
  ⟨T, T, T, T, PMap.empty, PMap.empty, PMap.empty, PMap.empty, false, false⟩

def clickPolicy : Policy :=
  ⟨[placeholderSquare 1000, placeholderSquare 1001,
    placeholderSquare 1002, placeholderSquare 1003], [], []⟩

theorem clickPolicy_is_bag : clickPolicy.verdict = .bag [[0], [1], [2], [3]] := by
  native_decide

end DarkTower.WarMachine.ThreeHalvesBlend
