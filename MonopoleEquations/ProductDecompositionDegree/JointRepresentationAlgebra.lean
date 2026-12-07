import MonopoleEquations.ProductDecompositionDegree.DoubletTrifundamentalProperness
import MonopoleEquations.ProductDecompositionDegree.ThreeSummandCentralElement
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open ThreeSummandRepresentation

theorem jointRepresentationAlgebra : JointRepresentationAlgebraTwoBlock := by
  refine ⟨firstSummandInclusion, firstSummandProjection, inclDoubletVector, projDoubletVector, inclDoublet, projDoublet, ?_, isSplitWithCircleFactor, inclDoublet_comp_projDoublet, firstSummandProjection_comp_blockOne_comp_inclusion, projInl_firstSummandProjection_and_projInr, fun v i m => momentMap_thirdSp_blockProj_one_two_eq_zero v i m,
    fun v i m => momentMap_projInl_thirdSp_eq_zero v i m, isUnitChargeBlock_zero_blockProj_one, isUnitChargeBlock_one_blockProj_two, bifundamentalTrifundamentalDoubletRep_isIneffectiveCentral_neg_one, jointTrifundamentalDoubletRep_isIneffectiveCentral_neg_one⟩
  exact
    { isQuaternionicUnitary := ⟨bifundamentalTrifundamentalDoubletRep_isQuaternionicUnitary, QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepIsQuaternionicUnitary, doubletTrifundamentalRep_isQuaternionicUnitary⟩
      irreducibleDecomposition := irreducibleDecomposition_connectionBlockProjections
      finite_kernel_groupAction := finite_unitary_groupAction_eq_one
      isSubrepresentation_first := isSubrepresentation_bifundamentalTrifundamentalRep
      isSubrepresentation_second := isSubrepresentation_doubletTrifundamental
      first_incl_comp_proj_eq_block_sum := firstSummandInclusion_comp_projection
      second_incl_comp_proj_eq_block_sum := inclDoubletVector_comp_projDoubletVector
      isProper := ⟨QuaternionicRepresentationFacts.bifundamentalTrifundamentalIsProper, doubletTrifundamentalRep_isProper⟩ }

instance instFactJointRepresentationAlgebraTwoBlock : Fact JointRepresentationAlgebraTwoBlock := ⟨jointRepresentationAlgebra⟩

end MonopoleEquations
