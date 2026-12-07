import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureTransition
noncomputable section
namespace MonopoleEquations
open ParallelComplexStructureCurvature

theorem parallelComplexStructureIdentities_holds [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact CurvatureIdentities] [Fact ParallelMapProperties]
    [Fact ConnectionTransitionCovariance] : ParallelComplexStructureIdentities where
  isParallelComplexStructure_iff := hasParallelComplexStructureOn_iff_isParallel
  curvatureSelfDualBlock_eq := fun he hK _ hx => ⟨curvatureSelfDualBlock_eq_ite he hK hx, fun i j => selfDualCurvatureQuaternion_im_eq he hK hx i j, selfDualCurvatureQuaternion_add_eq he hK hx⟩
  selfDualPart_d_complexGrad_eq := fun he hK hf _ hx a => selfDualPart_antisymmetrize_covariantDeriv_complexStructure he hK hf hx a
  hasParallelComplexStructureOn_of_isTransition := fun hT hc hK' => hasParallelComplexStructureOn_of_isTransition hT hc hK'

instance instFactParallelComplexStructureIdentities
    [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact CurvatureIdentities] [Fact ParallelMapProperties] [Fact ConnectionTransitionCovariance] :
    Fact ParallelComplexStructureIdentities := ⟨parallelComplexStructureIdentities_holds⟩

end MonopoleEquations
