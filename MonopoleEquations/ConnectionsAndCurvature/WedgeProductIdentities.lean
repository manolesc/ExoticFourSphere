import MonopoleEquations.ConnectionsAndCurvature.ClosedFormsOfParallelComplexStructure
noncomputable section
namespace MonopoleEquations

theorem wedgeProductIdentities_holds [Fact TwoFormDecomposition] [Fact ParallelMapProperties] [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries]
    [Fact ScalarIdentities] [Fact ParallelComplexStructureIdentities] [Fact MetricConformalChange] : WedgeProductIdentities where
  wedgePairing_eq_inner_selfDualMinusAntiSelfDual := fun a b ha => WedgePairingCalculus.wedgePairing_eq_inner_comm_abs_le Fact.out a b ha
  wedgePairing_typeOneOne_identities := WedgePairingCalculus.wedgePairing_wedgeOneForm_complexStructure
  divergence_selfDualMinusAntiSelfDual_eq_zero := fun he hΓ hb => WedgePairingCalculus.divergence_selfDualMinusAntiSelfDual_eq_zero Fact.out Fact.out he hΓ hb
  extDeriv_extDeriv_eq_zero := fun he => WedgePairingCalculus.isClosedTwoFormOn_extDerivOneForm_and_exact Fact.out Fact.out Fact.out Fact.out he
  wedgePairing_extDerivOneForm_eq_divergence := fun he hΓ hα hb => WedgePairingCalculus.wedgePairing_extDerivOneForm_eq_two_mul_divergence Fact.out Fact.out Fact.out he hΓ hα hb
  extDerivOneForm_smul := fun hχ hα => WedgePairingCalculus.extDerivOneForm_smul hχ hα
  ddcForm_and_curvature_of_parallelComplexStructure := fun he hK => WedgePairingCalculus.closedForms_ddcForm_of_hasParallelComplexStructureOn Fact.out Fact.out Fact.out Fact.out Fact.out he hK
  scalarCurvature_conformalRescale_exp := fun he hf => WedgePairingCalculus.scalarCurvature_conformalRescale_exp Fact.out Fact.out he hf

instance instFactWedgeProductIdentities
    [Fact TwoFormDecomposition] [Fact ParallelMapProperties] [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries]
    [Fact ScalarIdentities] [Fact ParallelComplexStructureIdentities] [Fact MetricConformalChange] : Fact WedgeProductIdentities := ⟨wedgeProductIdentities_holds⟩

end MonopoleEquations
