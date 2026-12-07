import MonopoleEquations.ProductDecompositionDegree.PassivePairingCompletion
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open InfinitesimalActionAdjoint

theorem gaugeAdjoint_holds [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact DeformationOperatorSplitting] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact PassiveBlockFibreAlgebra]
    [Fact CompletedSpaceExtensionExists] [Fact BundleCocyclesOrthogonal] : ForallAdjointCondition := by
  unfold ForallAdjointCondition
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD
  have hE : ContinuousExtensionProperties := Fact.out
  have hV : LevelCompletionExtendsSmoothData := Fact.out
  have hF : DeformationOperatorSplitting := Fact.out
  have hGV : ScaledSystemValid := Fact.out
  have hGD : GeometricSystemCorrespondence := Fact.out
  have hPA : PassiveBlockFibreAlgebra := Fact.out
  have hL : CompletedSpaceExtensionExists := Fact.out
  have hK : BundleCocyclesOrthogonal := Fact.out
  exact ⟨fun y u ξ => reducedPairing_delta_eq_inner_infinitesimalAction hE hV hF hGV S hS Y D hD y u ξ,
    fun z x ξ f => pairing_add_eq_inner_passive_infinitesimalAction hE hV hGV hGD hPA hL hK hS hY hD z x ξ f,
    fun z => passive_infinitesimalAction_one_eq hE hV hGV hGD hPA hS hY hD z⟩

instance instFactForallAdjointCondition
    [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact DeformationOperatorSplitting] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact PassiveBlockFibreAlgebra]
    [Fact CompletedSpaceExtensionExists] [Fact BundleCocyclesOrthogonal] : Fact ForallAdjointCondition := ⟨gaugeAdjoint_holds⟩

end MonopoleEquations
