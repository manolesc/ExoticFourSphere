import MonopoleEquations.SectionSpacesAndFibreAlgebras.SolutionCorrespondence
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
open ConfigurationCorrespondence

theorem geometricIdentities_of_smoothOperations [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus]
    [Fact DeformationExpansion] [Fact CodiffSelfDualIdentities] : GeometricSystemCorrespondence := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG t
  obtain ⟨hMk⟩ := ‹Fact LocalOperatorsExist›
  obtain ⟨hW⟩ := ‹Fact FibreAlgebraOperationsContinuousLinear›
  obtain ⟨hK⟩ := ‹Fact BundleCocyclesOrthogonal›
  obtain ⟨hMet⟩ := ‹Fact HasSmoothOperations›
  obtain ⟨hCoc⟩ := ‹Fact HasSmoothSectionCalculus›
  obtain ⟨hE⟩ := ‹Fact DeformationExpansion›
  obtain ⟨hDD⟩ := ‹Fact CodiffSelfDualIdentities›
  exact ⟨configuration_isSmoothConfiguration hMet hCoc hP t, exists_configuration_eqOn_of_isSmoothConfiguration hMk hK hMet hCoc hP t, exists_mem_gaugeGroup_apply_eq_of_isGauge hMk hW hK hP hG,
    fun g w hg hw u => ⟨fun a x hx => (configuration_gaugeAction_eq_gaugeTransform hW hP hG t g hg w hw u a x hx).1,
      fun a x hx => (configuration_gaugeAction_eq_gaugeTransform hW hP hG t g hg w hw u a x hx).2⟩,
    exists_mem_gaugeGroup_act_eq_iff_gaugeEq hMk hW hK hP hG t, equation_eq_zero_iff_isSolution hMet hCoc hE hP hG t,
    fun u a x hx => ⟨equation_apply_eq hE hP hG t u a x hx, fun v => deformationOperator_apply_of_isGeometric hDD hP hG t u v a x hx,
      fun ξ => infinitesimalAction_apply_of_isGeometric hW hP hG t u ξ a x hx⟩⟩

instance instFactGeometricSystemCorrespondence
    [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact DeformationExpansion]
    [Fact CodiffSelfDualIdentities] : Fact GeometricSystemCorrespondence := ⟨geometricIdentities_of_smoothOperations⟩

end MonopoleEquations
