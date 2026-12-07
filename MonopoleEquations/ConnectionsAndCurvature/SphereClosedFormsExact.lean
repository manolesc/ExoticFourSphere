import MonopoleEquations.ConnectionsAndCurvature.SphereClosedTwoFormPrimitive
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations

theorem sphereClosedFormsExact_holds [Fact ExactnessIndependentOfMetric] [Fact ClutchedBundleHasRoundMetric] [Fact ClosedFormsExact] [Fact AtlasPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact CurvatureIdentities] : SphereClosedFormsExact := by
  have hFT : ExactnessIndependentOfMetric := @Fact.out ExactnessIndependentOfMetric _
  have hRM : ClutchedBundleHasRoundMetric := @Fact.out ClutchedBundleHasRoundMetric _
  have hP : ClosedFormsExact := @Fact.out ClosedFormsExact _
  have hA : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  have hK : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hC : NaturalUnderLocalIsometry := @Fact.out NaturalUnderLocalIsometry _
  have hIA : LocalIsometryNaturality := @Fact.out LocalIsometryNaturality _
  have hR : CurvatureIdentities := @Fact.out CurvatureIdentities _
  intro X _ _ _ _ _ 𝒜 G ⟨T⟩
  obtain ⟨hU, hov, -, B, -, -, M, -⟩ := hRM SphereFormExactness.trivialRepresentation T
    (fun _ => (1 : GaugeAmbientAlgebra 0 0)) SphereFormExactness.trivialRepresentation_isQuaternionicUnitary ⟨contDiffOn_const, fun _ _ => one_mem _⟩
  obtain ⟨H2, H1⟩ := hFT G M.frameGeometry
  refine ⟨fun f hf => ?_, fun α hα hc => ?_⟩
  · obtain ⟨f', hf', hT⟩ := H2 f hf
    obtain ⟨α', hα's, hα'⟩ := SphereFormExactness.exists_antisymmetrize_covariantDeriv_eq_of_isClosedTwoForm hA hK hP hC hIA hR T M.frameGeometry hU hov f' hf'
    exact hT α' hα's hα'
  · obtain ⟨α', hα's, hα'c, hT⟩ := H1 α hα hc
    obtain ⟨u, hu, hu'⟩ := SphereFormExactness.exists_covariantDeriv_eq_of_antisymmetrize_eq_zero hA hK hP hC T M.frameGeometry hU hov
      α' hα's hα'c
    exact ⟨u, hu, hT u hu hu'⟩

instance instFactSphereClosedFormsExact
    [Fact ExactnessIndependentOfMetric] [Fact ClutchedBundleHasRoundMetric] [Fact ClosedFormsExact] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact CurvatureIdentities] : Fact SphereClosedFormsExact := ⟨sphereClosedFormsExact_holds⟩

end MonopoleEquations
