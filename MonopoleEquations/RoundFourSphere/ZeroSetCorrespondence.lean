import MonopoleEquations.RoundFourSphere.ZeroSetConnectionOfSection
open scoped Topology ContDiff Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open AntiSelfDualZeroSet

theorem zeroSetCorrespondence_holds [Fact ClutchedBundleFlatCorrespondence] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance]
    [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact EllipticRegularityBootstrap] : ZeroSetCorrespondence := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ
  have hV : Γ.scaledSystem.IsAdmissible :=
    (Fact.out : ScaledSystemValid) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle Γ.deformationPath Γ.scaledSystem Γ.isGeodesic
  have hR := Γ.completedRealization.isLevelCompletion
  refine ⟨?_, fun u => ?_, fun x hF hδ => ?_, fun v' hv' hg => ?_, fun u u' h => connectionOfSection_injective Γ u u' h,
    toCompletedLevel_injective _ _⟩
  · rw [connectionOfSection_eq_addRoundOneForm]
    have hz : ∀ a y, ((0 : Γ.smoothConfigSections).1 a y).fst = 0 := fun a y => rfl
    show TwoChartConnection.mk v.clutchingMap (fun y => v.potential y + (roundConformalFactor y)⁻¹ • ((0 : Γ.smoothConfigSections).1 T.originChartIndex y).fst)
      (fun y => v.potentialAtInfinity y + (roundConformalFactor y)⁻¹ • ((0 : Γ.smoothConfigSections).1 T.infinityChartIndex y).fst) = v
    simp only [hz, smul_zero, add_zero]
  · exact (fieldEquation_toCompletedLevel_eq_zero_iff hV hR u).trans (isSmoothAntiSelfDual_connectionOfSection_iff hv Γ u).symm
  · exact exists_smooth_preimage_of_fieldEquation_eq_zero hV hR x hF hδ
  · have sd := ((Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 (zeroRepresentation_isQuaternionicUnitary r s) X T v hv).2.2.2 Γ.bundleData
    obtain ⟨w, hw, he⟩ := sd.2.2.2.2.2.2.2.1 v' hv' hg
    exact ⟨⟨_, mk_zero_mem_smoothSections Γ w hw⟩, he⟩

instance instFactGeometricSystemAtZero
    [Fact ClutchedBundleFlatCorrespondence] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance]
    [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact EllipticRegularityBootstrap] : Fact ZeroSetCorrespondence := ⟨zeroSetCorrespondence_holds⟩

end MonopoleEquations
