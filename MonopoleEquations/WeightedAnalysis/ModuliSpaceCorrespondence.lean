import MonopoleEquations.WeightedAnalysis.VariationInfinitesimalAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath ScaledConfigurationCalculus

theorem realizationFieldEquationFormulas_holds [Fact WeightProperties] [Fact FieldComponentProperties] [Fact LinearizationCoordFormulas] [Fact GaugeActionCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties]
    [Fact TipParallelSectionProperties] [Fact RealizationAlgebraicIdentities] : RealizationFieldEquationFormulas := by
  have hMW : WeightProperties := Fact.out
  have hF : FieldComponentProperties := Fact.out
  have hLF : LinearizationCoordFormulas := Fact.out
  have hGF : GaugeActionCoordFormulas := Fact.out
  have hMZ : InterpolatedMetricFamilyProperties := Fact.out
  have hSd : SeedReferenceProperties := Fact.out
  have hPA : TipParallelSectionProperties := Fact.out
  have hMA : RealizationAlgebraicIdentities := Fact.out
  intro D hD 𝒮 h𝒮 s u
  have hS := sqrtTwiceCoupling_mul_invSqrtTwiceCoupling hMW hD
  have hS' : ∀ f, D.invSqrtTwiceCoupling f * D.sqrtTwiceCoupling f = 1 := fun f => by rw [mul_comm]; exact hS f
  have hm := warpedMetricAt_isSmoothPositiveOn hMW hMZ hD s
  have hcs := contDiffOn_referenceConfigurationAt hMW hSd hD s
  have invω : ∀ z ∈ originComplement, (D.fieldNormalization s z).IsInvertible := fun z hz =>
    isInvertible_fieldDiagonal_comp_fieldCouplingScale ((isWeightFamily_baseConnectionWeight hMW hD).pos s z hz).ne' ((isWeightFamily_fiberConnectionWeight hMW hD).pos s z hz).ne' ((isWeightFamily_spinorWeight hMW hD).pos s z hz).ne' hS
  refine ⟨contDiffOn_configuration hMW hSd hD s u, contDiffOn_variation hMW hD s u, fun u' h => ?_, fun z hz => ⟨invω z hz,
    isInvertible_equationDiagonal_comp_equationCouplingScale ((isWeightFamily_baseConnectionDualWeight hMW hD).pos s z hz).ne' ((isWeightFamily_fiberConnectionDualWeight hMW hD).pos s z hz).ne' ((isWeightFamily_spinorDualWeight hMW hD).pos s z hz).ne' hS',
    isInvertible_smul_couplingScale ((isWeightFamily_baseConnectionDualWeight hMW hD).pos s z hz).ne' hS,
    fun g hg => ⟨configuration_gaugeAct_eq_gaugeAction hF hMW hD h𝒮 hGF hMZ hPA hMA hSd s u hg hz, variation_configAction hF hMW hD h𝒮 s u hg hz⟩, ?_, fun v => ⟨?_, ?_⟩,
    fun ξ => variation_infinitesimalAction hF hMW hD h𝒮 hLF hMZ hPA hMA hSd s u ξ hz⟩⟩
  · apply Subtype.ext
    funext z
    by_cases hz : z ∈ originComplement
    · have h1 := add_left_cancel (h z hz)
      obtain ⟨E, hE⟩ := invω z hz
      apply E.injective
      show (E : FieldSpace →L[ℝ] FieldSpace) (u.1 z) = (E : FieldSpace →L[ℝ] FieldSpace) (u'.1 z)
      rw [hE]; exact h1
    · have : z = 0 := by simpa [originComplement] using hz
      rw [this, u.2.2.1, u'.2.2.1]
  · have hcd := differentiableAt_of_contDiffOn_puncturedPlane hcs hz
    have hvd := differentiableAt_of_contDiffOn_puncturedPlane (contDiffOn_variation hMW hD s u) hz
    have e1 := (hLF (D.warpedMetricAt s) originComplement hm D.couplings (D.referenceConfigurationAt s) (D.variation s u.1) z hz hcd hvd).1
    change (𝒮.equationConst s).1 z + (𝒮.equationLinear s u).1 z + (𝒮.equationQuadratic s u u).1 z = _
    rw [h𝒮.equation_apply s z hz, h𝒮.equationLinear_apply s u z hz, h𝒮.equationQuadratic_apply s u u z hz, show D.configuration s u.1 = D.referenceConfigurationAt s + D.variation s u.1 from rfl, e1,
      map_add, map_add]
    rfl
  · have hcd := differentiableAt_of_contDiffOn_puncturedPlane hcs hz
    have hvd := differentiableAt_of_contDiffOn_puncturedPlane (contDiffOn_variation hMW hD s u) hz
    have hwd := differentiableAt_of_contDiffOn_puncturedPlane (contDiffOn_variation hMW hD s v) hz
    change (𝒮.equationLinear s v).1 z + (𝒮.equationQuadratic s u v).1 z + (𝒮.equationQuadratic s v u).1 z = _
    rw [h𝒮.equationLinear_apply s v z hz, h𝒮.equationQuadratic_apply s u v z hz, h𝒮.equationQuadratic_apply s v u z hz, show D.configuration s u.1 = D.referenceConfigurationAt s + D.variation s u.1 from rfl,
      linearizedEquations_add_background hLF hm D.couplings _ _ _ hz hcd hvd hwd, map_add, map_add]
  · have hcd := differentiableAt_of_contDiffOn_puncturedPlane hcs hz
    have hvd := differentiableAt_of_contDiffOn_puncturedPlane (contDiffOn_variation hMW hD s u) hz
    have hwd := differentiableAt_of_contDiffOn_puncturedPlane (contDiffOn_variation hMW hD s v) hz
    change (𝒮.gaugeFixingLinear s v).1 z + (𝒮.gaugeFixingQuadratic s u v).1 z = _
    rw [h𝒮.gaugeFixingLinear_apply s v z hz, h𝒮.gaugeFixingQuadratic_apply s u v z hz, show D.configuration s u.1 = D.referenceConfigurationAt s + D.variation s u.1 from rfl,
      gaugeFixingCondition_add_background hLF hm D.couplings _ _ _ hz hcd hvd hwd, ← map_add]
    congr 1
    simp only [CouplingPath.gaugeFixingQuadratic]
    abel

instance instFactModuliSpaceCorrespondence
    [Fact WeightProperties] [Fact FieldComponentProperties] [Fact LinearizationCoordFormulas] [Fact GaugeActionCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties]
    [Fact TipParallelSectionProperties] [Fact RealizationAlgebraicIdentities] : Fact RealizationFieldEquationFormulas := ⟨realizationFieldEquationFormulas_holds⟩

end MonopoleEquations
