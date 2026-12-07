import MonopoleEquations.WeightedAnalysis.WeightedPairingDivergence
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath WeightedPairingAdjoint

theorem codiffAdjointInfinitesimalAction_holds [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact RealizationFieldEquationFormulas] [Fact GaugeFixingIntegrationByParts]
    [Fact IntegralDerivVanishes] [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FieldComponentProperties] : CodiffAdjointInfinitesimalAction := by
  intro D hD 𝒮 hM s u γ γN γS w hN hS hw
  rw [hM.sliceScale_isStandard.inner_zero_eq_integral, hM.configScale_isStandard.inner_zero_eq_integral]
  set g1 : ℂ → ℝ := fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) (D.variation s u.1) x) (connectionWeight x • γS.1 x) with hg1
  set g2 : ℂ → ℝ := fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) (D.variation s u.1) x) (connectionWeight x • γS.1 x) with hg2
  have r1 : IsRapidlyDecaying (fun z => lengthScale z * g1 z) := isRapidlyDecaying_boundaryTerm D hD s u γ γS hS 0 (fun z => rfl)
  have r2 : IsRapidlyDecaying (fun z => lengthScale z * g2 z) := isRapidlyDecaying_boundaryTerm D hD s u γ γS hS 2 (fun z => rfl)
  obtain ⟨i1, e1⟩ := (Fact.out : IntegralDerivVanishes).1 g1 1 r1
  obtain ⟨i2, e2⟩ := (Fact.out : IntegralDerivVanishes).1 g2 Complex.I r2
  have hF1 : Integrable (fun z => ⟪(𝒮.gaugeFixing s 0 u).1 z, γN.1 z⟫ / lengthScale z ^ 2) :=
    integrable_inner_div_lengthScale_sq (𝒮.gaugeFixing s 0 u).2.1 γN.2.1
  have hG : Integrable (fun z => -(1 / 2) * (derivAlongReal g1 z + derivAlongImag g2 z)) := (i1.add i2).const_mul _
  have hG0 : ∫ z, -(1 / 2) * (derivAlongReal g1 z + derivAlongImag g2 z) = 0 := by
    rw [integral_const_mul]
    change -(1 / 2) * ∫ a, (fderiv ℝ g1 a 1 + fderiv ℝ g2 a Complex.I) = 0
    rw [integral_add i1 i2, e1, e2]; simp
  have hae : (fun z => ⟪u.1 z, w.1 z⟫ / lengthScale z ^ 2) =ᵐ[volume]
      fun z => -(1 / 2) * (derivAlongReal g1 z + derivAlongImag g2 z) - ⟪(𝒮.gaugeFixing s 0 u).1 z, γN.1 z⟫ / lengthScale z ^ 2 := by
    filter_upwards [ae_mem_puncturedPlane] with z hz
    have := inner_add_inner_div_sq_eq_divergence D hD 𝒮 hM s u γ γN γS w hN hS hw z hz
    rw [← this]; ring
  rw [integral_congr_ae hae, integral_sub hG hF1, hG0]
  ring

instance instFactSecondOrderOperatorSelfAdjoint
    [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact RealizationFieldEquationFormulas] [Fact GaugeFixingIntegrationByParts]
    [Fact IntegralDerivVanishes] [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FieldComponentProperties] : Fact CodiffAdjointInfinitesimalAction := ⟨codiffAdjointInfinitesimalAction_holds⟩
end MonopoleEquations
