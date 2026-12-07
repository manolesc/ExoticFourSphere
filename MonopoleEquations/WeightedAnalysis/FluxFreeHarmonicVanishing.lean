import MonopoleEquations.WeightedAnalysis.AdjointCovDerivVanishing
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace RadialFluxEstimates

theorem eq_zero_of_adjointCovDeriv_eq_zero [Fact WeightProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaleFunctionsProperties] {D : CouplingPath} (s : ℝ) {ζ : ℂ → GaugeAlgebra}
    (hR : IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z))
    (hDz : ∀ z ∈ originComplement, adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z = 0 ∧ adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z = 0) : ∀ z ∈ originComplement, ζ z = 0 := by
  have hζ := contDiffOn_of_isRapidlyDecaying_smul hR
  set N : ℂ → ℝ := fun z => innerSL ℝ (ζ z) (ζ z) with hN
  have hNd : DifferentiableOn ℝ N originComplement := fun z hz =>
    ((innerSL ℝ).differentiableAt.comp z (differentiableAt_of_contDiffOn_of_isOpen hζ isOpen_puncturedPlane hz) |>.clm_apply
      (differentiableAt_of_contDiffOn_of_isOpen hζ isOpen_puncturedPlane hz)).differentiableWithinAt
  have hN0 : EqOn (fderiv ℝ N) 0 originComplement := by
    intro z hz
    have hd := differentiableAt_of_contDiffOn_of_isOpen hζ isOpen_puncturedPlane hz
    ext w
    rw [hN, fderiv_bilinear_apply (innerSL ℝ) hd hd w]
    have hw : fderiv ℝ ζ z w = w.re • fderiv ℝ ζ z 1 + w.im • fderiv ℝ ζ z Complex.I := by
      conv_lhs => rw [eq_re_smul_one_add_im_smul_I w]
      rw [map_add, map_smul, map_smul]
    have e1 : fderiv ℝ ζ z 1 = -InfinitesimalGaugeAlgebra.bracket (potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) (ζ z) := by
      have := (hDz z hz).1; unfold adjointCovDerivRe derivAlongReal at this; exact eq_neg_of_add_eq_zero_left this
    have e2 : fderiv ℝ ζ z Complex.I = -InfinitesimalGaugeAlgebra.bracket (potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) (ζ z) := by
      have := (hDz z hz).2; unfold adjointCovDerivIm derivAlongImag at this; exact eq_neg_of_add_eq_zero_left this
    rw [hw, e1, e2]
    have k1 : ⟪ζ z, InfinitesimalGaugeAlgebra.bracket (potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) (ζ z)⟫ = 0 := by rw [real_inner_comm]; exact inner_bracket_self _ _
    have k2 : ⟪ζ z, InfinitesimalGaugeAlgebra.bracket (potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) (ζ z)⟫ = 0 := by rw [real_inner_comm]; exact inner_bracket_self _ _
    rw [innerSL_apply_apply, innerSL_apply_apply]
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_bracket_self, k1, k2]
  have hconn : IsPreconnected originComplement :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
      (0 : ℂ)).isPreconnected
  obtain ⟨C, hC⟩ := norm_le_div_norm_of_isRapidlyDecaying_smul hR
  intro z hz
  by_contra hne
  have ha : 0 < ‖ζ z‖ := norm_pos_iff.2 hne
  set R := max 1 (2 * |C| / ‖ζ z‖) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hnR : ‖((R : ℝ) : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hRz : ((R : ℝ) : ℂ) ∈ originComplement := mem_puncturedPlane_of_norm_pos (by rw [hnR]; linarith)
  have heq : N z = N (R : ℂ) := isOpen_puncturedPlane.is_const_of_fderiv_eq_zero hconn hNd hN0 hz hRz
  simp only [hN, innerSL_apply_apply, real_inner_self_eq_norm_sq] at heq
  have hnorm : ‖ζ (R : ℂ)‖ = ‖ζ z‖ := ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 heq).symm
  have hb := hC (R : ℂ) (by rw [hnR]; exact hR1)
  rw [hnR, hnorm] at hb
  have h2 : 2 * |C| ≤ R * ‖ζ z‖ := by
    have := le_max_right 1 (2 * |C| / ‖ζ z‖)
    rw [← hRdef, div_le_iff₀ ha] at this
    exact this
  have h3 : C / R ≤ |C| / R := div_le_div_of_nonneg_right (le_abs_self C) (by linarith)
  have h4 : |C| / R ≤ ‖ζ z‖ / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

end RadialFluxEstimates

open RadialFluxEstimates in
theorem fluxFreeHarmonicVanishes [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact ExistsRadialFluxWeight]
    [Fact EvenPolarIntegral] [Fact NoFluxOfOrthogonal] [Fact CircleFluxInequality] [Fact GaugeFixingIntegrationByParts] [Fact IntegralDerivVanishes] [Fact LinearizationCoordFormulas]
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FieldComponentProperties] : FluxFreeHarmonicVanishes := by
  intro D hD s ζ h1 hR h3 h4
  obtain ⟨φ, hφ⟩ := exists_isRadialFluxCutoff
  have hNF := (Fact.out : NoFluxOfOrthogonal) D hD s ζ h1 hR h3 h4
  exact eq_zero_of_adjointCovDeriv_eq_zero s hR (adjointCovDeriv_eq_zero_of_noFluxSmallCircles hD s hφ h1 hR h3 hNF)

instance instFactFluxIdentity
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact ExistsRadialFluxWeight]
    [Fact EvenPolarIntegral] [Fact NoFluxOfOrthogonal] [Fact CircleFluxInequality] [Fact GaugeFixingIntegrationByParts] [Fact IntegralDerivVanishes] [Fact LinearizationCoordFormulas]
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FieldComponentProperties] : Fact FluxFreeHarmonicVanishes := ⟨fluxFreeHarmonicVanishes⟩

end MonopoleEquations
