import MonopoleEquations.ExponentialDecay.ReferenceConfigurationBounds
open scoped Quaternion ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderExpBoundedPotentials
open PlanarFieldEquations

theorem smoothAndExpBounded_potentialIm_reference_add_torus [Fact CylinderChartProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [hf : Fact CylinderFrameFormulas] {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) {U : Set ℂ} (hA : IsOpenSupersetOfLeftHalfPlane U 0) :
    SmoothAndExpBounded U (1 / 10) 0 (fun w => potentialIm (cylinderMetric τ) (toCylinderFrame (referenceConfiguration τ y)) w + torusVector y) := by
  let F : ℂ → GaugeAlgebra := fun z => z.re • potentialIm (warpedMetric τ) (referenceConfiguration τ y) z - z.im • potentialRe (warpedMetric τ) (referenceConfiguration τ y) z + torusVector y
  have hσ : ContDiffOn ℝ ∞ (warpedMetric τ).logConformalFactor puncturedPlane := (warpedMetric_isSmoothPositiveOn hτ).contDiffOn_logConformalFactor
  have hAh : ContDiffOn ℝ ∞ (potentialIm (warpedMetric τ) (referenceConfiguration τ y)) puncturedPlane :=
    (Real.contDiff_exp.comp_contDiffOn hσ).smul ((potentialCoord 2).contDiff.comp_contDiffOn (contDiffOn_referenceConfiguration hτ y))
  have hAt : ContDiffOn ℝ ∞ (potentialRe (warpedMetric τ) (referenceConfiguration τ y)) puncturedPlane :=
    (Real.contDiff_exp.comp_contDiffOn hσ).smul ((potentialCoord 0).contDiff.comp_contDiffOn (contDiffOn_referenceConfiguration hτ y))
  have hF : ContDiffOn ℝ ∞ F puncturedPlane :=
    (((Complex.reCLM.contDiff (n := ∞)).contDiffOn.smul hAh).sub
      ((Complex.imCLM.contDiff (n := ∞)).contDiffOn.smul hAt)).add contDiffOn_const
  have hT := fun j => PuncturedDiscDerivBound.exists_of_eq_zero_near_origin hF (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (fun z hz hz2 => by
      have hcz := referenceConfiguration_symmetry_and_components hτ y (show z ∈ puncturedPlane from hz)
      show z.re • potentialIm (warpedMetric τ) (referenceConfiguration τ y) z - z.im • potentialRe (warpedMetric τ) (referenceConfiguration τ y) z + torusVector y = 0
      rw [hcz.2.2.2.1, hcz.2.2.1, radialCutoff_eq_one_of_norm_le (le_of_lt hz2)]
      have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hp : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
      have key : z.re * (-(1 * z.re / ‖z‖ ^ 2)) - z.im * (1 * z.im / ‖z‖ ^ 2) + 1 = 0 := by
        have e : z.re * (-(1 * z.re / ‖z‖ ^ 2)) - z.im * (1 * z.im / ‖z‖ ^ 2) + 1 =
            1 - (z.re ^ 2 + z.im ^ 2) / ‖z‖ ^ 2 := by ring
        rw [e, ← hn, div_self hp, sub_self]
      calc _ = (z.re * (-(1 * z.re / ‖z‖ ^ 2)) - z.im * (1 * z.im / ‖z‖ ^ 2) + 1) • torusVector y := by
            module
        _ = 0 := by rw [key, zero_smul])
    (1 / 10) j
  refine (smoothAndExpBounded_comp_exp_of_scaledDerivBound (U := U) hF hT).congr_of_eqOn hA fun w _ => ?_
  rw [(hf.out τ hτ (referenceConfiguration τ y) w).2.1]

theorem smoothAndExpBounded_weightedVariation_components [Fact CylinderChartProperties] {τ : ℝ} {v : ℂ → FieldSpace} (hv : WeightedVariation τ v) {U : Set ℂ} :
    SmoothAndExpBounded U (1 / 10 - coneExponent τ) 0 (fun w => ((v (Complex.exp w)).fst 0, (v (Complex.exp w)).fst 2)) := by
  have hP : ContDiffOn ℝ ∞ (fun z => ((v z).fst 0, (v z).fst 2)) puncturedPlane :=
    ((potentialCoord 0).prod (potentialCoord 2)).contDiff.comp_contDiffOn hv.contDiffOn
  exact smoothAndExpBounded_comp_exp_of_scaledDerivBound hP fun j => by
    obtain ⟨C, hC⟩ := hv.exists_weightedBounds j
    have := hC.base_bound_near_origin
    rw [add_zero] at this
    exact ⟨C, this⟩

theorem potentialIm_toCylinderFrame [h : Fact CylinderFrameFormulas] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (v : ℂ → FieldSpace) (w : ℂ) :
    potentialIm (cylinderMetric τ) (toCylinderFrame v) w = (Real.exp ((cylinderMetric τ).logConformalFactor w) * Real.cos w.im) • (v (Complex.exp w)).fst 2 -
      (Real.exp ((cylinderMetric τ).logConformalFactor w) * Real.sin w.im) • (v (Complex.exp w)).fst 0 := by
  rw [(h.out τ hτ v w).2.1]
  simp only [potentialIm, potentialRe, cylinderMetric, Complex.exp_re, Complex.exp_im, Real.exp_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem potentialRe_toCylinderFrame [h : Fact CylinderFrameFormulas] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (v : ℂ → FieldSpace) (w : ℂ) :
    potentialRe (cylinderMetric τ) (toCylinderFrame v) w = (Real.exp ((cylinderMetric τ).logConformalFactor w) * Real.cos w.im) • (v (Complex.exp w)).fst 0 +
      (Real.exp ((cylinderMetric τ).logConformalFactor w) * Real.sin w.im) • (v (Complex.exp w)).fst 2 := by
  rw [(h.out τ hτ v w).1]
  simp only [potentialIm, potentialRe, cylinderMetric, Complex.exp_re, Complex.exp_im, Real.exp_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem smoothAndExpBounded_potentials_of_weightedVariation [Fact CylinderChartProperties] [Fact CylinderFrameFormulas] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {v : ℂ → FieldSpace}
    (hv : WeightedVariation τ v) {U : Set ℂ} (hA : IsOpenSupersetOfLeftHalfPlane U 0) :
    SmoothAndExpBounded U (1 / 10) 0 (fun w => potentialIm (cylinderMetric τ) (toCylinderFrame v) w) ∧ SmoothAndExpBounded U (1 / 10) 0 (fun w => potentialRe (cylinderMetric τ) (toCylinderFrame v) w) := by
  have hE := smoothAndExpBounded_exp_logConformalFactor hτ hA
  have hEc : SmoothAndExpBounded U (coneExponent τ) 0 (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) * Real.cos w.im) := by
    simpa using SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.mul ℝ ℝ) hE smoothAndExpBounded_cos_im (add_zero _)
  have hEs : SmoothAndExpBounded U (coneExponent τ) 0 (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) * Real.sin w.im) := by
    simpa using SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.mul ℝ ℝ) hE smoothAndExpBounded_sin_im (add_zero _)
  have hV := smoothAndExpBounded_weightedVariation_components hv (U := U)
  have hvFst : SmoothAndExpBounded U (1 / 10 - coneExponent τ) 0 (fun w => (v (Complex.exp w)).fst 0) := by
    simpa using hV.clm_apply hA (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra)
  have hfst₂ : SmoothAndExpBounded U (1 / 10 - coneExponent τ) 0 (fun w => (v (Complex.exp w)).fst 2) := by
    simpa using hV.clm_apply hA (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra)
  have e : coneExponent τ + (1 / 10 - coneExponent τ) = 1 / 10 := by ring
  have t1 := SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.lsmul ℝ ℝ) hEc hfst₂ e
  have t2 := SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.lsmul ℝ ℝ) hEs hvFst e
  have t3 := SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.lsmul ℝ ℝ) hEc hvFst e
  have hbil := SmoothAndExpBounded.bilinear_apply hA (ContinuousLinearMap.lsmul ℝ ℝ) hEs hfst₂ e
  refine ⟨(SmoothAndExpBounded.sub hA t1 t2).congr_of_eqOn hA fun w _ => ?_, (SmoothAndExpBounded.add hA t3 hbil).congr_of_eqOn hA fun w _ => ?_⟩
  · rw [potentialIm_toCylinderFrame hτ v w]; simp
  · rw [potentialRe_toCylinderFrame hτ v w]; simp
end CylinderExpBoundedPotentials
end MonopoleEquations
