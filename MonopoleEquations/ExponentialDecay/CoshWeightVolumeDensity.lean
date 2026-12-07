import MonopoleEquations.ExponentialDecay.DefectNonnegativity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDefectEstimates
open PlanarFieldEquations

theorem continuous_coshWeight : Continuous coshWeight := by
  unfold coshWeight
  exact (Real.continuous_cosh.comp Complex.continuous_re).mul (Real.continuous_cosh.comp Complex.continuous_im)

theorem one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight
  have := Real.one_le_cosh z.re
  have := Real.one_le_cosh z.im
  nlinarith

theorem warpedMetric_eventually_eq_hyperbolic (hMZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (c : ℂ → FieldSpace) {z : ℂ} (hz : 1 < ‖z‖) :
    ∀ᶠ x in 𝓝 z, (warpedMetric τ).logConformalFactor x = hyperbolicPlaneProductMetric.logConformalFactor x ∧ (warpedMetric τ).firstFiberWarp x = hyperbolicPlaneProductMetric.firstFiberWarp x ∧ (warpedMetric τ).secondFiberWarp x = hyperbolicPlaneProductMetric.secondFiberWarp x ∧ c x = c x := by
  have hf := (hMZ.2.2.2.2.2.1 τ hτ).2.2.2.2
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
  obtain ⟨h1, h2, h3⟩ := (hf x).1 (le_of_lt hx)
  exact ⟨by simp [hyperbolicPlaneProductMetric, h1], by simp [hyperbolicPlaneProductMetric, h2], by simp [hyperbolicPlaneProductMetric, h3], rfl⟩

theorem volumeDensity_eq_coshWeight_of_one_le_norm (hMZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (warpedMetric τ).volumeDensity z = coshWeight z := by
  obtain ⟨h1, h2, h3⟩ := ((hMZ.2.2.2.2.2.1 τ hτ).2.2.2.2 z).1 hz
  simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, coshWeight, h1, h2, h3, mul_zero, Real.exp_zero, one_mul]

theorem volumeDensity_nonneg (hMZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 0 ≤ (warpedMetric τ).volumeDensity z := by
  obtain ⟨-, -, -, -, hP, hQ, -⟩ := ((hMZ.2.2.2.2.2.1 τ hτ).2.2.2.2 z)
  unfold WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct
  have := Real.exp_pos (2 * (warpedMetric τ).logConformalFactor z)
  have : 0 ≤ (warpedMetric τ).firstFiberWarp z * (warpedMetric τ).secondFiberWarp z := by nlinarith
  positivity

theorem defectVolumeDensity_nonneg (hMZ : InterpolatedMetricFamilyProperties) {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (c : ℂ → FieldSpace) (z : ℂ) : 0 ≤ defectVolumeDensity t₀ t' τ c z :=
  mul_nonneg (defectDensity_nonneg t₀ t' h₀ h' _ c z) (volumeDensity_nonneg hMZ hτ z)

theorem smallDefectDiscSolution_of_weightedSolution (hMZ : InterpolatedMetricFamilyProperties) (hSeed : SeedReferenceProperties) (hWG : WeightedGaugeGroupAction) {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t')
    {τ : ℝ} {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} {e : ℂ → BoundedPolynomialMap} (good : AdmissibleExponentsAt τ y) (hW : WeightedSolution t₀ t' τ y e c)
    (hesm : ContDiff ℝ ∞ e) (heq : ∀ z, (e z).IsEquivariant) {U₀ E₀ b : ℝ} (hb : 0 < b)
    (hU : ∀ z ∈ puncturedPlane, ‖spinorField c z‖ ≤ U₀) (hint : IntegrableOn (defectVolumeDensity t₀ t' τ c) puncturedPlane)
    (hE : ∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ c z ≤ E₀) (hCk : IteratedFDerivBoundedOn 6 b e Set.univ) {z₀ : ℂ}
    (hz₀ : 7 + 4 * (|E₀| + 1) / b ≤ ‖z₀‖) : SmallDefectDiscSolution t₀ t' U₀ b z₀ c e := by
  have hτ := good.mem_unitInterval
  have hq : 0 ≤ 4 * (|E₀| + 1) / b := by positivity
  have hfar : ∀ z ∈ ball z₀ 5, ‖z₀‖ - 5 ≤ ‖z‖ := by
    intro z hz
    have := norm_sub_norm_le z₀ z
    rw [mem_ball, dist_eq_norm] at hz
    rw [norm_sub_rev] at hz
    linarith
  have hfar2 : ∀ z ∈ ball z₀ 5, 1 < ‖z‖ := fun z hz => by have := hfar z hz; linarith
  have hOm : ball z₀ 5 ⊆ puncturedPlane := fun z hz => by
    have := hfar2 z hz
    simp only [puncturedPlane, Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    simp at this; linarith
  have hS : ∀ z ∈ ball z₀ 5, _ := fun z hz => hSeed.2.2.2.2.2.2 (warpedMetric τ) hyperbolicPlaneProductMetric c c z (warpedMetric_eventually_eq_hyperbolic hMZ hτ c (hfar2 z hz))
  set K := (‖z₀‖ - 5) / 4 with hK
  have hKpos : 0 < K := by rw [hK]; linarith
  have hKW : ∀ z ∈ ball z₀ 5, K ≤ coshWeight z := fun z hz => by
    have := norm_div_four_le_coshWeight z; have := hfar z hz; rw [hK]; linarith
  have hdfc : ∀ z ∈ ball z₀ 5, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z = defectVolumeDensity t₀ t' τ c z / coshWeight z := by
    intro z hz
    have hW1 : coshWeight z ≠ 0 := (lt_of_lt_of_le one_pos (one_le_coshWeight z)).ne'
    unfold defectVolumeDensity
    rw [volumeDensity_eq_coshWeight_of_one_le_norm hMZ hτ (hfar2 z hz).le, ((hS z hz).2.1 t₀ t').symm]
    field_simp
  have hib : IntegrableOn (defectVolumeDensity t₀ t' τ c) (ball z₀ 5) := hint.mono_set hOm
  have hidfc : IntegrableOn (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c) (ball z₀ 5) := by
    have hm : IntegrableOn (fun z => defectVolumeDensity t₀ t' τ c z * (coshWeight z)⁻¹) (ball z₀ 5) := by
      refine Integrable.mul_bdd (c := 1) hib ?_ ?_
      · exact (continuous_coshWeight.inv₀ fun z => (lt_of_lt_of_le one_pos (one_le_coshWeight z)).ne').aestronglyMeasurable
      · refine ae_of_all _ fun z => ?_
        have h1 := one_le_coshWeight z
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (lt_of_lt_of_le one_pos h1))]
        exact inv_le_one_of_one_le₀ h1
    refine hm.congr_fun (fun z hz => ?_) measurableSet_ball
    simp only [hdfc z hz, div_eq_mul_inv]
  refine ⟨?_, hesm.contDiffOn, fun z _ => heq z, fun i hi x _ => hCk i hi x trivial, ?_, hidfc, ?_⟩
  · exact ((hWG τ hτ y).2.2.2.2.2.2.2.1 c hW.weightedConfiguration).1.mono hOm
  · intro z hz
    refine ⟨?_, hU z (hOm hz)⟩
    have h0 := hW.perturbedEquations_eq_zero z (hOm hz)
    simp only [perturbedEquations] at h0 ⊢
    rw [← ((hS z hz).1 _).1]
    exact h0
  · calc ∫ z in ball z₀ 5, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ≤ ∫ z in ball z₀ 5, defectVolumeDensity t₀ t' τ c z / K := by
          refine setIntegral_mono_on hidfc (hib.div_const K) measurableSet_ball fun z hz => ?_
          rw [hdfc z hz]
          exact div_le_div_of_nonneg_left (defectVolumeDensity_nonneg hMZ h₀ h' hτ c z) hKpos (hKW z hz)
      _ = (∫ z in ball z₀ 5, defectVolumeDensity t₀ t' τ c z) / K := integral_div _ _
      _ ≤ (∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ c z) / K := by
          refine div_le_div_of_nonneg_right ?_ hKpos.le
          exact setIntegral_mono_set hint (ae_of_all _ fun z => defectVolumeDensity_nonneg hMZ h₀ h' hτ c z)
            (ae_of_all _ hOm)
      _ ≤ E₀ / K := div_le_div_of_nonneg_right hE hKpos.le
      _ ≤ b := by
          rw [div_le_iff₀ hKpos]
          have h4 : 4 * (|E₀| + 1) / b * b = 4 * (|E₀| + 1) := div_mul_cancel₀ _ hb.ne'
          have : E₀ ≤ |E₀| := le_abs_self E₀
          rw [hK]
          nlinarith

end WeightedDefectEstimates
end MonopoleEquations
