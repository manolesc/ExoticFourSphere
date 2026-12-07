import MonopoleEquations.RadialAndCylinderGauges.DerivativeBoundsAwayFromOrigin
open scoped Quaternion RealInnerProductSpace ContDiff Topology ENNReal
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DerivativeBoundsAwayFromOrigin

namespace DerivativeBoundsAwayFromOrigin
theorem two_le_norm_of_mem_closedBall {z₀ : ℂ} (h : 3 ≤ ‖z₀‖) {r : ℝ} (hr : r ≤ 1) {x : ℂ} (hx : x ∈ closedBall z₀ r) : 2 ≤ ‖x‖ := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have := norm_sub_norm_le z₀ x
  rw [norm_sub_rev] at hx
  linarith

theorem mem_puncturedPlane_of_two_le_norm {x : ℂ} (h : 2 ≤ ‖x‖) : x ∈ puncturedPlane := by
  intro h0; rw [Set.mem_singleton_iff] at h0; rw [h0, norm_zero] at h; linarith

theorem integrableOn_ball_iteratedFDerivNorm_sq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (j : ℕ) {z₀ : ℂ} (h : 3 ≤ ‖z₀‖) {r : ℝ} (hr : r ≤ 1) :
    IntegrableOn (fun z => iteratedFDerivNorm j f z ^ 2) (ball z₀ r) := by
  have hc : ContinuousOn (fun z => iteratedFDerivNorm j f z ^ 2) (closedBall z₀ r) :=
    ((continuousOn_iteratedFDeriv_of_contDiffOn hf j).norm.pow 2).mono fun x hx => mem_puncturedPlane_of_two_le_norm (two_le_norm_of_mem_closedBall h hr hx)
  exact (hc.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
end DerivativeBoundsAwayFromOrigin

theorem kernelAllDerivsWeightedL2 [Fact LinearizationDbarForm] [Fact LinearDbarInteriorEstimates] [Fact AwayFromOriginCalculus] [Fact WeightedVariationCharacterization] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties]
    [Fact FrameChangeActionProperties] : KernelAllDerivsWeightedL2 := by
  intro t τ hτ R₁ R₂ e hR₁ hP y c v hc hv hker hint j
  have hcc := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc
  have sc : ContDiffOn ℝ ∞ c puncturedPlane := hcc.1
  have bc : AllDerivsBoundedAwayFromOrigin c := hcc.2.2.2.1
  obtain ⟨J, hJ, Z, hZ, hdb⟩ := (Fact.out : LinearizationDbarForm) t
  have sZ := contDiffOn_dbarFormCoeff Z hZ e hP.contDiff c sc
  have bZ := allDerivsBoundedAwayFromOrigin_dbarFormCoeff Z hZ e hP.contDiff R₂ (fun z hz => hP.eq_zero_of_norm_le_or_ge z (Or.inr hz)) c sc bc
  obtain ⟨K, hK⟩ := exists_iteratedFDerivBoundedOn_of_allDerivsBoundedAwayFromOrigin (dbarFormCoeff Z e c) bZ (j + 1)
  obtain ⟨C, hC⟩ := (Fact.out : LinearDbarInteriorEstimates) j (1 / 2) 1 K (by norm_num) (by norm_num)
  have hdbar : ∀ z : ℂ, 2 ≤ ‖z‖ → dbar J v z = dbarFormCoeff Z e c z (v z) + (0 : ℂ → FieldSpace) z := by
    intro z hz
    have hzO := mem_puncturedPlane_of_two_le_norm hz
    have hl := perturbedLinearization_gaugeFixing_eq_of_one_lt_norm hτ t e c v z (by linarith)
    have h1 : perturbedLinearization t hyperbolicPlaneProductMetric e c v z = 0 := hl.1 ▸ (hker z hzO).1
    have h2 : gaugeFixingCondition t hyperbolicPlaneProductMetric c v z = 0 := hl.2 ▸ (hker z hzO).2
    rw [hdb e c v z ((sc.contDiffAt (isOpen_puncturedPlane.mem_nhds hzO)).differentiableAt (by simp))
      ((hv.contDiffAt (isOpen_puncturedPlane.mem_nhds hzO)).differentiableAt (by simp)) h1 h2]
    simp [dbarFormCoeff, seedTanhCoords_hyperbolicProductSeed, perturbationSpinorDeriv]
  have hloc : ∀ z₀ : ℂ, 3 ≤ ‖z₀‖ →
      ∫ z in ball z₀ (1 / 2), iteratedFDerivNorm j v z ^ 2 ≤ max C 0 * ∫ x in ball z₀ 1, ‖v x‖ ^ 2 := by
    intro z₀ hz₀
    set I := ∫ x in ball z₀ 1, ‖v x‖ ^ 2 with hI
    have I0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
    have hint1 : IntegrableOn (fun x => ‖v x‖ ^ 2) (ball z₀ 1) := by
      have := integrableOn_ball_iteratedFDerivNorm_sq hv 0 hz₀ (le_refl (1 : ℝ))
      simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using this
    have sub : ball z₀ 1 ⊆ puncturedPlane := fun x hx => mem_puncturedPlane_of_two_le_norm (two_le_norm_of_mem_closedBall hz₀ le_rfl (ball_subset_closedBall hx))
    have hs0 : ∀ i z, iteratedFDerivNorm i (0 : ℂ → FieldSpace) z = 0 := by
      intro i z
      show ‖iteratedFDeriv ℝ i (fun _ : ℂ => (0 : FieldSpace)) z‖ = 0
      rw [iteratedFDeriv_fun_zero]; simp
    have key := hC FieldSpace J hJ z₀ v 0 (dbarFormCoeff Z e c) (Real.sqrt I) (hv.mono sub) contDiffOn_const (sZ.mono sub)
      (hK _ fun x hx => by linarith [two_le_norm_of_mem_closedBall hz₀ le_rfl (ball_subset_closedBall hx)])
      (fun z hz => hdbar z (two_le_norm_of_mem_closedBall hz₀ le_rfl (ball_subset_closedBall hz)))
      ⟨hint1, by rw [Real.sq_sqrt I0]⟩ (Real.sqrt_nonneg _)
      (fun i _ => by
        simp only [hs0]
        exact ⟨by simpa using (integrableOn_zero : IntegrableOn (fun _ : ℂ => (0 : ℝ)) (ball z₀ 1)), by simp⟩)
    have k2 := key.2 j (by omega)
    rw [Real.sq_sqrt I0] at k2
    exact k2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) I0)
  set F : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (iteratedFDerivNorm j v z ^ 2) with hFdef
  set G : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (‖v x‖ ^ 2) with hGdef
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((measurable_iteratedFDerivNorm v hv.continuousOn j).pow_const 2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    ((measurable_of_continuousOn_compl_singleton (0 : ℂ) hv.continuousOn.norm).pow_const 2)
  have hcov : ∀ z₀ : ℂ, 3 ≤ ‖z₀‖ →
      ∫⁻ z in ball z₀ (1 / 2), F z ≤ ENNReal.ofReal (max C 0) * ∫⁻ x in ball z₀ 1, G x := by
    intro z₀ hz₀
    have hint1 : IntegrableOn (fun x => ‖v x‖ ^ 2) (ball z₀ 1) := by
      have := integrableOn_ball_iteratedFDerivNorm_sq hv 0 hz₀ (le_refl (1 : ℝ))
      simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using this
    rw [hFdef, hGdef, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_ball_iteratedFDerivNorm_sq hv j hz₀ (by norm_num))
        (ae_of_all _ fun _ => by simp only [Pi.zero_apply]; positivity),
      ← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ => by simp only [Pi.zero_apply]; positivity),
      ← ENNReal.ofReal_mul (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (hloc z₀ hz₀)
  have hSub2 : setOfLeNorm 2 ⊆ puncturedPlane := fun x hx => mem_puncturedPlane_of_two_le_norm hx
  have hfin : ∫⁻ x in setOfLeNorm 2, coshWeightENNReal x * G x < ⊤ := by
    have hi : ∫⁻ x in setOfLeNorm 2, ‖‖v x‖ ^ 2 * (warpedMetric τ).volumeDensity x‖ₑ < ⊤ := (hint.mono_set hSub2).2
    refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_setOfLeNorm 2) fun x hx => ?_) hi
    have hx2 : (2 : ℝ) ≤ ‖x‖ := hx
    rw [warpedMetric_volumeDensity_eq_coshWeight hτ x (by linarith), Real.enorm_eq_ofReal (by have := coshWeight_pos x; positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp only [coshWeightENNReal, hGdef]
    rw [mul_comm]
  have h4 := lintegral_weighted_lt_top_of_local_bound F G hF hG _ ENNReal.ofReal_ne_top hcov hfin
  have hcontD : ContinuousOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j v z ^ 2) puncturedPlane :=
    ((continuous_coshWeight.continuousOn).mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).continuousOn).mul
      ((continuousOn_iteratedFDeriv_of_contDiffOn hv j).norm.pow 2)
  have hA : IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j v z ^ 2) {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4} :=
    (hcontD.mono (closedAnnulus_subset_puncturedPlane _ _ (by norm_num))).integrableOn_compact (isCompact_closedAnnulus _ _)
  have hB : IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j v z ^ 2) (setOfLeNorm 4) := by
    refine ⟨(hcontD.mono fun x hx => mem_puncturedPlane_of_two_le_norm (by have : (4 : ℝ) ≤ ‖x‖ := hx; linarith)).aestronglyMeasurable
      (measurableSet_setOfLeNorm 4), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => by
      simp only [Pi.zero_apply]; have := coshWeight_pos z; positivity)]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h4
    simp only [zero_mul, Real.exp_zero, mul_one, coshWeightENNReal, hFdef]
    rw [ENNReal.ofReal_mul (coshWeight_pos z).le]
  have hI : IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j v z ^ 2) {z : ℂ | 1 / 2 ≤ ‖z‖} :=
    (hA.union hB).mono_set fun z hz => by
      have hz' : 1 / 2 ≤ ‖z‖ := hz
      by_cases h : ‖z‖ ≤ 4
      · exact Or.inl ⟨hz', h⟩
      · exact Or.inr (show (4 : ℝ) ≤ ‖z‖ by linarith)
  exact ⟨_, hI, le_rfl⟩

instance instFactKernelAllDerivsWeightedL2
    [Fact LinearizationDbarForm] [Fact LinearDbarInteriorEstimates] [Fact AwayFromOriginCalculus] [Fact WeightedVariationCharacterization] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] :
    Fact KernelAllDerivsWeightedL2 := ⟨kernelAllDerivsWeightedL2⟩
end MonopoleEquations
