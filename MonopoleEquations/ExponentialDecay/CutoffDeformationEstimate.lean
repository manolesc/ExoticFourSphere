import MonopoleEquations.ExponentialDecay.LogCutoffIntegralDecay
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LogarithmicCutoffEstimates
open PlanarFieldEquations

theorem tendsto_logRadialCutoff_one {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => logRadialCutoff ((n : ℝ) + 1) z) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 := (tendsto_order.1 h1).2 ‖z‖ (norm_pos_iff.2 hz)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h2] with n hn
  exact (logRadialCutoff_eq_one_of_lt_norm (by positivity) hn).symm

theorem integrableOn_defectVolumeDensity_and_integral_eq [Fact PointwiseSumOfSquaresIdentity] [Fact SpinorNormSqWeightedDivGradFormula] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] [Fact ExcessDensityBounds]
    [Fact CutoffSeedEquationEstimate] {t₀ t' τ C R : ℝ} {c : ℂ → FieldSpace} (h : SeedAsymptoticSolution t₀ t' τ c R C) :
    IntegrableOn (defectVolumeDensity t₀ t' τ c) puncturedPlane ∧ ∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ c z =
      (∫ z in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z) * (warpedMetric τ).volumeDensity z) + ∫ z in puncturedPlane, excessDensity τ z := by
  have hOm : (volume : Measure ℂ).restrict puncturedPlane = volume := restrict_compl_singleton 0
  rw [IntegrableOn, hOm]
  obtain ⟨-, -, -, hdY, hdfvc, hid⟩ := contDiffOn_warpedCurrent_and_defectVolumeDensity_eq h
  obtain ⟨-, E, hE⟩ := (Fact.out : ExcessDensityBounds)
  obtain ⟨hexO, -, -, hexc, -⟩ := hE τ h.param_mem_Icc
  have hex : Integrable (excessDensity τ) := by rw [IntegrableOn, hOm] at hexO; exact hexO
  obtain ⟨-, -, -, -, hPQ⟩ := warpedMetric_isSmoothPositiveOn_and_eq_cosh h.param_mem_Icc
  obtain ⟨-, -, -, hdfc, -⟩ := (Fact.out : CutoffSeedEquationEstimate) t₀ t' h.one_le_firstCoupling h.two_lt_secondCoupling
  have hnn : ∀ z, 0 ≤ defectVolumeDensity t₀ t' τ c z := fun z => by
    simp only [defectVolumeDensity, WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct]
    exact mul_nonneg (hdfc _ _ _) (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by linarith [(hPQ z).1]) (by linarith [(hPQ z).2])))
  have hfQc : ContinuousOn (equationNormSqDensity t₀ t' τ c) puncturedPlane := by
    refine ((hdfvc.sub hexc).add hdY).congr fun z hz => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hid z hz]; ring
  have hfQ : Integrable (equationNormSqDensity t₀ t' τ c) :=
    integrable_of_continuousOn_puncturedPlane_of_vanishing (ε := 2) (R := R) hfQc (by norm_num)
      (fun z hz h2 => by simp [equationNormSqDensity, h.fieldEquations_eq_zero z hz h2, equationWeightedNormSq, couplingWeightedNormSq]) (fun z hz => (relativeCurrent_eq_zero_of_lt_norm h hz).2.2.2)
  obtain ⟨A, hA, hbd⟩ := exists_abs_integral_logRadialCutoff_mul_le_div h
  set L : ℕ → ℝ := fun n => (n : ℝ) + 1 with hLdef
  have hL1 : ∀ n, 1 ≤ L n := fun n => by simp [L]
  have hL0 : ∀ n, 0 < L n := fun n => by linarith [hL1 n]
  have hpm : ∀ n, AEStronglyMeasurable (logRadialCutoff (L n)) volume := fun n =>
    (contDiff_logRadialCutoff (hL0 n)).continuous.aestronglyMeasurable
  have hpe : ∀ n, Integrable (fun z => logRadialCutoff (L n) z * excessDensity τ z) := fun n =>
    hex.norm.mono' ((hpm n).mul hex.aestronglyMeasurable) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have := logRadialCutoff_mem_Icc (L n) z
      rw [abs_of_nonneg this.1]
      exact mul_le_of_le_one_left (abs_nonneg _) this.2)
  have hFe : ∀ n, (fun z => logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z) =ᵐ[volume]
      (fun z => equationNormSqDensity t₀ t' τ c z + logRadialCutoff (L n) z * excessDensity τ z - logRadialCutoff (L n) z * relativeCurrentDiv t₀ t' τ c z) := by
    intro n
    filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [hid z hz]
    by_cases h2 : ‖z‖ < 2
    · have : equationNormSqDensity t₀ t' τ c z = 0 := by simp [equationNormSqDensity, h.fieldEquations_eq_zero z hz h2, equationWeightedNormSq, couplingWeightedNormSq]
      rw [this]; ring
    · have he : Real.exp (-L n) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [hL0 n])
      have : logRadialCutoff (L n) z = 1 := logRadialCutoff_eq_one_of_lt_norm (hL0 n) (by linarith)
      rw [this]; ring
  have hFi : ∀ n, Integrable (fun z => logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z) := fun n =>
    ((hfQ.add (hpe n)).sub (integral_logRadialCutoff_mul_relativeCurrentDiv h (hL0 n)).1).congr (hFe n).symm
  have hFI : ∀ n, ∫ z, logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z =
      (∫ z, equationNormSqDensity t₀ t' τ c z) + (∫ z, logRadialCutoff (L n) z * excessDensity τ z) - ∫ z, logRadialCutoff (L n) z * relativeCurrentDiv t₀ t' τ c z := by
    intro n
    rw [integral_congr_ae (hFe n), integral_sub (f := fun z => equationNormSqDensity t₀ t' τ c z + logRadialCutoff (L n) z * excessDensity τ z)
      (g := fun z => logRadialCutoff (L n) z * relativeCurrentDiv t₀ t' τ c z) (hfQ.add (hpe n)) (integral_logRadialCutoff_mul_relativeCurrentDiv h (hL0 n)).1,
      integral_add hfQ (hpe n)]
  have hB : ∀ n, ∫ z, logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z ≤ (∫ z, equationNormSqDensity t₀ t' τ c z) + (∫ z, ‖excessDensity τ z‖) + A := by
    intro n
    rw [hFI n]
    have e1 : ∫ z, logRadialCutoff (L n) z * excessDensity τ z ≤ ∫ z, ‖excessDensity τ z‖ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hex.norm (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have := logRadialCutoff_mem_Icc (L n) z
      rw [abs_of_nonneg this.1]
      exact mul_le_of_le_one_left (abs_nonneg _) this.2
    have e2 : -∫ z, logRadialCutoff (L n) z * relativeCurrentDiv t₀ t' τ c z ≤ A := by
      refine (neg_le_abs _).trans ((hbd (L n) (hL1 n)).trans ?_)
      exact div_le_self hA (hL1 n)
    linarith
  have hdm : AEStronglyMeasurable (defectVolumeDensity t₀ t' τ c) volume := by
    have := hdfvc.aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
    rwa [hOm] at this
  have hdi : Integrable (defectVolumeDensity t₀ t' τ c) := by
    refine ⟨hdm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    have hlim : ∀ᵐ z : ℂ, Tendsto (fun n => ENNReal.ofReal (logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z)) atTop
        (𝓝 (ENNReal.ofReal (defectVolumeDensity t₀ t' τ c z))) := by
      filter_upwards [ae_mem_puncturedPlane] with z hz
      have := (tendsto_logRadialCutoff_one (mem_puncturedPlane.1 hz)).mul_const (defectVolumeDensity t₀ t' τ c z)
      rw [one_mul] at this
      exact (ENNReal.continuous_ofReal.tendsto _).comp this
    calc ∫⁻ z, ENNReal.ofReal (defectVolumeDensity t₀ t' τ c z)
        = ∫⁻ z, liminf (fun n => ENNReal.ofReal (logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z)) atTop :=
          lintegral_congr_ae (hlim.mono fun z hz => hz.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z)) atTop :=
          lintegral_liminf_le' (fun n => (hFi n).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal ((∫ z, equationNormSqDensity t₀ t' τ c z) + (∫ z, ‖excessDensity τ z‖) + A) := by
          refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hFi n)
            (Eventually.of_forall fun z => mul_nonneg (logRadialCutoff_mem_Icc _ z).1 (hnn z))]
          exact ENNReal.ofReal_le_ofReal (hB n)
      _ < ⊤ := ENNReal.ofReal_lt_top
  have t1 : Tendsto (fun n => ∫ z, logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z) atTop (𝓝 (∫ z, defectVolumeDensity t₀ t' τ c z)) := by
    refine tendsto_integral_of_dominated_convergence (defectVolumeDensity t₀ t' τ c) (fun n => (hFi n).aestronglyMeasurable)
      hdi (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (logRadialCutoff_mem_Icc _ z).1 (hnn z))]
      exact mul_le_of_le_one_left (hnn z) (logRadialCutoff_mem_Icc _ z).2
    · filter_upwards [ae_mem_puncturedPlane] with z hz
      simpa using (tendsto_logRadialCutoff_one (mem_puncturedPlane.1 hz)).mul_const (defectVolumeDensity t₀ t' τ c z)
  have t2 : Tendsto (fun n => ∫ z, logRadialCutoff (L n) z * excessDensity τ z) atTop (𝓝 (∫ z, excessDensity τ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖excessDensity τ z‖) (fun n => (hpe n).aestronglyMeasurable)
      hex.norm (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have := logRadialCutoff_mem_Icc (L n) z
      rw [abs_of_nonneg this.1]
      exact mul_le_of_le_one_left (abs_nonneg _) this.2
    · filter_upwards [ae_mem_puncturedPlane] with z hz
      simpa using (tendsto_logRadialCutoff_one (mem_puncturedPlane.1 hz)).mul_const (excessDensity τ z)
  have t3 : Tendsto (fun n => ∫ z, logRadialCutoff (L n) z * relativeCurrentDiv t₀ t' τ c z) atTop (𝓝 0) := by
    have hA0 : Tendsto (fun n : ℕ => A / L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm (fun n => ?_) hA0
    rw [Real.norm_eq_abs]; exact hbd _ (hL1 n)
  have hcutoffLim : Tendsto (fun n => ∫ z, logRadialCutoff (L n) z * defectVolumeDensity t₀ t' τ c z) atTop
      (𝓝 ((∫ z, equationNormSqDensity t₀ t' τ c z) + (∫ z, excessDensity τ z) - 0)) := by
    simp_rw [hFI]
    exact (tendsto_const_nhds.add t2).sub t3
  refine ⟨hdi, ?_⟩
  rw [tendsto_nhds_unique t1 hcutoffLim, sub_zero]
  rfl

end LogarithmicCutoffEstimates

theorem defectIdentityForSeedAsymptotic_holds [Fact PointwiseSumOfSquaresIdentity] [Fact SpinorNormSqWeightedDivGradFormula] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] [Fact ExcessDensityBounds]
    [Fact CutoffSeedEquationEstimate] : DefectIdentityForSeedAsymptotic := by
  intro t₀ t' h0 h1 τ hτ c R C hR hc hfar hsol htip
  exact LogarithmicCutoffEstimates.integrableOn_defectVolumeDensity_and_integral_eq ⟨h0, h1, hτ, hR, hc, hfar, hsol, htip⟩

instance instFactCutoffDeformationEstimate [Fact PointwiseSumOfSquaresIdentity] [Fact SpinorNormSqWeightedDivGradFormula]
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] [Fact ExcessDensityBounds]
    [Fact CutoffSeedEquationEstimate] : Fact DefectIdentityForSeedAsymptotic := ⟨defectIdentityForSeedAsymptotic_holds⟩

end MonopoleEquations
