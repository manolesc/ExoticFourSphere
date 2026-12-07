import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConvolutionTranslationEstimate
open scoped Convolution ContDiff Pointwise RealInnerProductSpace
open MeasureTheory ContinuousLinearMap

noncomputable section
namespace MonopoleEquations.MollifierConvolution
open MonopoleEquations

variable {ρ : RealFourSpace → ℝ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem integralJetNormSq_convolve_sub_le (hρ : IsMollifierProfile ρ) (K : Set RealFourSpace) (hK : IsCompact K) :
    ∃ C, ∀ n (f : RealFourSpace → W), ContDiff ℝ ∞ f → tsupport f ⊆ K →
      integralJetNormSq Set.univ 0 (convolve (rescaledMollifier ρ n) f - f) ≤ C / ((n : ℝ) + 1) ^ 2 * integralJetNormSq K 1 f := by
  refine ⟨1, fun n f hf hs => ?_⟩
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  set r := rescaledMollifier ρ n with hr_def
  have hr : ContDiff ℝ ∞ r := contDiff_rescaledMollifier hρ n
  have hrc : HasCompactSupport r := hasCompactSupport_rescaledMollifier hρ n
  have hri : Integrable r := integrable_of_continuous_of_hasCompactSupport hr.continuous hrc
  have hF : ContDiff ℝ ∞ (convolve r f - f) := (contDiff_convolve_and_tsupport_subset_cthickening hρ K n f hf hs).1.sub hf
  have hFc : HasCompactSupport (convolve r f - f) := by
    rw [convolve_eq_convolution]; exact (hrc.convolution _ hfc).sub hfc
  rw [integralJetNormSq_univ_zero _ hF hFc]
  have hv : ∀ x, Continuous fun t => ‖f (x - t) - f x‖ := fun x =>
    ((hf.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
  have pw : ∀ x, ‖(convolve r f - f) x‖ ^ 2 ≤ ∫ t, r t * ‖f (x - t) - f x‖ ^ 2 := by
    intro x
    have e : (convolve r f - f) x = ∫ t, r t • (f (x - t) - f x) := by
      have e1 : convolve r f x = ∫ t, r t • f (x - t) := by rw [convolve_eq_convolution, convolution_lsmul]
      have e2 : f x = ∫ t, r t • f x := by rw [integral_smul_const, integral_rescaledMollifier hρ n, one_smul]
      have i1 : Integrable fun t => r t • f (x - t) :=
        integrable_of_continuous_of_hasCompactSupport (hr.continuous.smul (hf.continuous.comp (continuous_const.sub continuous_id)))
          (hasCompactSupport_of_eq_zero_imp hrc fun t ht => by simp [ht])
      have i2 : Integrable fun t => r t • f x := hri.smul_const (f x)
      simp_rw [smul_sub]
      rw [integral_sub i1 i2, Pi.sub_apply, e1, ← e2]
    rw [e]
    have hb : ‖∫ t, r t • (f (x - t) - f x)‖ ≤ ∫ t, r t * ‖f (x - t) - f x‖ :=
      norm_integral_le_of_norm_le
        (integrable_of_continuous_of_hasCompactSupport (hr.continuous.mul (hv x)) (hasCompactSupport_of_eq_zero_imp hrc fun t ht => by simp [ht]))
        (Filter.Eventually.of_forall fun t => by
          rw [norm_smul, Real.norm_of_nonneg (rescaledMollifier_nonneg hρ n t)])
    calc ‖∫ t, r t • (f (x - t) - f x)‖ ^ 2 ≤ (∫ t, r t * ‖f (x - t) - f x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ ≤ (∫ t, r t) * ∫ t, r t * ‖f (x - t) - f x‖ ^ 2 :=
          sq_integral_mul_le_weighted r _ (rescaledMollifier_nonneg hρ n) hri
            (integrable_of_continuous_of_hasCompactSupport (hr.continuous.mul (hv x)) (hasCompactSupport_of_eq_zero_imp hrc fun t ht => by simp [ht]))
            (integrable_of_continuous_of_hasCompactSupport (hr.continuous.mul ((hv x).pow 2)) (hasCompactSupport_of_eq_zero_imp hrc fun t ht => by simp [ht]))
      _ = _ := by rw [integral_rescaledMollifier hρ n, one_mul]
  have hGi : Integrable (Function.uncurry fun x t => r t * ‖f (x - t) - f x‖ ^ 2)
      (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun (x t : RealFourSpace) => r t * ‖f (x - t) - f x‖ ^ 2) :=
      (hr.continuous.comp continuous_snd).mul
        (((hf.continuous.comp (continuous_fst.sub continuous_snd)).sub
          (hf.continuous.comp continuous_fst)).norm.pow 2)
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro
      ((IsCompact.add hfc (isCompact_closedBall (0:RealFourSpace) 1)).prod (isCompact_closedBall (0:RealFourSpace) 1)) ?_
    rintro ⟨x, t⟩ hp
    simp only [Function.uncurry_apply_pair]
    by_cases ht : r t = 0
    · simp [ht]
    have htb : t ∈ Metric.closedBall (0:RealFourSpace) 1 := by
      rw [mem_closedBall_zero_iff]
      have h1 := norm_lt_of_rescaledMollifier_ne_zero hρ n t ht
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith
    have hx1 : f (x - t) = 0 := by
      by_contra h
      exact hp ⟨⟨x - t, subset_tsupport _ h, t, htb, sub_add_cancel x t⟩, htb⟩
    have hx2 : f x = 0 := by
      by_contra h
      exact hp ⟨⟨x, subset_tsupport _ h, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩, htb⟩
    simp [hx1, hx2]
  set D := ∫ x, ‖fderiv ℝ f x‖ ^ 2 with hD_def
  have hinner : ∀ t, ∫ x, r t * ‖f (x - t) - f x‖ ^ 2 ≤ r t * ((1 / ((n:ℝ) + 1)) ^ 2 * D) := by
    intro t
    rw [integral_const_mul]
    by_cases ht : r t = 0
    · simp [ht]
    refine mul_le_mul_of_nonneg_left ((integral_norm_translate_sub_sq_le f hf hfc t).trans ?_) (rescaledMollifier_nonneg hρ n t)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_lt_of_rescaledMollifier_ne_zero hρ n t ht).le 2)
      (integral_nonneg fun _ => sq_nonneg _)
  have hD : D ≤ integralJetNormSq K 1 f := by
    rw [integralJetNormSq_eq_univ_of_tsupport_subset K f hs, integralJetNormSq_univ f hf hfc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, norm_iteratedFDeriv_one]
    have h0 : 0 ≤ ∫ x, ‖iteratedFDeriv ℝ 0 f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    linarith
  calc ∫ x, ‖(convolve r f - f) x‖ ^ 2 ≤ ∫ x, ∫ t, r t * ‖f (x - t) - f x‖ ^ 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
          hGi.integral_prod_left (Filter.Eventually.of_forall pw)
    _ = ∫ t, ∫ x, r t * ‖f (x - t) - f x‖ ^ 2 := integral_integral_swap hGi
    _ ≤ ∫ t, r t * ((1 / ((n:ℝ) + 1)) ^ 2 * D) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t =>
            integral_nonneg fun x => mul_nonneg (rescaledMollifier_nonneg hρ n t) (sq_nonneg _))
          (hri.mul_const _) (Filter.Eventually.of_forall hinner)
    _ = (1 / ((n:ℝ) + 1)) ^ 2 * D := by rw [integral_mul_const, integral_rescaledMollifier hρ n, one_mul]
    _ ≤ 1 / ((n:ℝ) + 1) ^ 2 * integralJetNormSq K 1 f := by
        rw [div_pow, one_pow]; exact mul_le_mul_of_nonneg_left hD (by positivity)

end MonopoleEquations.MollifierConvolution

namespace MonopoleEquations
open MollifierConvolution

theorem mollifierConvolutionEstimates : MollifierConvolutionEstimates := by
  intro W _ _ _ ρ K hρ hK
  exact ⟨fun n f hf hs => contDiff_convolve_and_tsupport_subset_cthickening hρ K n f hf hs, fun k => exists_uniform_integralJetNormSq_convolve_le hρ K hK k,
    fun n m => exists_integralJetNormSq_convolve_le_zero hρ K hK n m, integralJetNormSq_convolve_sub_le hρ K hK,
    fun n f g hf hs hg hsg => integral_inner_convolve_symm hρ K hK n f g hf hs hg hsg⟩

instance instFactMollifierConvolutionEstimates : Fact MollifierConvolutionEstimates := ⟨mollifierConvolutionEstimates⟩

end MonopoleEquations
