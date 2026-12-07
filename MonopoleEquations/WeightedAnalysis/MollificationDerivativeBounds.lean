import MonopoleEquations.WeightedAnalysis.MollifierKernel
open scoped Convolution ContDiff RealInnerProductSpace Pointwise
open MeasureTheory ContinuousLinearMap Metric

noncomputable section
namespace MonopoleEquations.Mollification
open MonopoleEquations MonopoleEquations.WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {ε : ℝ}

theorem isSmoothSupportedIn_cthickening_mollify (hε : 0 < ε) {K : Set ℂ} {f : ℂ → W} (hf : IsSmoothSupportedIn K f) : IsSmoothSupportedIn (cthickening ε K) (mollify ε f) := by
  rw [mollify_eq_convolution]
  refine ⟨(hasCompactSupport_mollifierKernel hε).contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_mollifierKernel ε)
      hf.1.continuous.locallyIntegrable, (hasCompactSupport_mollifierKernel hε).convolution (lsmul ℝ ℝ) hf.2.1, ?_⟩
  refine closure_minimal (fun z hz => ?_) isClosed_cthickening
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) (μ := volume) hz
  have ha' : ‖a‖ < ε := by
    by_contra h
    exact ha (mollifierKernel_eq_zero_of_le_norm hε a (not_lt.1 h))
  have hbK : b ∈ K := hf.2.2 (subset_tsupport _ hb)
  refine mem_cthickening_of_dist_le (a + b) b ε K hbK ?_
  rw [dist_eq_norm, add_sub_cancel_right]
  exact ha'.le

theorem fderiv_mollify_apply {K : Set ℂ} {f : ℂ → W} (hf : IsSmoothSupportedIn K f) (z v : ℂ) :
    fderiv ℝ (mollify ε f) z v = mollify ε (fun w => fderiv ℝ f w v) z := by
  rw [mollify_eq_convolution, mollify_eq_convolution, ((hf.2.1).hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    (continuous_mollifierKernel ε).locallyIntegrable (hf.1.of_le natCast_one_le_top) z).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) (continuous_mollifierKernel ε).locallyIntegrable (hf.2.1.fderiv ℝ)
    (hf.1.continuous_fderiv (by simp)) z v

theorem continuous_iteratedFDeriv {f : ℂ → W} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    Continuous fun x => iteratedFDeriv ℝ j f x :=
  hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)

theorem sq_norm_iteratedFDeriv_mollify_le (hε : 0 < ε) {K : Set ℂ} {f : ℂ → W} (hf : IsSmoothSupportedIn K f) (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2 ≤ ∫ y, mollifierKernel ε y * ‖iteratedFDeriv ℝ j f (z - y)‖ ^ 2 := by
  set v : ℂ → ℝ := fun y => ‖iteratedFDeriv ℝ j f (z - y)‖ with hv
  have hvc : Continuous v := (continuous_iteratedFDeriv hf.1 j).norm.comp (continuous_const.sub continuous_id)
  have h1 : ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ≤ ∫ y, mollifierKernel ε y * v y := by
    have := norm_iteratedFDeriv_convolution_le_right (mollifierKernel ε) (continuous_mollifierKernel ε) (hasCompactSupport_mollifierKernel hε) j (lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W) f
      hf.1 hf.2.1 z
    rw [← mollify_eq_convolution, convolution_mul] at this
    simp only [Real.norm_of_nonneg (mollifierKernel_nonneg ε _)] at this
    refine this.trans ?_
    exact mul_le_of_le_one_left (integral_nonneg fun y => mul_nonneg (mollifierKernel_nonneg ε y) (norm_nonneg _))
      opNorm_lsmul_le
  have i1 : Integrable fun y => mollifierKernel ε y * v y :=
    integrable_of_continuous_of_hasCompactSupport ((continuous_mollifierKernel ε).mul hvc) (hasCompactSupport_of_eq_zero_imp (hasCompactSupport_mollifierKernel hε) fun y hy => by simp [hy])
  have i2 : Integrable fun y => mollifierKernel ε y * v y ^ 2 :=
    integrable_of_continuous_of_hasCompactSupport ((continuous_mollifierKernel ε).mul (hvc.pow 2)) (hasCompactSupport_of_eq_zero_imp (hasCompactSupport_mollifierKernel hε) fun y hy => by simp [hy])
  calc ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2 ≤ (∫ y, mollifierKernel ε y * v y) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∫ y, mollifierKernel ε y) * ∫ y, mollifierKernel ε y * v y ^ 2 :=
        sq_integral_weighted_le _ _ (mollifierKernel_nonneg ε) (integrable_mollifierKernel hε) i1 i2
    _ = _ := by rw [integral_mollifierKernel hε, one_mul]

theorem integrable_mollifierKernel_smul (hε : 0 < ε) {f : ℂ → W} (hf : Continuous f) (z : ℂ) :
    Integrable fun y => mollifierKernel ε y • f (z - y) :=
  integrable_of_continuous_of_hasCompactSupport ((continuous_mollifierKernel ε).smul (hf.comp (continuous_const.sub continuous_id)))
    (hasCompactSupport_of_eq_zero_imp (hasCompactSupport_mollifierKernel hε) fun y hy => by simp [hy])

theorem norm_mollify_sub_le (hε : 0 < ε) {K : Set ℂ} {f : ℂ → W} (hf : IsSmoothSupportedIn K f) (C : ℝ)
    (hC : ∀ w, ‖fderiv ℝ f w‖ ≤ C) (z : ℂ) : ‖mollify ε f z - f z‖ ≤ ε * C := by
  have i1 := integrable_mollifierKernel_smul hε hf.1.continuous z
  have e : mollify ε f z - f z = ∫ y, mollifierKernel ε y • (f (z - y) - f z) := by
    have e2 : f z = ∫ y, mollifierKernel ε y • f z := by rw [integral_smul_const, integral_mollifierKernel hε, one_smul]
    simp_rw [smul_sub]
    rw [integral_sub i1 ((integrable_mollifierKernel hε).smul_const (f z)), ← e2]
    rfl
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [e]
  refine (norm_integral_le_of_norm_le ((integrable_mollifierKernel hε).mul_const (ε * C))
    (Filter.Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul, Real.norm_of_nonneg (mollifierKernel_nonneg ε y)]
    by_cases hy : ε ≤ ‖y‖
    · simp [mollifierKernel_eq_zero_of_le_norm hε y hy]
    rw [not_le] at hy
    apply mul_le_mul_of_nonneg_left _ (mollifierKernel_nonneg ε y)
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hf.1.differentiable (by simp)).differentiableAt) (fun x _ => hC x)
      (Set.mem_univ z) (Set.mem_univ (z - y))
    rw [show z - y - z = -y by ring, norm_neg] at this
    nlinarith
  · rw [integral_mul_const, integral_mollifierKernel hε, one_mul]

end MonopoleEquations.Mollification
