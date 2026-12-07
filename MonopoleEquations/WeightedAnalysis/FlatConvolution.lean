import MonopoleEquations.WeightedAnalysis.MollificationAlgebraicProperties
open scoped Convolution ContDiff RealInnerProductSpace
open MeasureTheory ContinuousLinearMap Metric

noncomputable section
namespace MonopoleEquations.Mollification
open MonopoleEquations MonopoleEquations.WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {ε : ℝ}

theorem sq_norm_iteratedFDeriv_mollify_le_integral (hε : 0 < ε) (K : Set ℂ) (j : ℕ) : ∃ C, ∀ f : ℂ → W, IsSmoothSupportedIn K f → ∀ z,
    ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2 ≤ C * ∫ w, ‖f w‖ ^ 2 := by
  set a : ℂ → ℝ := fun t => ‖iteratedFDeriv ℝ j (mollifierKernel ε) t‖ with ha
  have hac : Continuous a :=
    ((contDiff_mollifierKernel ε).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hacs : HasCompactSupport a := ((hasCompactSupport_mollifierKernel hε).iteratedFDeriv j).norm
  obtain ⟨M, hM⟩ := hac.bounded_above_of_compact_support hacs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hai : Integrable a := integrable_of_continuous_of_hasCompactSupport hac hacs
  refine ⟨(∫ t, a t) * M, fun f hf z => ?_⟩
  set b : ℂ → ℝ := fun t => ‖f (z - t)‖ with hb
  have hbc : Continuous b := hf.1.continuous.norm.comp (continuous_const.sub continuous_id)
  have h1 : ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ≤ ∫ t, a t * b t := by
    have := norm_iteratedFDeriv_convolution_le_left f hf.1.continuous j (lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W) (mollifierKernel ε) (contDiff_mollifierKernel ε)
      (hasCompactSupport_mollifierKernel hε) z
    rw [← mollify_eq_convolution, convolution_mul] at this
    refine this.trans ?_
    exact mul_le_of_le_one_left
      (integral_nonneg fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _)) opNorm_lsmul_le
  have hf2 : Integrable fun w => ‖f w‖ ^ 2 :=
    integrable_of_continuous_of_hasCompactSupport (hf.1.continuous.norm.pow 2) (hasCompactSupport_of_eq_zero_imp hf.2.1 fun w hw => by simp [hw])
  have hb2 : Integrable fun t => b t ^ 2 := hf2.comp_sub_left z
  have i1 : Integrable fun t => a t * b t :=
    integrable_of_continuous_of_hasCompactSupport (hac.mul hbc) (hasCompactSupport_of_eq_zero_imp hacs fun t ht => by simp [ht])
  have i2 : Integrable fun t => a t * b t ^ 2 :=
    integrable_of_continuous_of_hasCompactSupport (hac.mul (hbc.pow 2)) (hasCompactSupport_of_eq_zero_imp hacs fun t ht => by simp [ht])
  have hsub : ∫ t, b t ^ 2 = ∫ w, ‖f w‖ ^ 2 :=
    integral_sub_left_eq_self (μ := volume) (fun w => ‖f w‖ ^ 2) z
  have hA0 : 0 ≤ ∫ t, a t := integral_nonneg fun t => norm_nonneg _
  calc ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2 ≤ (∫ t, a t * b t) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∫ t, a t) * ∫ t, a t * b t ^ 2 := sq_integral_weighted_le a b (fun t => norm_nonneg _) hai i1 i2
    _ ≤ (∫ t, a t) * ∫ t, M * b t ^ 2 :=
        mul_le_mul_of_nonneg_left (integral_mono i2 (hb2.const_mul M) fun t =>
          mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans (hM t)) (sq_nonneg _)) hA0
    _ = (∫ t, a t) * M * ∫ w, ‖f w‖ ^ 2 := by rw [integral_const_mul, hsub]; ring

end MonopoleEquations.Mollification

namespace MonopoleEquations
open Mollification WeightedPuncturedPlane

theorem flatConvolutionProperties : FlatConvolutionProperties := by
  intro W _ _ _ ε hε K
  refine ⟨fun f hf => ⟨isSmoothSupportedIn_cthickening_mollify hε hf, fderiv_mollify_apply hf, sq_norm_iteratedFDeriv_mollify_le hε hf, fun C hC z => norm_mollify_sub_le hε hf C hC z,
    mollify_comp_neg f, mollify_smul f, fun g hg => ⟨mollify_add hε hf.1.continuous hg.1.continuous, integral_inner_mollify_symm hε hf hg⟩,
    fun W' _ _ _ L z => mollify_comp_continuousLinearMap hε hf.1.continuous L z⟩, fun j => sq_norm_iteratedFDeriv_mollify_le_integral hε K j,
    fun y => ⟨mollifierKernel_nonneg ε y, mollifierKernel_neg ε y, mollifierKernel_eq_zero_of_le_norm hε y⟩, continuous_mollifierKernel ε, integral_mollifierKernel hε⟩

instance instFactConvolutionCalculus : Fact FlatConvolutionProperties := ⟨flatConvolutionProperties⟩

end MonopoleEquations
