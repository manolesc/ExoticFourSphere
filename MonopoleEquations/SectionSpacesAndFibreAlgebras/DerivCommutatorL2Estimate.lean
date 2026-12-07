import MonopoleEquations.SectionSpacesAndFibreAlgebras.KernelWeightedSquareBound
import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierScaledKernel
open scoped Topology ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open MollifierCommutatorKernel

theorem derivCommutatorL2Estimate_holds : DerivCommutatorL2Estimate := by
  intro W _ _ _ W' _ _ _ ρ K a v hρ hK ha has
  obtain ⟨La0, hL⟩ := ha.lipschitzWith_of_hasCompactSupport has (by simp)
  obtain ⟨Ma0, hM⟩ := (has.fderiv ℝ).exists_bound_of_continuous (ha.continuous_fderiv (by simp))
  set La : ℝ := (La0 : ℝ)
  set Ma : ℝ := max Ma0 0
  have hLa : ∀ x y, ‖a x - a y‖ ≤ La * ‖x - y‖ := fun x y => by
    simpa [dist_eq_norm] using hL.dist_le_mul x y
  have hMa : ∀ y, ‖fderiv ℝ a y‖ ≤ Ma := fun y => (hM y).trans (le_max_left _ _)
  refine ⟨(∫ w, kernelProfile ρ La Ma v w) ^ 2, fun n f hf hfK => ?_⟩
  have hfs : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hfK
  have key := integral_norm_sq_le_of_le_integral_kernel_mul (scaledKernel ρ La Ma v n) (∫ w, kernelProfile ρ La Ma v w)
    (scaledKernel_nonneg hρ (NNReal.coe_nonneg _) (le_max_right _ _) v n) (continuous_scaledKernel hρ _ _ v n)
    (hasCompactSupport_scaledKernel hρ _ _ v n) (le_of_eq (integral_scaledKernel_eq_integral_kernelProfile _ _ v n))
    (fun y => ‖f y‖) (fun y => norm_nonneg _) hf.continuous.norm hfs.norm
    (fun x => a x (fderiv ℝ (convolve (rescaledMollifier ρ n) f) x v) -
      convolve (rescaledMollifier ρ n) (fun y => a y (fderiv ℝ f y v)) x) ?_
  · have e : integralJetNormSq K 0 f = ∫ y, ‖f y‖ ^ 2 := by
      unfold integralJetNormSq jetNormSq
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, norm_iteratedFDeriv_zero]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))])
    rw [e]
    simpa using key
  · intro x
    rw [apply_fderiv_convolve_sub_convolve_eq_neg_integral hρ n a ha f hf hfs x v, norm_neg]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    · exact (((continuous_scaledKernel hρ _ _ v n).comp (continuous_const.sub continuous_id)).mul
        hf.continuous.norm).integrable_of_hasCompactSupport
        (hfs.norm.mul_left (f := fun y => scaledKernel ρ La Ma v n (x - y)))
    · exact Eventually.of_forall fun y => (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_smul_sub_le_scaledKernel hρ n a ha hLa hMa x v y) (norm_nonneg _))

instance instFactDerivCommutatorL2Estimate : Fact DerivCommutatorL2Estimate := ⟨derivCommutatorL2Estimate_holds⟩

end MonopoleEquations
