import MonopoleEquations.BubblingCompactness.QuaternionInversionDerivative
open scoped Quaternion RealInnerProductSpace ContDiff
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace QuaternionInversion

theorem quaternionNegInv_ne_zero {x : RealFourSpace} (hx : x ≠ 0) : quaternionNegInv x ≠ 0 := by
  intro h
  have := norm_quaternionNegInv x
  rw [h, norm_zero, eq_comm, inv_eq_zero, norm_eq_zero] at this
  exact hx this

theorem image_quaternionNegInv_preimage_diff_zero (T : Set RealFourSpace) : quaternionNegInv '' (quaternionNegInv ⁻¹' T \ {0}) = T \ {0} := by
  ext y; constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨hx, quaternionNegInv_ne_zero hx0⟩
  · rintro ⟨hy, hy0⟩
    refine ⟨quaternionNegInv y, ⟨?_, quaternionNegInv_ne_zero hy0⟩, quaternionNegInv_quaternionNegInv y⟩
    show quaternionNegInv (quaternionNegInv y) ∈ T
    rw [quaternionNegInv_quaternionNegInv]; exact hy

theorem integrableOn_iff_and_integral_comp_quaternionNegInv [Fact LeftRightMulIsDoubleCover] (u : RealFourSpace → ℝ) (T : Set RealFourSpace) (hT : MeasurableSet T) :
    (IntegrableOn u T ↔ IntegrableOn (fun w => u (quaternionNegInv w) / ‖w‖ ^ 8) (quaternionNegInv ⁻¹' T)) ∧
    (∫ w in quaternionNegInv ⁻¹' T, u (quaternionNegInv w) / ‖w‖ ^ 8) = ∫ y in T, u y := by
  set s := quaternionNegInv ⁻¹' T \ {0} with hsdef
  have hs : MeasurableSet s := (measurable_quaternionNegInv hT).diff (measurableSet_singleton 0)
  have hf' : ∀ x ∈ s, HasFDerivWithinAt quaternionNegInv (fderiv ℝ quaternionNegInv x) s x := fun x hx =>
    (hasFDerivAt_quaternionNegInv hx.2).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn quaternionNegInv s := (Function.Involutive.injective quaternionNegInv_quaternionNegInv).injOn
  have hdet : EqOn (fun x => |(fderiv ℝ quaternionNegInv x).det| • u (quaternionNegInv x))
      (fun w => u (quaternionNegInv w) / ‖w‖ ^ 8) s := by
    intro x hx
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2
    simp only [det_fderiv_quaternionNegInv hx.2, smul_eq_mul]
    rw [abs_of_pos (by positivity), inv_pow, div_eq_inv_mul]
  have h0 : volume ({0} : Set RealFourSpace) = 0 := measure_singleton 0
  have hae1 : (T \ {0} : Set RealFourSpace) =ᵐ[volume] T := sdiff_null_ae_eq_self h0
  have hae2 : s =ᵐ[volume] quaternionNegInv ⁻¹' T := sdiff_null_ae_eq_self h0
  have hJ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf' hinj u
  have hI := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hinj u
  rw [image_quaternionNegInv_preimage_diff_zero] at hJ hI
  constructor
  · rw [← integrableOn_congr_set_ae hae1, hJ, integrableOn_congr_fun hdet hs,
      integrableOn_congr_set_ae hae2]
  · rw [← setIntegral_congr_set hae1, hI, setIntegral_congr_fun hs hdet,
      setIntegral_congr_set hae2]

end QuaternionInversion
end MonopoleEquations
