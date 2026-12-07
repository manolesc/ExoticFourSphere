import MonopoleEquations.BubbleTreeModels.SampleFunctionalChartPairingBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

theorem det_leftRightMulCLM_of_norm_eq_one [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).det = 1 :=
  (((Fact.out : LeftRightMulIsDoubleCover).2.2.1 p q hp hq).2.1)

theorem integral_comp_smul_comp_add_eq {H : RealFourSpace → ℝ} (hH : Integrable H) (y : RealFourSpace) {lam : ℝ} (hlam : 0 < lam) (E O : RealFourSpace →L[ℝ] RealFourSpace)
    (hE : E.det ≠ 0) (hO : O.det = 1) (c : ℝ) :
    Integrable (fun z => lam ^ 4 * c * H (y + (lam • (E ∘L O)) z)) ∧
    ∫ z, lam ^ 4 * c * H (y + (lam • (E ∘L O)) z) = c * |E.det|⁻¹ * ∫ u, H u := by
  have hdet : (lam • (E ∘L O)).det = lam ^ 4 * E.det := by rw [det_smul_comp, hO, mul_one]
  have hL : (lam • (E ∘L O)).det ≠ 0 := by rw [hdet]; exact mul_ne_zero (by positivity) hE
  obtain ⟨hi, he⟩ := integrable_comp_affine_and_integral_eq hH y _ hL
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, hdet, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < lam ^ 4)]
  have : lam ^ 4 ≠ 0 := by positivity
  have : |E.det| ≠ 0 := abs_ne_zero.mpr hE
  field_simp

end SampleFunctionalBounds
end MonopoleEquations
