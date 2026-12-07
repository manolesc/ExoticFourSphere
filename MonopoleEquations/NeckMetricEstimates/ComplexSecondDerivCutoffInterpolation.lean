import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivAlgebra
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ComplexSecondDeriv
open SecondDerivComplexStructure
variable [Fact OrthogonalComplexStructureFacts]

theorem le_inner_apply_cutoff_interpolation {u u' χ : RealFourSpace → ℝ} {x : RealFourSpace} (v : RealFourSpace) (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) (hχ : IsSmoothNear χ x) :
    (1 - χ x) * ⟪complexSecondDeriv u x v, v⟫ + χ x * ⟪complexSecondDeriv u' x v, v⟫ -
      (|u' x - u x| * ‖iteratedFDeriv ℝ 2 χ x‖ + 2 * ‖fderiv ℝ χ x‖ * ‖fderiv ℝ u' x - fderiv ℝ u x‖) * ‖v‖ ^ 2 ≤
    ⟪complexSecondDeriv (fun y => (1 - χ y) * u y + χ y * u' y) x v, v⟫ := by
  have hw : (fun y => (1 - χ y) * u y + χ y * u' y) = fun y => u y + χ y * (u' y - u y) := by
    funext y; ring
  have hd : IsSmoothNear (fun y => u' y - u y) x := isSmoothNear_sub hu' hu
  have hlev : complexSecondDeriv (fun y => u y + χ y * (u' y - u y)) x = complexSecondDeriv u x +
      (χ x • (complexSecondDeriv u' x - complexSecondDeriv u x) + (u' x - u x) • complexSecondDeriv χ x +
        (2 : ℝ) • complexSymmProduct (fderiv ℝ χ x) (fderiv ℝ u' x - fderiv ℝ u x)) := by
    rw [(add_and_sub hu (isSmoothNear_mul hχ hd)).1, mul hχ hd, (add_and_sub hu' hu).2,
      fderiv_fun_sub (differentiableAt (contDiffAt_of_isSmoothNear hu')) (differentiableAt (contDiffAt_of_isSmoothNear hu))]
  rw [hw, hlev]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, inner_add_left, inner_sub_left, real_inner_smul_left]
  have b1 := abs_inner_complexSecondDeriv_le χ x v v
  have b2 := abs_inner_complexSymmProduct_le (fderiv ℝ χ x) (fderiv ℝ u' x - fderiv ℝ u x) v v
  have b1' : |(u' x - u x) * ⟪complexSecondDeriv χ x v, v⟫| ≤ |u' x - u x| * (‖iteratedFDeriv ℝ 2 χ x‖ * ‖v‖ * ‖v‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
  have n1 := neg_abs_le ((u' x - u x) * ⟪complexSecondDeriv χ x v, v⟫)
  have n2 := neg_abs_le ⟪complexSymmProduct (fderiv ℝ χ x) (fderiv ℝ u' x - fderiv ℝ u x) v, v⟫
  have sq : ‖v‖ ^ 2 = ‖v‖ * ‖v‖ := by ring
  rw [sq]
  nlinarith

end ComplexSecondDeriv
end MonopoleEquations
