import MonopoleEquations.SectionSpacesAndFibreAlgebras.SecondDerivIntegrationByParts
open scoped RealInnerProductSpace ContDiff
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderIntegralEstimate

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def innerCompBilinear (γ : Fin 4 → W →L[ℝ] W') (i j : Fin 4) : W →L[ℝ] W →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (γ i) (γ j)

theorem innerCompBilinear_apply (γ : Fin 4 → W →L[ℝ] W') (i j : Fin 4) (v w : W) :
    innerCompBilinear γ i j v w = ⟪γ i v, γ j w⟫ := by
  simp [innerCompBilinear]

theorem abs_innerCompBilinear_apply_le (γ : Fin 4 → W →L[ℝ] W') (i j : Fin 4) (v w : W) :
    |⟪γ i v, γ j w⟫| ≤ (∑ k, ‖γ k‖) ^ 2 * (‖v‖ * ‖w‖) := by
  have hi : ‖γ i‖ ≤ ∑ k, ‖γ k‖ :=
    Finset.single_le_sum (f := fun k => ‖γ k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖γ j‖ ≤ ∑ k, ‖γ k‖ :=
    Finset.single_le_sum (f := fun k => ‖γ k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ j)
  calc |⟪γ i v, γ j w⟫| ≤ ‖γ i v‖ * ‖γ j w‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖γ i‖ * ‖v‖) * (‖γ j‖ * ‖w‖) :=
        mul_le_mul ((γ i).le_opNorm v) ((γ j).le_opNorm w) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖γ i‖ * ‖γ j‖) * (‖v‖ * ‖w‖) := by ring
    _ ≤ (∑ k, ‖γ k‖) ^ 2 * (‖v‖ * ‖w‖) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        rw [sq]
        exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)

theorem norm_apply_basisVector_le (L : RealFourSpace →L[ℝ] W) (m : Fin 4) : ‖L (basisVector m)‖ ≤ ‖L‖ := by
  have h : ‖basisVector m‖ = 1 := by simp [basisVector]
  simpa [h] using L.le_opNorm (basisVector m)

end FirstOrderIntegralEstimate
end MonopoleEquations
