import MonopoleEquations.RadialAndCylinderGauges.WarpedFrameDerivatives
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedFieldEquations
open PlanarFieldEquations

theorem firstFiberPotential_eq (c : ℂ → FieldSpace) : firstFiberPotential c = fun w => (c w).fst 1 := rfl
theorem secondFiberPotential_eq (c : ℂ → FieldSpace) : secondFiberPotential c = fun w => (c w).fst 3 := rfl
theorem potentialRe_eq (m : WarpedMetric) (c : ℂ → FieldSpace) : potentialRe m c = fun w => Real.exp (m.logConformalFactor w) • (c w).fst 0 := rfl
theorem potentialIm_eq (m : WarpedMetric) (c : ℂ → FieldSpace) : potentialIm m c = fun w => Real.exp (m.logConformalFactor w) • (c w).fst 2 := rfl

variable {m : WarpedMetric} {U : Set ℂ} {z : ℂ} [Fact WarpedFrameFormulas] (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U)
  {c : ℂ → FieldSpace} (hc : DifferentiableAt ℝ c z)
include hm hz hc

theorem exp_smul_fieldStrength_zero_one : Real.exp (m.logConformalFactor z) • fieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 0 1 = curvatureReFirstFiber m c z := by
  have h1 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 1) (differentiableAt_fst_apply c hc 1)
  have h0 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 0) (differentiableAt_fst_apply c hc 0)
  have hs : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  simp only [fieldStrength, liftedPotential, complexCoord_complexEmbedding]
  rw [h1.1, h0.2.1]
  simp only [Fin.sum_univ_four, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  simp [curvatureReFirstFiber, adjointCovDerivRe, potentialRe, firstFiberPotential_eq, map_smul, Real.exp_neg, smul_smul]

theorem exp_smul_fieldStrength_two_three : Real.exp (m.logConformalFactor z) • fieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 2 3 = curvatureImSecondFiber m c z := by
  have h3 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 3) (differentiableAt_fst_apply c hc 3)
  have h2 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 2) (differentiableAt_fst_apply c hc 2)
  have hs : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  simp only [fieldStrength, liftedPotential, complexCoord_complexEmbedding]
  rw [h3.2.2.1, h2.2.2.2]
  simp only [Fin.sum_univ_four, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  simp [curvatureImSecondFiber, adjointCovDerivIm, potentialIm, secondFiberPotential_eq, map_smul, Real.exp_neg, smul_smul]

theorem exp_two_mul_smul_fieldStrength_zero_two : Real.exp (2 * m.logConformalFactor z) • fieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 0 2 = curvatureReIm m c z := by
  have h2 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 2) (differentiableAt_fst_apply c hc 2)
  have h0 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 0) (differentiableAt_fst_apply c hc 0)
  have hs : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  have hσ : DifferentiableAt ℝ m.logConformalFactor z := differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_logConformalFactor hm.isOpen hz
  simp only [fieldStrength, liftedPotential, complexCoord_complexEmbedding]
  rw [h2.1, h0.2.2.1]
  simp only [Fin.sum_univ_four, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  rw [curvatureReIm, potentialIm_eq, potentialRe_eq, derivAlongReal_smul hσ.exp (differentiableAt_fst_apply c hc 2), derivAlongImag_smul hσ.exp (differentiableAt_fst_apply c hc 0), derivAlongReal_exp hσ, derivAlongImag_exp hσ,
    show 2 * m.logConformalFactor z = m.logConformalFactor z + m.logConformalFactor z by ring, Real.exp_add]
  simp [map_smul, Real.exp_neg, smul_smul]
  all_goals (match_scalars <;> field_simp)

theorem fieldStrength_three_one : fieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 3 1 = InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z) := by
  have h1 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 1) (differentiableAt_fst_apply c hc 1)
  have h3 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 3) (differentiableAt_fst_apply c hc 3)
  simp only [fieldStrength, liftedPotential, complexCoord_complexEmbedding]
  rw [h1.2.2.2, h3.2.1]
  simp only [Fin.sum_univ_four, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  simp [firstFiberPotential_eq, secondFiberPotential_eq]

theorem exp_smul_fieldStrength_zero_three : Real.exp (m.logConformalFactor z) • fieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 0 3 = curvatureReSecondFiber m c z := by
  have h3 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 3) (differentiableAt_fst_apply c hc 3)
  have h0 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 0) (differentiableAt_fst_apply c hc 0)
  have hs : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  simp only [fieldStrength, liftedPotential, complexCoord_complexEmbedding]
  rw [h3.1, h0.2.2.2]
  simp only [Fin.sum_univ_four, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  simp [curvatureReSecondFiber, adjointCovDerivRe, potentialRe, secondFiberPotential_eq, map_smul, Real.exp_neg, smul_smul]

theorem exp_smul_fieldStrength_one_two : Real.exp (m.logConformalFactor z) • fieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 1 2 = -curvatureImFirstFiber m c z := by
  have h2 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 2) (differentiableAt_fst_apply c hc 2)
  have h1 := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun w => (c w).fst 1) (differentiableAt_fst_apply c hc 1)
  have hs : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  simp only [fieldStrength, liftedPotential, complexCoord_complexEmbedding]
  rw [h2.2.1, h1.2.2.1]
  simp only [Fin.sum_univ_four, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  rw [InfinitesimalGaugeAlgebra.bracket_anticomm ((c z).fst 1)]
  simp [curvatureImFirstFiber, adjointCovDerivIm, potentialIm, firstFiberPotential_eq, map_smul, Real.exp_neg]
  all_goals (match_scalars <;> field_simp)

end WarpedFieldEquations
end MonopoleEquations
