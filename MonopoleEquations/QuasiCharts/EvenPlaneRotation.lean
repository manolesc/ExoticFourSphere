import MonopoleEquations.QuasiCharts.ModelCoordinateInverse
open scoped ContDiff Topology Real Quaternion
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WarpedModelCoordinates
open TubeModelGeometry

theorem evenPlaneRotation_apply (α : ℝ) (v : RealFourSpace) : evenPlaneRotation α v = WithLp.toLp 2
    ![Real.cos α * v 0 - Real.sin α * v 2, v 1, Real.sin α * v 0 + Real.cos α * v 2, v 3] := by
  ext i; fin_cases i <;> simp [evenPlaneRotation]

theorem evenPlaneRotation_comp_neg (α : ℝ) : evenPlaneRotation α ∘L evenPlaneRotation (-α) = 1 := by
  ext v i
  have h := Real.cos_sq_add_sin_sq α
  fin_cases i <;> simp [evenPlaneRotation_apply, Real.cos_neg, Real.sin_neg]
  · linear_combination v 0 * h
  · linear_combination v 2 * h

theorem leftRightMulCLM_apply (p q : ℍ) (v : RealFourSpace) (m : Fin 4) : leftRightMulCLM p q v m = ∑ n, leftRightMulMatrix p q m n * v n := by
  simp [leftRightMulCLM]

theorem leftRightMulCLM_quaternionExpJ (α : ℝ) : leftRightMulCLM (PlanarFieldEquations.quaternionExpJ (-α / 2)) (PlanarFieldEquations.quaternionExpJ (α / 2)) = evenPlaneRotation (-α) := by
  ext v i
  have h := Real.cos_sq_add_sin_sq (α / 2)
  have hc : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have hs : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [leftRightMulCLM_apply]
  fin_cases i <;> simp [evenPlaneRotation_apply, Fin.sum_univ_four, leftRightMulMatrix, quaternionCoords, quaternionBasis, PlanarFieldEquations.quaternionExpJ, Real.cos_neg, Real.sin_neg,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, neg_div]
  · linear_combination (-v 0) * hc - v 0 * h - v 2 * hs
  · linear_combination v 1 * h
  · linear_combination v 0 * hs - v 2 * hc - v 2 * h
  · linear_combination v 3 * h

theorem norm_quaternionExpJ (β : ℝ) : ‖PlanarFieldEquations.quaternionExpJ β‖ = 1 := by
  have h1 : ‖PlanarFieldEquations.quaternionExpJ β‖ * ‖PlanarFieldEquations.quaternionExpJ β‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [PlanarFieldEquations.quaternionExpJ, quaternionMk]
  have h2 := norm_nonneg (PlanarFieldEquations.quaternionExpJ β)
  nlinarith

theorem isOrientedOrthogonalNormalizingIf_evenPlaneRotation (hL : OrthogonalComplexStructureFacts) (α : ℝ) : IsOrientedOrthogonalNormalizingIf (evenPlaneRotation α) False := by
  have h := (hL.isOrientedOrthogonalNormalizingIf_quaternionAction (PlanarFieldEquations.quaternionExpJ (α / 2)) (PlanarFieldEquations.quaternionExpJ (-α / 2)) (norm_quaternionExpJ _) (norm_quaternionExpJ _)).1
  have he := leftRightMulCLM_quaternionExpJ (-α)
  simp only [neg_neg] at he
  rwa [he] at h

theorem normalizesComplexStructure_evenPlaneRotation_pi : NormalizesComplexStructure (evenPlaneRotation Real.pi) := by
  right
  intro v
  ext i
  fin_cases i <;> simp [complexStructure, evenPlaneRotation_apply, leftRightMulCLM_apply, Fin.sum_univ_four, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem isOrientedOrthogonalNormalizingIf_evenPlaneRotation_pi (hL : OrthogonalComplexStructureFacts) : IsOrientedOrthogonalNormalizingIf (evenPlaneRotation Real.pi) True :=
  ⟨(isOrientedOrthogonalNormalizingIf_evenPlaneRotation hL _).1, (isOrientedOrthogonalNormalizingIf_evenPlaneRotation hL _).2.1, fun _ => normalizesComplexStructure_evenPlaneRotation_pi⟩

end WarpedModelCoordinates
end MonopoleEquations
