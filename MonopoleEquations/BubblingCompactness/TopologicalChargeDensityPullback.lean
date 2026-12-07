import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.CurvaturePullback

variable {r s : ℕ}

def wedgeSelfCoeff (F : Fin 4 → Fin 4 → ℝ) : ℝ := F 0 1 * F 2 3 + F 0 2 * F 3 1 + F 0 3 * F 1 2

theorem det_fin_four (M : Fin 4 → Fin 4 → ℝ) : (Matrix.of M).det =
    M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
      + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
    - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
    + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
    - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
      + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

theorem wedgeSelfCoeff_congr_eq_det_mul (M F : Fin 4 → Fin 4 → ℝ) (hF : ∀ m n, F m n = -F n m) :
    wedgeSelfCoeff (fun i j => ∑ m, ∑ n, M m i * M n j * F m n) = (Matrix.of M).det * wedgeSelfCoeff F := by
  have d : ∀ m, F m m = 0 := fun m => by have := hF m m; linarith
  have h10 := hF 1 0
  have h20 := hF 2 0
  have h30 := hF 3 0
  have h21 := hF 2 1
  have h31 := hF 3 1
  have h32 := hF 3 2
  rw [det_fin_four]
  simp only [wedgeSelfCoeff, Fin.sum_univ_four, d, h10, h20, h30, h21, h31, h32]
  ring

theorem topologicalChargeDensity_eq_sum (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    topologicalChargeDensity f F = ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then 4 * wedgeSelfCoeff (fun m n => F m n α) else 0 := by
  simp only [topologicalChargeDensity, Fin.sum_univ_three]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs
  · simp [selfDualComponents, antiSelfDualComponents, cotangentTensorEntry, wedgeSelfCoeff]
    ring
  · simp

theorem topologicalChargeDensity_congr_eq_det_mul (f : GaugeFactor r s) (M : Fin 4 → Fin 4 → ℝ) (F G : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)))
    (hF : ∀ m n, F m n = -F n m) (hG : ∀ i j, G i j = ∑ m, ∑ n, (M m i * M n j) • F m n) :
    topologicalChargeDensity f G = (Matrix.of M).det * topologicalChargeDensity f F := by
  rw [topologicalChargeDensity_eq_sum, topologicalChargeDensity_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα : (fun m n => G m n α) = fun i j => ∑ m, ∑ n, M m i * M n j * F m n α := by
    funext i j
    rw [hG]
    simp
  have hFα : ∀ m n, (fun m n => F m n α) m n = -(fun m n => F m n α) n m := by
    intro m n
    show F m n α = -(F n m α)
    rw [hF m n]
    simp
  split_ifs
  · rw [hα, wedgeSelfCoeff_congr_eq_det_mul M _ hFα]
    ring
  · simp

theorem bracket_eq_neg_bracket (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  have h : ∀ a b : InfinitesimalGaugeAlgebra r s,
      InfinitesimalGaugeAlgebra.bracket a b = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra a * InfinitesimalGaugeAlgebra.toGaugeAlgebra b - InfinitesimalGaugeAlgebra.toGaugeAlgebra b * InfinitesimalGaugeAlgebra.toGaugeAlgebra a) :=
    fun _ _ => rfl
  rw [h, h, ← map_neg, neg_sub]

theorem fieldStrength_eq_neg_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (m n : Fin 4) :
    fieldStrength e A x m n = -fieldStrength e A x n m := by
  simp only [fieldStrength, PiLp.toLp_apply, Frame.structureCoeff]
  rw [bracket_eq_neg_bracket (A x m)]
  have : ∀ k, e.coframe x (VectorField.lieBracket ℝ (e.basisVector m) (e.basisVector n) x) k =
      -(e.coframe x (VectorField.lieBracket ℝ (e.basisVector n) (e.basisVector m) x) k) := by
    intro k
    rw [VectorField.lieBracket_swap]
    simp
  simp only [this, neg_smul, Finset.sum_neg_distrib]
  abel

theorem det_eq_det_matrixEntry (O : RealFourSpace →L[ℝ] RealFourSpace) : O.det = (Matrix.of fun m i => matrixEntry O m i).det := by
  show LinearMap.det (O : RealFourSpace →ₗ[ℝ] RealFourSpace) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  congr 1

end MonopoleEquations.CurvaturePullback
