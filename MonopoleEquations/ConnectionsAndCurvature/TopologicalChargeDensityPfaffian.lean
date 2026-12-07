import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeDensityPfaffian
variable {r s : ℕ}

def pfaffian (a : Fin 4 → Fin 4 → ℝ) : ℝ := a 0 1 * a 2 3 + a 0 2 * a 3 1 + a 0 3 * a 1 2

theorem topologicalChargeDensity_eq_sum_pfaffian (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    topologicalChargeDensity f F = ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then 4 * pfaffian (fun i j => F i j α) else 0 := by
  unfold topologicalChargeDensity
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs
  · simp [Fin.sum_univ_three, selfDualComponents, antiSelfDualComponents, pfaffian]; ring
  · simp

theorem sum_alternatingSymbolFour_mul_eq_eight_mul_pfaffian (a : Fin 4 → Fin 4 → ℝ) (hs : ∀ i j, a j i = -a i j) :
    ∑ i, ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * (a i j * a k l) = 8 * pfaffian a := by
  have h0 : ∀ i, a i i = 0 := fun i => by have := hs i i; linarith
  simp [Fin.sum_univ_four, alternatingSymbolFour, pfaffian, h0, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  norm_num
  ring

theorem pfaffian_conj_eq_det_mul (H : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → Fin 4 → ℝ) (hs : ∀ i j, a j i = -a i j) :
    pfaffian (fun i j => ∑ k, ∑ l, H i k * (H j l * a k l)) = H.det * pfaffian a := by
  have h0 : ∀ i, a i i = 0 := fun i => by have := hs i i; linarith
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pfaffian]
  simp [h0, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, Fin.succAbove,
    Matrix.submatrix]
  ring

theorem topologicalChargeDensity_eq_sub_factorNormSq (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    topologicalChargeDensity f F = factorNormSq f (selfDualComponents _ F) - factorNormSq f (antiSelfDualComponents _ F) := by
  unfold topologicalChargeDensity factorNormSq factorInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> ring

theorem sum_mul_factorInner_eq_sum_basisIndex (f : GaugeFactor r s) (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    ∑ i, ∑ j, ∑ k, ∑ l, g i j k l * factorInner f (F i j) (F k l) =
      ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then ∑ i, ∑ j, ∑ k, ∑ l, g i j k l * (F i j α * F k l α) else 0 := by
  have : ∀ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then ∑ i, ∑ j, ∑ k, ∑ l, g i j k l * (F i j α * F k l α) else 0)
      = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l * (if α.factor = f then F i j α * F k l α else 0) := by
    intro α; split_ifs <;> simp
  simp only [this]
  symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [factorInner, Finset.mul_sum]

theorem topologicalChargeDensity_eq_sum_alternatingSymbolFour_div_two (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hF : ∀ i j, F j i = -F i j) :
    topologicalChargeDensity f F = (∑ i, ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * factorInner f (F i j) (F k l)) / 2 := by
  rw [sum_mul_factorInner_eq_sum_basisIndex, topologicalChargeDensity_eq_sum_pfaffian, Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs
  · rw [sum_alternatingSymbolFour_mul_eq_eight_mul_pfaffian (fun i j => F i j α) (fun i j => by rw [hF]; rfl)]; ring
  · simp

theorem cotangentTensorMap_cotangentTensorMap_apply (h : RealFourSpace →L[ℝ] RealFourSpace) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (i j : Fin 4) (α : GaugeAlgebraBasisIndex r s) :
    pullbackTensorMap h (pullbackTensorMap h (ContinuousLinearMap.id ℝ _)) F i j α =
      ∑ k, ∑ l, h (EuclideanSpace.single i 1) k * (h (EuclideanSpace.single j 1) l * F k l α) := by
  simp [cotangentTensorMap_apply, Finset.mul_sum]

theorem det_eq_det_matrix_of_single (h : RealFourSpace →L[ℝ] RealFourSpace) :
    h.det = (Matrix.of fun i k => h (EuclideanSpace.single i 1) k).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    ← Matrix.det_transpose]
  congr 1

theorem topologicalChargeDensity_cotangentTensorMap_eq_det_mul (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hF : ∀ i j, F j i = -F i j) (h : RealFourSpace →L[ℝ] RealFourSpace) :
    topologicalChargeDensity f (pullbackTensorMap h (pullbackTensorMap h (ContinuousLinearMap.id ℝ _)) F) = h.det * topologicalChargeDensity f F := by
  rw [topologicalChargeDensity_eq_sum_pfaffian, topologicalChargeDensity_eq_sum_pfaffian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs
  · simp only [cotangentTensorMap_cotangentTensorMap_apply]
    rw [det_eq_det_matrix_of_single]
    have := pfaffian_conj_eq_det_mul (Matrix.of fun i k => h (EuclideanSpace.single i 1) k) (fun i j => F i j α)
      (fun i j => by rw [hF]; rfl)
    simp only [Matrix.of_apply] at this
    rw [this]; ring
  · simp

end TopologicalChargeDensityPfaffian
open TopologicalChargeDensityPfaffian

theorem topologicalChargeDensityFormulas : TopologicalChargeDensityFormulas := by
  intro r s f F hF
  exact ⟨topologicalChargeDensity_eq_sub_factorNormSq f F, topologicalChargeDensity_eq_sum_alternatingSymbolFour_div_two f F hF, fun h => topologicalChargeDensity_cotangentTensorMap_eq_det_mul f F hF h⟩

instance instFactTopologicalChargeDensityFormulas : Fact TopologicalChargeDensityFormulas := ⟨topologicalChargeDensityFormulas⟩

end MonopoleEquations
