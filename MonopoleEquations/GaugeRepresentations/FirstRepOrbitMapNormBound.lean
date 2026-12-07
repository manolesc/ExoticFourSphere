import MonopoleEquations.GaugeRepresentations.FirstRepOrbitMapInjective
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepOrbitMapInjectivity

theorem norm_sq_orbitMap_components_eq {τ : ℝ} (hτ : τ * τ = 1 / 2) (a0 a1 a2 b0 b1 b2 p : ℍ) :
    ‖-(a0 * imaginaryUnits 0 + a1 * imaginaryUnits 1 + a2 * imaginaryUnits 2)‖ ^ 2
    + ‖-(a0 * (imaginaryUnits 0 * imaginaryUnits 0) + a1 * (imaginaryUnits 0 * imaginaryUnits 1) + a2 * (imaginaryUnits 0 * imaginaryUnits 2))‖ ^ 2
    + ‖(2 : ℝ) • (b2 * imaginaryUnits 0) - τ • (p * imaginaryUnits 1)‖ ^ 2
    + ‖-((2 : ℝ) • (b1 * imaginaryUnits 0)) - τ • (p * imaginaryUnits 2)‖ ^ 2
    + ‖(2 * τ) • (b1 * imaginaryUnits 2) - (2 * τ) • (b2 * imaginaryUnits 1) + p * imaginaryUnits 0‖ ^ 2
    + ‖τ • (-(a0 * (imaginaryUnits 1 * imaginaryUnits 0) + a1 * (imaginaryUnits 1 * imaginaryUnits 1) + a2 * (imaginaryUnits 1 * imaginaryUnits 2))
      - (2 : ℝ) • (b0 * imaginaryUnits 2))‖ ^ 2
    + ‖τ • (-(a0 * (imaginaryUnits 2 * imaginaryUnits 0) + a1 * (imaginaryUnits 2 * imaginaryUnits 1) + a2 * (imaginaryUnits 2 * imaginaryUnits 2))
      + (2 : ℝ) • (b0 * imaginaryUnits 1))‖ ^ 2
    = ‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2 + ‖b0‖ ^ 2 + ‖b1‖ ^ 2 + ‖b2‖ ^ 2 + ‖p‖ ^ 2
      + (‖a1 + a2 * imaginaryUnits 0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2 + 2 * ‖a0 - b0‖ ^ 2 + ‖b0‖ ^ 2
        + 3 * ‖b1‖ ^ 2 + 3 * ‖b2‖ ^ 2 + ‖p‖ ^ 2 + 2 * ‖b1 * imaginaryUnits 2 - b2 * imaginaryUnits 1‖ ^ 2) := by
  have h2 : τ ^ 2 = 1 / 2 := by rw [sq]; exact hτ
  simp only [quaternion_norm_sq_eq_coords]
  simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring_nf
  rw [h2]
  ring

theorem sum_norm_sq_eq_sum_norm_sq_quaternionOfCoords (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) : ∑ m, ‖ξ m‖ ^ 2 = ∑ α, ‖quaternionOfCoords ξ α‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, quaternion_norm_sq_eq_coords, quaternionOfCoords_re, quaternionOfCoords_imI, quaternionOfCoords_imJ, quaternionOfCoords_imK, Real.norm_eq_abs,
    sq_abs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => by rw [Fin.sum_univ_four]

end FirstRepOrbitMapInjectivity
open FirstRepOrbitMapInjectivity

theorem sum_norm_sq_le_norm_sq_quaternionicOrbitMap_firstRepBasePoint [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] {σ : ℝ} : IsSign σ → ∀ ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2,
    ∑ m, ‖ξ m‖ ^ 2 ≤ ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ‖ ^ 2 := by
  intro hσ ξ
  rw [sum_norm_sq_eq_sum_norm_sq_quaternionOfCoords, PiLp.norm_sq_eq_of_L2]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [quaternionicOrbitMap_firstRepBasePoint_inr_zero, quaternionicOrbitMap_firstRepBasePoint_inr_one, quaternionicOrbitMap_firstRepBasePoint_inl_zero_zero, quaternionicOrbitMap_firstRepBasePoint_inl_zero_one, quaternionicOrbitMap_firstRepBasePoint_inl_zero_two, quaternionicOrbitMap_firstRepBasePoint_inl_one_zero, quaternionicOrbitMap_firstRepBasePoint_inl_one_one, quaternionicOrbitMap_firstRepBasePoint_inl_one_two]
  have h := norm_sq_orbitMap_components_eq (div_sqrt_two_mul_self_of_isSign hσ) (quaternionOfCoords ξ (.inl (0, 0))) (quaternionOfCoords ξ (.inl (0, 1))) (quaternionOfCoords ξ (.inl (0, 2)))
    (quaternionOfCoords ξ (.inl (1, 0))) (quaternionOfCoords ξ (.inl (1, 1))) (quaternionOfCoords ξ (.inl (1, 2))) (quaternionOfCoords ξ (.inr 0))
  have hnn : 0 ≤ ‖quaternionOfCoords ξ (.inl (0, 1)) + quaternionOfCoords ξ (.inl (0, 2)) * imaginaryUnits 0‖ ^ 2 + ‖quaternionOfCoords ξ (.inl (0, 1))‖ ^ 2
      + ‖quaternionOfCoords ξ (.inl (0, 2))‖ ^ 2 + 2 * ‖quaternionOfCoords ξ (.inl (0, 0)) - quaternionOfCoords ξ (.inl (1, 0))‖ ^ 2
      + ‖quaternionOfCoords ξ (.inl (1, 0))‖ ^ 2 + 3 * ‖quaternionOfCoords ξ (.inl (1, 1))‖ ^ 2 + 3 * ‖quaternionOfCoords ξ (.inl (1, 2))‖ ^ 2
      + ‖quaternionOfCoords ξ (.inr 0)‖ ^ 2 + 2 * ‖quaternionOfCoords ξ (.inl (1, 1)) * imaginaryUnits 2 - quaternionOfCoords ξ (.inl (1, 2)) * imaginaryUnits 1‖ ^ 2 := by
    positivity
  linarith

end MonopoleEquations
