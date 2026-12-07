import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFlatLimit

theorem norm_piLp_fin_four_le_two_mul {W : Type} [NormedAddCommGroup W] (x : PiLp 2 (fun _ : Fin 4 => W)) (B : ℝ)
    (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ 2 * B := by
  have h0 : 0 ≤ B := le_trans (norm_nonneg _) (h 0)
  have hs : ‖x‖ ^ 2 ≤ (2 * B) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 4, B ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = (2 * B) ^ 2 := by simp; ring
  nlinarith [norm_nonneg x]

theorem abs_matrixEntry_le_norm (L : RealFourSpace →L[ℝ] RealFourSpace) (m i : Fin 4) : |matrixEntry L m i| ≤ ‖L‖ := by
  calc |matrixEntry L m i| = ‖L (EuclideanSpace.single i 1) m‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖L‖ * ‖(EuclideanSpace.single i 1 : RealFourSpace)‖ := L.le_opNorm _
    _ = ‖L‖ := by simp

theorem abs_det_le_mul_norm_pow_four (L : RealFourSpace →L[ℝ] RealFourSpace) : |L.det| ≤ 24 * ‖L‖ ^ 4 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h1 : L.det = (LinearMap.toMatrix b b (L : RealFourSpace →ₗ[ℝ] RealFourSpace)).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [h1]
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := LinearMap.toMatrix b b (L : RealFourSpace →ₗ[ℝ] RealFourSpace))
    (x := ‖L‖) (fun i j => by
      rw [LinearMap.toMatrix_apply]
      simpa [b, matrixEntry] using abs_matrixEntry_le_norm L i j)
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  simp only [AbsoluteValue.abs_apply, nsmul_eq_mul, Fintype.card_fin] at this
  rw [h24] at this
  exact this

theorem det_mul_det_coframe_eq_one (e : Frame) (x : RealFourSpace) (h : (e x).IsInvertible) :
    (e x).det * (e.coframe x).det = 1 := by
  have h2 : ((e x) ∘L (e x).inverse).det = 1 := by
    rw [h.self_comp_inverse]
    show LinearMap.det (LinearMap.id : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1
    exact LinearMap.det_id
  have h3 : ((e x) ∘L (e x).inverse).det = (e x).det * ((e x).inverse).det :=
    LinearMap.det_comp _ _
  rw [h3] at h2
  exact h2

end BlowUpFlatLimit
end MonopoleEquations
