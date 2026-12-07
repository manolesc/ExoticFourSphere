import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
import MonopoleEquations.ConnectionsAndCurvature.SmoothInverseSquareRoot
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace PositiveOperatorInverseSqrt

theorem isOpen_positiveDefiniteOperators : IsOpen positiveDefiniteOperators := by
  rw [Metric.isOpen_iff]
  intro S hS
  have hsph : IsCompact (sphere (0:RealFourSpace) 1) := isCompact_sphere 0 1
  have hne : (sphere (0:RealFourSpace) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨u, hu, hmin⟩ := hsph.exists_isMinOn hne
    (f := fun v => ⟪S v, v⟫) (by fun_prop : Continuous fun v => ⟪S v, v⟫).continuousOn
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hm : 0 < ⟪S u, u⟫ := hS u hu0
  have hbound : ∀ v, ⟪S u, u⟫ * ‖v‖ ^ 2 ≤ ⟪S v, v⟫ := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hw : ‖v‖⁻¹ • v ∈ sphere (0:RealFourSpace) 1 := by
      simp [norm_smul, hv'.ne']
    have h1 := hmin hw
    simp only [mem_ofPred_eq, map_smul, real_inner_smul_left, real_inner_smul_right] at h1
    calc ⟪S u, u⟫ * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪S v, v⟫)) * ‖v‖ ^ 2 := by gcongr
      _ = ⟪S v, v⟫ := by field_simp
  refine ⟨⟪S u, u⟫, hm, fun S' hS' v hv => ?_⟩
  rw [mem_ball, dist_eq_norm] at hS'
  have h1 : |⟪(S' - S) v, v⟫| ≤ ‖S' - S‖ * ‖v‖ ^ 2 := by
    calc |⟪(S' - S) v, v⟫| ≤ ‖(S' - S) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖S' - S‖ * ‖v‖ * ‖v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring
  have h2 : ⟪S' v, v⟫ = ⟪S v, v⟫ + ⟪(S' - S) v, v⟫ := by
    simp [inner_sub_left]
  have hv2 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  have h3 := mul_lt_mul_of_pos_right hS' hv2
  have h4 := hbound v
  have h5 := (abs_le.1 h1).1
  rw [h2]; nlinarith

theorem mul_comm_of_mul_mul_eq_one {T S : RealFourSpace →L[ℝ] RealFourSpace} (h : T * S * T = 1) : T * S = S * T := by
  calc T * S = T * S * (T * S * T) := by rw [h, mul_one]
    _ = (T * S * T) * (S * T) := by simp only [mul_assoc]
    _ = S * T := by rw [h, one_mul]

theorem mul_self_eq_of_mul_mul_eq_one {T U S : RealFourSpace →L[ℝ] RealFourSpace} (hT : T * S * T = 1) (hU : U * S * U = 1) : T * T = U * U := by
  have h1 : S * (U * U) = 1 := by
    rw [← mul_assoc, ← mul_comm_of_mul_mul_eq_one hU, hU]
  have h2 : T * T * S = 1 := by
    rw [mul_assoc, mul_comm_of_mul_mul_eq_one hT, ← mul_assoc, hT]
  calc T * T = T * T * (S * (U * U)) := by rw [h1, mul_one]
    _ = (T * T * S) * (U * U) := by simp only [mul_assoc]
    _ = U * U := by rw [h2, one_mul]

theorem eq_of_mul_self_eq_of_mem_posDefOperators {A B : RealFourSpace →L[ℝ] RealFourSpace} (hA : A ∈ posDefOperators) (hB : B ∈ posDefOperators) (h : A * A = B * B) :
    A = B := by
  set D := A - B with hDdef
  have hD : (D : RealFourSpace →ₗ[ℝ] RealFourSpace).IsSymmetric := fun v w => by
    simp [D, inner_sub_left, inner_sub_right, hA.1 v w, hB.1 v w]
  have hn : Module.finrank ℝ RealFourSpace = 4 := finrank_euclideanSpace_fin
  have hsum : A * A - B * B = A * D + D * B := by
    simp only [D, mul_sub, sub_mul]; abel
  have key : ∀ i, D (hD.eigenvectorBasis hn i) = 0 := by
    intro i
    set b := hD.eigenvectorBasis hn i
    set μ := hD.eigenvalues hn i
    have hev : D b = μ • b := by
      have := hD.apply_eigenvectorBasis hn i
      rw [ContinuousLinearMap.coe_coe] at this
      simpa only [RCLike.ofReal_real_eq_id, id] using this
    have hb0 : b ≠ 0 := (hD.eigenvectorBasis hn).orthonormal.ne_zero i
    have h0 : A (D b) + D (B b) = 0 := by
      have h2 := congrArg (fun X : RealFourSpace →L[ℝ] RealFourSpace => X b) hsum
      simpa [h] using h2.symm
    have h3 : μ * (⟪A b, b⟫ + ⟪B b, b⟫) = 0 := by
      have h4 := congrArg (fun x => ⟪x, b⟫) h0
      simp only [inner_add_left, inner_zero_left] at h4
      have e1 : ⟪A (D b), b⟫ = μ * ⟪A b, b⟫ := by
        rw [hA.1, hev, real_inner_smul_left, real_inner_comm]
      have e2 : ⟪D (B b), b⟫ = μ * ⟪B b, b⟫ := by
        have : ⟪D (B b), b⟫ = ⟪B b, D b⟫ := hD (B b) b
        rw [this, hev, real_inner_smul_right]
      rw [e1, e2] at h4; linarith
    have hpos : 0 < ⟪A b, b⟫ + ⟪B b, b⟫ := add_pos (hA.2 _ hb0) (hB.2 _ hb0)
    have hμ : μ = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · exact h5
      · linarith
    rw [hev, hμ, zero_smul]
  have hD0 : D = 0 := by
    ext1 v
    rw [← (hD.eigenvectorBasis hn).sum_repr v]
    simp [map_sum, key]
  exact sub_eq_zero.1 hD0

end PositiveOperatorInverseSqrt
end MonopoleEquations
