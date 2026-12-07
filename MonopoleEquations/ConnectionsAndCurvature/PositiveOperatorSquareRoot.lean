import MonopoleEquations.ConnectionsAndCurvature.PositiveDefiniteOperators
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace PositiveOperatorSqrt

theorem exists_mem_posDefOperators_mul_self_eq {S : ContinuousEndomorphism} (hS : S ∈ posDefOperators) : ∃ h ∈ posDefOperators, h * h = S := by
  obtain ⟨b, μ, hb⟩ := exists_orthonormalBasis_eigenvectors S hS.1
  have hμ := eigenvalue_pos_of_mem_posDefOperators hS hb
  let h : ContinuousEndomorphism := ∑ i, Real.sqrt (μ i) • (innerSL ℝ (b i)).smulRight (b i)
  have happ : ∀ v, h v = ∑ i, (Real.sqrt (μ i) * ⟪b i, v⟫) • b i := by
    intro v
    simp [h, ContinuousLinearMap.sum_apply, smul_smul]
  have hbj : ∀ j, h (b j) = Real.sqrt (μ j) • b j := by
    intro j
    rw [happ]
    simp [orthonormal_iff_ite.1 b.orthonormal]
  refine ⟨h, ⟨fun v w => ?_, fun v hv => ?_⟩, ?_⟩
  · simp only [happ, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm v (b i)]
    ring
  · simp only [happ, sum_inner, real_inner_smul_left]
    have hex : ∃ i, ⟪b i, v⟫ ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hv
      rw [← b.sum_repr' v]
      simp [hc]
    obtain ⟨i, hi⟩ := hex
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [real_inner_comm, mul_assoc]
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
    · rw [real_inner_comm, mul_assoc]
      exact mul_pos (Real.sqrt_pos.2 (hμ i)) (mul_self_pos.2 (by rw [real_inner_comm]; exact hi))
  · refine ext_orthonormalBasis b fun j => ?_
    rw [ContinuousLinearMap.mul_apply, hbj, map_smul, hbj, smul_smul,
      Real.mul_self_sqrt (hμ j).le, hb]

open Classical in
def posSqrt (S : ContinuousEndomorphism) : ContinuousEndomorphism := if hS : S ∈ posDefOperators then Classical.choose (exists_mem_posDefOperators_mul_self_eq hS) else 1

theorem posSqrt_mem_and_mul_self_eq {S : ContinuousEndomorphism} (hS : S ∈ posDefOperators) : posSqrt S ∈ posDefOperators ∧ posSqrt S * posSqrt S = S := by
  rw [posSqrt, dif_pos hS]
  exact Classical.choose_spec (exists_mem_posDefOperators_mul_self_eq hS)

theorem posSqrt_eq_of_mul_self_eq {S h : ContinuousEndomorphism} (hS : S ∈ posDefOperators) (hh : h ∈ posDefOperators) (e : h * h = S) : posSqrt S = h :=
  eq_of_mul_self_eq_mul_self (posSqrt_mem_and_mul_self_eq hS).1 hh ((posSqrt_mem_and_mul_self_eq hS).2.trans e.symm)

def invPosSqrt (S : ContinuousEndomorphism) : ContinuousEndomorphism := Ring.inverse (posSqrt S)

theorem one_mem_posDefOperators : (1 : ContinuousEndomorphism) ∈ posDefOperators :=
  ⟨fun v w => rfl, fun v hv => by
    simp only [ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hv) 2⟩

theorem inverse_mem_posDefOperators {h : ContinuousEndomorphism} (hh : h ∈ posDefOperators) : Ring.inverse h ∈ posDefOperators := by
  have hu := isUnit_of_mem_posDefOperators hh
  have hg : ∀ w, h (Ring.inverse h w) = w := fun w => by
    rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel h hu]; rfl
  have hsym : ∀ v w, ⟪Ring.inverse h v, w⟫ = ⟪v, Ring.inverse h w⟫ := fun v w => by
    conv_lhs => rw [← hg w, ← hh.1]
    rw [hg]
  refine ⟨hsym, fun v hv => ?_⟩
  have hne : Ring.inverse h v ≠ 0 := fun h0 => hv (by rw [← hg v, h0, map_zero])
  have := hh.2 _ hne
  rw [hg] at this
  rwa [real_inner_comm] at this

theorem invPosSqrt_mem_posDefOperators {S : ContinuousEndomorphism} (hS : S ∈ posDefOperators) : invPosSqrt S ∈ posDefOperators := inverse_mem_posDefOperators (posSqrt_mem_and_mul_self_eq hS).1

theorem invPosSqrt_mul_mul_invPosSqrt {S : ContinuousEndomorphism} (hS : S ∈ posDefOperators) : invPosSqrt S * S * invPosSqrt S = 1 := by
  obtain ⟨hh, e⟩ := posSqrt_mem_and_mul_self_eq hS
  have hu := isUnit_of_mem_posDefOperators hh
  show Ring.inverse (posSqrt S) * S * Ring.inverse (posSqrt S) = 1
  generalize posSqrt S = r at hh e hu ⊢
  rw [← e, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul, Ring.mul_inverse_cancel _ hu]

theorem isUnit_invPosSqrt {S : ContinuousEndomorphism} (hS : S ∈ posDefOperators) : IsUnit (invPosSqrt S) :=
  isUnit_of_mem_posDefOperators (invPosSqrt_mem_posDefOperators hS)

theorem invPosSqrt_isInvertible {S : ContinuousEndomorphism} (hS : S ∈ posDefOperators) : (invPosSqrt S).IsInvertible := by
  obtain ⟨u, hu⟩ := isUnit_invPosSqrt hS
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ RealFourSpace u, ?_⟩
  ext v
  simp [ContinuousLinearEquiv.unitsEquiv_apply, hu]

theorem invPosSqrt_one : invPosSqrt 1 = 1 := by
  rw [invPosSqrt, posSqrt_eq_of_mul_self_eq one_mem_posDefOperators one_mem_posDefOperators (one_mul 1), Ring.inverse_one]

end PositiveOperatorSqrt
end MonopoleEquations
