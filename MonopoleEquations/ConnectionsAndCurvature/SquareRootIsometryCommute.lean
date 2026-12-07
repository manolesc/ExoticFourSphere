import MonopoleEquations.ConnectionsAndCurvature.PositiveOperatorSquareRoot
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace PositiveOperatorSqrt

theorem mul_posSqrt_eq_posSqrt_mul_of_isometry {S S' O : ContinuousEndomorphism} (hS : S ∈ posDefOperators) (hS' : S' ∈ posDefOperators) (hO : O * S = S' * O)
    (hn : ∀ v, ‖O v‖ = ‖v‖) : O * posSqrt S = posSqrt S' * O := by
  let Oi : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := ⟨O.toLinearMap, hn⟩
  let Oe : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace := Oi.toLinearIsometryEquiv rfl
  have hOe : ∀ v, Oe v = O v := fun v => rfl
  let P : ContinuousEndomorphism := Oe.symm.toLinearIsometry.toContinuousLinearMap
  have hP : ∀ v, P v = Oe.symm v := fun v => rfl
  have hOP : ∀ v, O (P v) = v := fun v => by rw [hP, ← hOe]; exact Oe.apply_symm_apply v
  have hPO : ∀ v, P (O v) = v := fun v => by rw [hP, ← hOe]; exact Oe.symm_apply_apply v
  have hin : ∀ v w, ⟪O v, O w⟫ = ⟪v, w⟫ := fun v w => by
    rw [← hOe, ← hOe]; exact Oe.inner_map_map v w
  obtain ⟨hh, e⟩ := posSqrt_mem_and_mul_self_eq hS
  let k : ContinuousEndomorphism := O * posSqrt S * P
  have hk : ∀ v, k v = O (posSqrt S (P v)) := fun v => rfl
  have hkm : k ∈ posDefOperators := by
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · rw [hk, hk]
      have t1 := hin (posSqrt S (P v)) (P w)
      have t2 := hin (P v) (posSqrt S (P w))
      rw [hOP] at t1 t2
      rw [t1, t2]
      exact hh.1 _ _
    · have hne : P v ≠ 0 := fun h0 => hv (by rw [← hOP v, h0, map_zero])
      have := hh.2 (P v) hne
      rw [← hin, hOP] at this
      rw [hk]
      exact this
  have hkk : k * k = S' := by
    refine ContinuousLinearMap.ext fun v => ?_
    show O (posSqrt S (P (O (posSqrt S (P v))))) = S' v
    rw [hPO, ← ContinuousLinearMap.mul_apply (posSqrt S) (posSqrt S), e]
    have := congrArg (fun T : ContinuousEndomorphism => T (P v)) hO
    simp only [ContinuousLinearMap.mul_apply, hOP] at this
    exact this
  rw [posSqrt_eq_of_mul_self_eq hS' hkm hkk]
  refine ContinuousLinearMap.ext fun v => ?_
  show O (posSqrt S v) = O (posSqrt S (P (O v)))
  rw [hPO]

theorem mul_invPosSqrt_eq_invPosSqrt_mul_of_isometry {S S' O : ContinuousEndomorphism} (hS : S ∈ posDefOperators) (hS' : S' ∈ posDefOperators) (hO : O * S = S' * O)
    (hn : ∀ v, ‖O v‖ = ‖v‖) : O * invPosSqrt S = invPosSqrt S' * O := by
  have e := mul_posSqrt_eq_posSqrt_mul_of_isometry hS hS' hO hn
  have hu := isUnit_of_mem_posDefOperators (posSqrt_mem_and_mul_self_eq hS).1
  have hu' := isUnit_of_mem_posDefOperators (posSqrt_mem_and_mul_self_eq hS').1
  unfold invPosSqrt
  calc O * Ring.inverse (posSqrt S)
      = Ring.inverse (posSqrt S') * (posSqrt S' * O) * Ring.inverse (posSqrt S) := by
        rw [← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hu', one_mul]
    _ = Ring.inverse (posSqrt S') * O := by
        rw [← e, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

end PositiveOperatorSqrt
end MonopoleEquations
