import MonopoleEquations.ConnectionsAndCurvature.SelfDualTensorsAndGaugeFields
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace LeftRightQuaternionMul
open QuaternionStarNorm

abbrev quaternionCoordIsometry : ℍ ≃ₗᵢ[ℝ] RealFourSpace := Quaternion.linearIsometryEquivTuple

theorem leftRightMulCLM_quaternionCoordIsometry (p q x : ℍ) : leftRightMulCLM p q (quaternionCoordIsometry x) = quaternionCoordIsometry (p * x * star q) := by
  ext m
  fin_cases m <;>
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem leftRightMulCLM_apply (p q : ℍ) (v : RealFourSpace) : leftRightMulCLM p q v = quaternionCoordIsometry (p * quaternionCoordIsometry.symm v * star q) := by
  conv_lhs => rw [← quaternionCoordIsometry.apply_symm_apply v]
  exact leftRightMulCLM_quaternionCoordIsometry p q _

theorem leftRightMulCLM_mul (p q p' q' : ℍ) : leftRightMulCLM (p * p') (q * q') = leftRightMulCLM p q * leftRightMulCLM p' q' := by
  ext1 v
  rw [ContinuousLinearMap.mul_apply, leftRightMulCLM_apply, leftRightMulCLM_apply, leftRightMulCLM_apply,
    LinearIsometryEquiv.symm_apply_apply, star_mul]
  simp only [mul_assoc]

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := by
  ext1 v; rw [leftRightMulCLM_apply, star_one, mul_one, one_mul, LinearIsometryEquiv.apply_symm_apply]; rfl

theorem norm_leftRightMulCLM_apply {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : RealFourSpace) : ‖leftRightMulCLM p q v‖ = ‖v‖ := by
  rw [leftRightMulCLM_apply, LinearIsometryEquiv.norm_map, norm_mul, norm_mul, norm_star, hp, hq,
    LinearIsometryEquiv.norm_map, one_mul, mul_one]

theorem eq_one_or_eq_neg_one_of_forall_mul_comm {p : ℍ} (hp : ‖p‖ = 1) (hc : ∀ x, p * x = x * p) : p = 1 ∨ p = -1 := by
  have a := hc (quaternionMk 0 1 0 0)
  have b := hc (quaternionMk 0 0 1 0)
  have e1 := congrArg (fun z : ℍ => z.imJ) a
  have e2 := congrArg (fun z : ℍ => z.imK) a
  have e3 := congrArg (fun z : ℍ => z.imK) b
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK] at e1 e2 e3
  have hI : p.imI = 0 := by linarith
  have hJ : p.imJ = 0 := by linarith
  have hK : p.imK = 0 := by linarith
  have hn := quaternion_norm_sq_eq_coords p
  rw [hp, hI, hJ, hK] at hn
  have h2 : (p.re - 1) * (p.re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h | h
  · left; ext <;> simp [hI, hJ, hK] <;> linarith
  · right; ext <;> simp [hI, hJ, hK] <;> linarith

theorem eq_one_or_eq_neg_one_of_leftRightMulCLM_eq_one {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : leftRightMulCLM p q = 1) :
    (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1) := by
  have h1 : ∀ x, p * x * star q = x := fun x => by
    have := congrArg (fun O : RealFourSpace →L[ℝ] RealFourSpace => quaternionCoordIsometry.symm (O (quaternionCoordIsometry x))) h
    simpa only [leftRightMulCLM_apply, LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.one_apply] using this
  have hpq : p = q := by
    have e1 := h1 1
    rw [mul_one] at e1
    calc p = p * (star q * q) := by rw [(quaternion_star_mul_self_eq_one_iff_norm q).2 hq, mul_one]
      _ = (p * star q) * q := by rw [mul_assoc]
      _ = q := by rw [e1, one_mul]
  have h1' : ∀ x, p * x * star p = x := fun x => by
    have := h1 x; rwa [← hpq] at this
  have hc : ∀ x, p * x = x * p := fun x => by
    calc p * x = p * x * (star p * p) := by rw [(quaternion_star_mul_self_eq_one_iff_norm p).2 hp, mul_one]
      _ = (p * x * star p) * p := by simp only [mul_assoc]
      _ = x * p := by rw [h1']
  rcases eq_one_or_eq_neg_one_of_forall_mul_comm hp hc with h | h
  · exact Or.inl ⟨h, hpq ▸ h⟩
  · exact Or.inr ⟨h, hpq ▸ h⟩

end LeftRightQuaternionMul
end MonopoleEquations
