import MonopoleEquations.ConnectionsAndCurvature.LeftRightQuaternionMulDeterminant
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace LeftRightQuaternionMul

def IsUnitMulOrConjMul (φ : ℍ → ℍ) : Prop := ∃ p q : ℍ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
  ((∀ x, φ x = p * x * star q) ∨ ∀ x, φ x = p * star x * star q)

theorem reflection_orthogonal_span_eq_neg_mul_star_mul {u : ℍ} (hu : ‖u‖ = 1) (x : ℍ) :
    (ℝ ∙ u)ᗮ.reflection x = -(u * star x * u) := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, two_smul]
  have h := quaternion_norm_sq_eq_coords u
  rw [hu] at h
  ext <;> simp [hu, quaternion_inner_eq_coords, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;>
  first
  | linear_combination (-x.re) * h | linear_combination x.re * h
  | linear_combination (-x.imI) * h | linear_combination x.imI * h
  | linear_combination (-x.imJ) * h | linear_combination x.imJ * h
  | linear_combination (-x.imK) * h | linear_combination x.imK * h

theorem reflection_orthogonal_span_zero (y : ℍ) : (ℝ ∙ (0 : ℍ))ᗮ.reflection y = y := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.bot_orthogonal_eq_top]
  trivial

theorem isUnitMulOrConjMul_reflection_comp {φ : ℍ → ℍ} (hφ : IsUnitMulOrConjMul φ) (v : ℍ) :
    IsUnitMulOrConjMul (fun x => (ℝ ∙ v)ᗮ.reflection (φ x)) := by
  by_cases hv : v = 0
  · subst hv
    simpa only [reflection_orthogonal_span_zero] using hφ
  set u : ℍ := (‖v‖⁻¹ : ℝ) • v with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hs : (ℝ ∙ v) = (ℝ ∙ u) :=
    (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 hv))) v).symm
  have h' : ∀ y, (ℝ ∙ v)ᗮ.reflection y = -(u * star y * u) := fun y => by
    simp only [hs]; exact reflection_orthogonal_span_eq_neg_mul_star_mul hu y
  obtain ⟨p, q, hp, hq, h | h⟩ := hφ
  · refine ⟨-(u * q), star u * p, by rw [norm_neg, norm_mul, hu, hq, one_mul],
      by rw [norm_mul, norm_star, hu, hp, one_mul], Or.inr fun x => ?_⟩
    simp only [h', h, star_mul, star_star, neg_mul, mul_assoc]
  · refine ⟨-(u * q), star u * p, by rw [norm_neg, norm_mul, hu, hq, one_mul],
      by rw [norm_mul, norm_star, hu, hp, one_mul], Or.inl fun x => ?_⟩
    simp only [h', h, star_mul, star_star, neg_mul, mul_assoc]

theorem isUnitMulOrConjMul_prod_reflections (l : List ℍ) :
    IsUnitMulOrConjMul ⇑((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod : ℍ ≃ₗᵢ[ℝ] ℍ) := by
  induction l with
  | nil => exact ⟨1, 1, norm_one, norm_one, Or.inl fun x => by simp⟩
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    exact isUnitMulOrConjMul_reflection_comp ih v

theorem exists_eq_leftRightMulCLM_of_isometry_det_pos (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ v, ‖O v‖ = ‖v‖) (hd : 0 < O.det) :
    ∃ p q : ℍ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ O = leftRightMulCLM p q := by
  let li : ℍ →ₗᵢ[ℝ] ℍ :=
    { toLinearMap := quaternionCoordIsometry.symm.toLinearEquiv.toLinearMap ∘ₗ (O : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ
        quaternionCoordIsometry.toLinearEquiv.toLinearMap
      norm_map' := fun x => by
        show ‖quaternionCoordIsometry.symm (O (quaternionCoordIsometry x))‖ = ‖x‖
        rw [LinearIsometryEquiv.norm_map, hO, LinearIsometryEquiv.norm_map] }
  let φ := li.toLinearIsometryEquiv rfl
  have hφ : ∀ x, φ x = quaternionCoordIsometry.symm (O (quaternionCoordIsometry x)) := fun x => rfl
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  have hg : IsUnitMulOrConjMul ⇑φ := by rw [hl]; exact isUnitMulOrConjMul_prod_reflections l
  obtain ⟨p, q, hp, hq, h | h⟩ := hg
  · refine ⟨p, q, hp, hq, ?_⟩
    ext1 v
    rw [leftRightMulCLM_apply, ← h, hφ]
    simp only [LinearIsometryEquiv.apply_symm_apply]
  · exfalso
    have hO' : O = leftRightMulCLM p q * quaternionConjCLM := by
      ext1 v
      rw [ContinuousLinearMap.mul_apply, quaternionConjCLM_apply, leftRightMulCLM_apply, LinearIsometryEquiv.symm_apply_apply,
        ← h, hφ]
      simp only [LinearIsometryEquiv.apply_symm_apply]
    have hd' : O.det = -1 := by
      rw [hO', ContinuousLinearMap.det, ContinuousLinearMap.coe_mul, map_mul]
      change (leftRightMulCLM p q).det * quaternionConjCLM.det = -1
      rw [det_leftRightMulCLM hp hq, det_quaternionConjCLM]; norm_num
    linarith

end LeftRightQuaternionMul
end MonopoleEquations
