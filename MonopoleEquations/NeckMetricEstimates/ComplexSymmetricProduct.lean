import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDeriv
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ComplexSymmetricProduct

theorem complexStructureCLM_apply (v : RealFourSpace) : complexStructureCLM v = complexStructure v := rfl

theorem complexStructure_complexStructure (v : RealFourSpace) : complexStructure (complexStructure v) = -v := orthogonalComplexStructureFacts_holds.complexStructure_complexStructure v

theorem inner_complexStructure_complexStructure (v w : RealFourSpace) : ⟪complexStructure v, complexStructure w⟫ = ⟪v, w⟫ := by
  let L : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := ⟨complexStructureCLM.toLinearMap, fun x => orthogonalComplexStructureFacts_holds.norm_complexStructure x⟩
  exact L.inner_map_map v w

theorem inner_complexStructure_left (v w : RealFourSpace) : ⟪complexStructure v, w⟫ = -⟪v, complexStructure w⟫ := by
  have h := inner_complexStructure_complexStructure v (complexStructure w)
  rw [complexStructure_complexStructure, inner_neg_right] at h
  linarith

theorem inner_complexSymmProduct_apply (α β : RealFourSpace →L[ℝ] ℝ) (v w : RealFourSpace) : ⟪complexSymmProduct α β v, w⟫ =
    (α v * β w + β v * α w + α (complexStructure v) * β (complexStructure w) + β (complexStructure v) * α (complexStructure w)) / 4 :=
  complexSecondDerivCalculus_holds.inner_complexSymmProduct_apply α β v w

theorem inner_complexSymmProduct_apply_self (α β : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : ⟪complexSymmProduct α β v, v⟫ =
    (α v * β v + α (complexStructure v) * β (complexStructure v)) / 2 := by
  rw [inner_complexSymmProduct_apply]; ring

theorem complexSymmProduct_selfAdjoint_commute_comm (α β : RealFourSpace →L[ℝ] ℝ) : (∀ v w, ⟪complexSymmProduct α β v, w⟫ = ⟪v, complexSymmProduct α β w⟫) ∧
    (∀ v, complexSymmProduct α β (complexStructure v) = complexStructure (complexSymmProduct α β v)) ∧ complexSymmProduct α β = complexSymmProduct β α := by
  refine ⟨fun v w => ?_, fun v => ?_, ?_⟩
  · rw [real_inner_comm (complexSymmProduct α β w) v, inner_complexSymmProduct_apply, inner_complexSymmProduct_apply]; ring
  · refine ext_inner_right ℝ fun w => ?_
    rw [inner_complexStructure_left, inner_complexSymmProduct_apply, inner_complexSymmProduct_apply, complexStructure_complexStructure, complexStructure_complexStructure, map_neg, map_neg, map_neg, map_neg]; ring
  · ext1 v
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_complexSymmProduct_apply, inner_complexSymmProduct_apply]; ring

theorem inner_complexSymmProduct_diag_apply_self (α : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : ⟪complexSymmProduct α α v, v⟫ = (α v ^ 2 + α (complexStructure v) ^ 2) / 2 := by
  rw [inner_complexSymmProduct_apply_self]; ring

theorem inner_complexSymmProduct_sq_le_mul (α β : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) :
    ⟪complexSymmProduct α β v, v⟫ ^ 2 ≤ ⟪complexSymmProduct α α v, v⟫ * ⟪complexSymmProduct β β v, v⟫ := by
  rw [inner_complexSymmProduct_apply_self, inner_complexSymmProduct_apply_self, inner_complexSymmProduct_apply_self]
  nlinarith [sq_nonneg (α v * β (complexStructure v) - α (complexStructure v) * β v)]

theorem inner_complexSymmProduct_diag_eq_norm_sq_div_two (l : RealFourSpace →L[ℝ] ℂ) (α : RealFourSpace →L[ℝ] ℝ) (h : ∀ v, α v = (l v).re)
    (hl : (∀ v, l (complexStructure v) = Complex.I * l v) ∨ ∀ v, l (complexStructure v) = -(Complex.I * l v)) (v : RealFourSpace) :
    ⟪complexSymmProduct α α v, v⟫ = ‖l v‖ ^ 2 / 2 := by
  have hn : ‖l v‖ ^ 2 = (l v).re ^ 2 + (l v).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [inner_complexSymmProduct_diag_apply_self, hn, h, h]
  rcases hl with hl | hl <;> rw [hl v] <;> simp

theorem inner_complexSymmProduct_apply_eq_comp (α β : RealFourSpace →L[ℝ] ℝ) (A : RealFourSpace →L[ℝ] RealFourSpace) (hA : NormalizesComplexStructure A) (v w : RealFourSpace) :
    ⟪complexSymmProduct α β (A v), A w⟫ = ⟪complexSymmProduct (α ∘L A) (β ∘L A) v, w⟫ := by
  rw [inner_complexSymmProduct_apply, inner_complexSymmProduct_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rcases hA with hA | hA <;> rw [hA v, hA w]
  simp only [map_neg]
  ring

theorem inner_complexSymmProduct_le_of_quadratic_le (α β : RealFourSpace →L[ℝ] ℝ) (p q r p' r' : ℝ)
    (h : ∀ s t : ℝ, p' * s ^ 2 + r' * t ^ 2 ≤ p * s ^ 2 + 2 * q * s * t + r * t ^ 2) (v : RealFourSpace) :
    p' * ⟪complexSymmProduct α α v, v⟫ + r' * ⟪complexSymmProduct β β v, v⟫ ≤
      ⟪(p • complexSymmProduct α α + (2 * q) • complexSymmProduct α β + r • complexSymmProduct β β) v, v⟫ := by
  have e : ⟪(p • complexSymmProduct α α + (2 * q) • complexSymmProduct α β + r • complexSymmProduct β β) v, v⟫ =
      p * ⟪complexSymmProduct α α v, v⟫ + 2 * q * ⟪complexSymmProduct α β v, v⟫ + r * ⟪complexSymmProduct β β v, v⟫ := by
    simp only [add_apply, smul_apply, inner_add_left,
      real_inner_smul_left]
  rw [e, inner_complexSymmProduct_apply_self, inner_complexSymmProduct_apply_self, inner_complexSymmProduct_apply_self]
  have h1 := h (α v) (β v)
  have h2 := h (α (complexStructure v)) (β (complexStructure v))
  linarith

end ComplexSymmetricProduct

theorem complexSymmProductProperties_holds : ComplexSymmProductProperties :=
  ⟨ComplexSymmetricProduct.complexSymmProduct_selfAdjoint_commute_comm, ComplexSymmetricProduct.inner_complexSymmProduct_diag_apply_self, ComplexSymmetricProduct.inner_complexSymmProduct_sq_le_mul, ComplexSymmetricProduct.inner_complexSymmProduct_diag_eq_norm_sq_div_two, ComplexSymmetricProduct.inner_complexSymmProduct_apply_eq_comp, ComplexSymmetricProduct.inner_complexSymmProduct_le_of_quadratic_le⟩

instance instFactMixedTermProperties : Fact ComplexSymmProductProperties := ⟨complexSymmProductProperties_holds⟩

end MonopoleEquations
