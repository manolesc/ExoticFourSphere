import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace PassiveBlockInvertibility

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem isInvertible_of_bijective (T : E →L[ℝ] F) (h : Function.Bijective T) : T.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2),
   ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

theorem bijective_of_isInvertible {T : E →L[ℝ] F} (h : T.IsInvertible) : Function.Bijective T := by
  obtain ⟨e, rfl⟩ := h; exact e.bijective

theorem apply_inverse_apply {T : E →L[ℝ] F} (h : T.IsInvertible) (y : F) : T (T.inverse y) = y := by
  obtain ⟨e, rfl⟩ := h; rw [ContinuousLinearMap.inverse_equiv]; exact e.apply_symm_apply y

theorem isInvertible_inverse {T : E →L[ℝ] F} (h : T.IsInvertible) : T.inverse.IsInvertible := by
  obtain ⟨e, rfl⟩ := h; rw [ContinuousLinearMap.inverse_equiv]; exact ⟨e.symm, rfl⟩

theorem isFiniteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  unfold IsFiniteRank
  have : (0 : E →L[ℝ] F).range = ⊥ := by ext y; simp
  rw [this]; infer_instance

theorem exists_smul_unitVector_eq (v : RealCoordinateSpace 1) : ∃ w : ℝ, w • unitVector = v := by
  refine ⟨v 0, ?_⟩
  ext i; fin_cases i; simp [unitVector]

theorem eq_zero_of_smul_unitVector_eq_zero (w : ℝ) (h : w • unitVector = 0) : w = 0 := by
  have := congrArg (fun v : RealCoordinateSpace 1 => v 0) h
  simpa [unitVector] using this
end

section
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys : Type}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁']
  [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb']
  [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys]
  (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys)

def operatorWithPairings (Λ : Xs →L[ℝ] Ys) (φ : Xs) : Xs →L[ℝ] Ys × ℝ × ℝ := Λ.prod ((D.spinorInner φ).prod (D.spinorInner (D.complexStructure φ)))

def augmentedDifferentialMap : (Xb × Ys × ℝ × ℝ) →L[ℝ] (Yb × Ys × RealCoordinateSpace 1 × Lb') :=
  (D.circleSelfDualDiff ∘L ContinuousLinearMap.fst ℝ Xb (Ys × ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ Ys (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ Xb (Ys × ℝ × ℝ)).prod
      (((-(ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ Ys (ℝ × ℝ) ∘L
          ContinuousLinearMap.snd ℝ Xb (Ys × ℝ × ℝ))).smulRight unitVector).prod
        (D.codifferential ∘L ContinuousLinearMap.fst ℝ Xb (Ys × ℝ × ℝ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ Ys (ℝ × ℝ) ∘L
            ContinuousLinearMap.snd ℝ Xb (Ys × ℝ × ℝ)).smulRight D.volumeForm)))

def passiveBlock (Λ : Xs →L[ℝ] Ys) (φ : Xs) : (Xb × Xs) →L[ℝ] (Yb × Ys × RealCoordinateSpace 1 × Lb') :=
  augmentedDifferentialMap D ∘L (ContinuousLinearMap.id ℝ Xb).prodMap (operatorWithPairings D Λ φ)

theorem operatorWithPairings_apply (Λ : Xs →L[ℝ] Ys) (φ x : Xs) : operatorWithPairings D Λ φ x = (Λ x, D.spinorInner φ x, D.spinorInner (D.complexStructure φ) x) := rfl
theorem augmentedDifferentialMap_apply (b : Xb) (p : Ys) (w₁ w₂ : ℝ) :
    augmentedDifferentialMap D (b, p, w₁, w₂) = (D.circleSelfDualDiff b, p, (-w₁) • unitVector, D.codifferential b + w₂ • D.volumeForm) := rfl
theorem passiveBlock_apply (Λ : Xs →L[ℝ] Ys) (φ : Xs) (b : Xb) (x : Xs) :
    passiveBlock D Λ φ (b, x) = augmentedDifferentialMap D (b, operatorWithPairings D Λ φ x) := rfl

theorem complexStructure_complexStructure (hD : D.IsAdmissible) (x : Xs) : D.complexStructure (D.complexStructure x) = -x := by
  have := congrArg (fun T : Xs →L[ℝ] Xs => T x) hD.complexStructure_sq_eq_neg_one.1; simpa using this

theorem spinorInner_complexStructure_self (hD : D.IsAdmissible) (φ : Xs) : D.spinorInner φ (D.complexStructure φ) = 0 := by
  have h1 := hD.spinorInner_complexStructure φ (D.complexStructure φ)
  rw [complexStructure_complexStructure D hD, map_neg, hD.spinorInner_symm (D.complexStructure φ) φ] at h1
  linarith

theorem bijective_operatorWithPairings (hD : D.IsAdmissible) {Λ : Xs →L[ℝ] Ys} {φ : Xs} (hl : D.IsComplexLineKernel Λ φ) :
    Function.Bijective (operatorWithPairings D Λ φ) := by
  have hJ0 := spinorInner_complexStructure_self D hD φ
  have hJ0' : D.spinorInner (D.complexStructure φ) φ = 0 := by rw [hD.spinorInner_symm]; exact hJ0
  have hc : 0 < D.spinorInner φ φ := hD.inner_pos_of_ne_zero.1 φ hl.ne_zero
  have hcJ : D.spinorInner (D.complexStructure φ) (D.complexStructure φ) = D.spinorInner φ φ := hD.spinorInner_complexStructure φ φ
  have hΛφ : Λ φ = 0 := (hl.apply_eq_zero_iff φ).2 ⟨1, 0, by simp⟩
  have hΛJφ : Λ (D.complexStructure φ) = 0 := (hl.apply_eq_zero_iff _).2 ⟨0, 1, by simp⟩
  refine ⟨(injective_iff_map_eq_zero (operatorWithPairings D Λ φ)).mpr fun x hx => ?_, fun ⟨y, s, t⟩ => ?_⟩
  · rw [operatorWithPairings_apply] at hx
    simp only [Prod.mk_eq_zero] at hx
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨a, b, rfl⟩ := (hl.apply_eq_zero_iff _).1 hx1
    simp only [map_add, map_smul, smul_eq_mul, hJ0, hJ0', hcJ, mul_zero, add_zero, zero_add] at hx2 hx3
    have ha : a = 0 := (mul_eq_zero.1 hx2).resolve_right hc.ne'
    have hb : b = 0 := (mul_eq_zero.1 hx3).resolve_right hc.ne'
    simp [ha, hb]
  · obtain ⟨x₀, hx₀⟩ := hl.surjective y
    set x := x₀ + ((s - D.spinorInner φ x₀) / D.spinorInner φ φ) • φ + ((t - D.spinorInner (D.complexStructure φ) x₀) / D.spinorInner φ φ) • D.complexStructure φ with hx
    have e1 : Λ x = y := by simp [hx, map_add, map_smul, hx₀, hΛφ, hΛJφ]
    have e2 : D.spinorInner φ x = s := by
      simp only [hx, map_add, map_smul, smul_eq_mul, hJ0, mul_zero, add_zero]
      field_simp; ring
    have e3 : D.spinorInner (D.complexStructure φ) x = t := by
      simp only [hx, map_add, map_smul, smul_eq_mul, hJ0', hcJ, mul_zero, add_zero]
      field_simp; ring
    exact ⟨x, by rw [operatorWithPairings_apply, e1, e2, e3]⟩

theorem bijective_augmentedDifferentialMap (hI : D.IsNondegenerate) : Function.Bijective (augmentedDifferentialMap D) := by
  obtain ⟨e, he⟩ := hI.1
  have hΨ : Function.Bijective D.augmentedFormOperator := he ▸ e.bijective
  have hΨa : ∀ b r, D.augmentedFormOperator (b, r) = (D.circleSelfDualDiff b, D.codifferential b + r • D.volumeForm) := fun _ _ => rfl
  refine ⟨(injective_iff_map_eq_zero (augmentedDifferentialMap D)).mpr fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨b, p, w₁, w₂⟩ := v
    rw [augmentedDifferentialMap_apply] at hv
    simp only [Prod.mk_eq_zero] at hv
    obtain ⟨h1, h2, h3, h4⟩ := hv
    have hw₁ : w₁ = 0 := by have := eq_zero_of_smul_unitVector_eq_zero _ h3; linarith
    have hb : D.augmentedFormOperator (b, w₂) = D.augmentedFormOperator 0 := by rw [hΨa, map_zero, h1, h4]; rfl
    have := hΨ.1 hb
    simp only [Prod.mk_eq_zero] at this
    simp [h2, hw₁, this.1, this.2]
  · obtain ⟨y, q, v, l⟩ := w
    obtain ⟨⟨b, r⟩, hb⟩ := hΨ.2 (y, l)
    obtain ⟨c, hc⟩ := exists_smul_unitVector_eq v
    refine ⟨(b, q, -c, r), ?_⟩
    rw [augmentedDifferentialMap_apply, neg_neg, hc]
    rw [hΨa] at hb
    simp only [Prod.mk.injEq] at hb
    rw [hb.1, hb.2]

theorem isInvertible_passiveBlock (hD : D.IsAdmissible) (hI : D.IsNondegenerate) {Λ : Xs →L[ℝ] Ys} {φ : Xs} (hl : D.IsComplexLineKernel Λ φ) :
    (passiveBlock D Λ φ).IsInvertible := by
  apply isInvertible_of_bijective
  have h1 := bijective_operatorWithPairings D hD hl
  have h2 := bijective_augmentedDifferentialMap D hI
  refine ⟨fun u v h => ?_, fun w => ?_⟩
  · obtain ⟨b, x⟩ := u; obtain ⟨b', x'⟩ := v
    rw [passiveBlock_apply, passiveBlock_apply] at h
    have := h2.1 h
    simp only [Prod.mk.injEq] at this
    rw [this.1, h1.1 this.2]
  · obtain ⟨⟨b, y⟩, hb⟩ := h2.2 w
    obtain ⟨x, hx⟩ := h1.2 y
    exact ⟨(b, x), by rw [passiveBlock_apply, hx, hb]⟩

theorem operatorWithPairings_complexStructure (hD : D.IsAdmissible) {Λ : Xs →L[ℝ] Ys} {φ : Xs} (hl : D.IsComplexLineKernel Λ φ) (x : Xs) :
    operatorWithPairings D Λ φ (D.complexStructure x) = (D.targetComplexStructure (operatorWithPairings D Λ φ x).1, -(operatorWithPairings D Λ φ x).2.2, (operatorWithPairings D Λ φ x).2.1) := by
  have hc := congrArg (fun T : Xs →L[ℝ] Ys => T x) hl.comp_complexStructure
  simp only [ContinuousLinearMap.comp_apply] at hc
  have h2 := hD.spinorInner_complexStructure φ (D.complexStructure x)
  rw [complexStructure_complexStructure D hD, map_neg] at h2
  rw [operatorWithPairings_apply, operatorWithPairings_apply, hc, hD.spinorInner_complexStructure φ x, ← h2]
end
end PassiveBlockInvertibility
end MonopoleEquations
