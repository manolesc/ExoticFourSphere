import MonopoleEquations.ProductDecompositionDegree.ProductOperatorIndexCalculus
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionIndex
open ContinuousLinearMap

theorem realCoordinateSpace_zero_eq_zero (v : RealCoordinateSpace 0) : v = 0 := by ext i; exact i.elim0

theorem realCoordinateSpace_one_eq_smul_unitVector (v : RealCoordinateSpace 1) : v = (v 0) • unitVector := by
  ext i; fin_cases i; simp [unitVector]

section
variable {X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys]
  [CompleteSpace Xb] [CompleteSpace Yb] [CompleteSpace Lb] [CompleteSpace Lb']
  (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys)

theorem augmentedFormOperator_apply (b : Xb) (r : ℝ) : D.augmentedFormOperator (b, r) = (D.circleSelfDualDiff b, D.codifferential b + r • D.volumeForm) := by
  simp [LinearPairingData.augmentedFormOperator]

theorem augmentedSecondOrderOperator_apply (f : Lb) : D.augmentedSecondOrderOperator f = D.codifferential (D.functionDifferential f) + (D.circlePairing D.volumeForm f) • D.volumeForm := by
  simp [LinearPairingData.augmentedSecondOrderOperator]

theorem circlePairing_codifferential_constOne_eq_zero (hD : D.IsAdmissible) (b : Xb) : D.circlePairing (D.codifferential b) D.constOne = 0 := by
  rw [hD.pairing_codifferential_eq_inner, hD.ker_functionDifferential_eq_span_constOne.1, map_zero]

theorem augmentedFormOperator_injective (hD : D.IsAdmissible) : Function.Injective D.augmentedFormOperator := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨b, r⟩ h
  rw [augmentedFormOperator_apply, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : D.circlePairing (D.codifferential b + r • D.volumeForm) D.constOne = 0 := by rw [h2]; simp
  rw [map_add, map_smul, add_apply, smul_apply, circlePairing_codifferential_constOne_eq_zero D hD, zero_add, smul_eq_mul] at h3
  have hr : r = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd h hD.pairing_volumeForm_constOne_pos.ne'
  subst hr
  rw [zero_smul, add_zero] at h2
  rw [hD.eq_zero_of_circleSelfDualDiff_of_codifferential b h1 h2]; rfl

theorem circleInner_self_nonneg (hD : D.IsAdmissible) (v : Xb) : 0 ≤ D.circleInner v v := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (hD.inner_pos_of_ne_zero.2.2 v hv).le

theorem augmentedSecondOrderOperator_injective (hD : D.IsAdmissible) : Function.Injective D.augmentedSecondOrderOperator := by
  rw [injective_iff_map_eq_zero]
  intro f h
  have h3 : D.circlePairing (D.augmentedSecondOrderOperator f) f = 0 := by rw [h]; simp
  rw [augmentedSecondOrderOperator_apply, map_add, map_smul, add_apply, smul_apply, hD.pairing_codifferential_eq_inner, smul_eq_mul] at h3
  have hn := circleInner_self_nonneg D hD (D.functionDifferential f)
  have hd : D.functionDifferential f = 0 := by
    by_contra hne
    have := hD.inner_pos_of_ne_zero.2.2 _ hne
    nlinarith [sq_nonneg (D.circlePairing D.volumeForm f)]
  have hp : D.circlePairing D.volumeForm f = 0 := by
    rw [hd, map_zero] at h3; nlinarith [sq_nonneg (D.circlePairing D.volumeForm f)]
  obtain ⟨c, rfl⟩ := hD.ker_functionDifferential_eq_span_constOne.2 f hd
  rw [map_smul, smul_eq_mul] at hp
  have hc : c = 0 := by
    rcases mul_eq_zero.1 hp with h | h
    · exact h
    · exact absurd h hD.pairing_volumeForm_constOne_pos.ne'
  rw [hc, zero_smul]

theorem augmentedFormOperator_isInvertible [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (hD : D.IsAdmissible)
    (hB : IsFiniteIndex (D.circleSelfDualDiff.prod D.codifferential)) (hi : index (D.circleSelfDualDiff.prod D.codifferential) = -1) : D.augmentedFormOperator.IsInvertible := by
  set B := D.circleSelfDualDiff.prod D.codifferential with hBdef
  let Q : (Xb × ℝ) →L[ℝ] (Xb × RealCoordinateSpace 1) := (fst ℝ Xb ℝ).prod ((snd ℝ Xb ℝ).smulRight unitVector)
  let P : ((Yb × Lb') × RealCoordinateSpace 0) →L[ℝ] (Yb × Lb') := fst ℝ _ _
  have hQ : Q.IsInvertible := by
    refine isInvertible_of_bijective Q ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨b, r⟩ h
      simp only [Q, prod_apply, coe_fst', coe_snd',
        smulRight_apply, Prod.mk_eq_zero] at h
      have h2 := congrArg (fun v : RealCoordinateSpace 1 => v 0) h.2
      simp [unitVector] at h2
      rw [h.1, h2]; rfl
    · rintro ⟨b, v⟩
      refine ⟨(b, v 0), ?_⟩
      simp only [Q, prod_apply, coe_fst', coe_snd', smulRight_apply]
      rw [← realCoordinateSpace_one_eq_smul_unitVector]
  have hP : P.IsInvertible := by
    refine isInvertible_of_bijective P ⟨?_, ?_⟩
    · rintro ⟨a, v⟩ ⟨a', v'⟩ h
      simp only [P, coe_fst'] at h
      rw [h, realCoordinateSpace_zero_eq_zero v, realCoordinateSpace_zero_eq_zero v']
    · intro w; exact ⟨(w, 0), rfl⟩
  have hst := isFiniteIndex_stabilization_and_index_eq hB 1 0
  have h1 := isFiniteIndex_and_index_comp_isInvertible_eq P Q hst.1 hP hQ
  have e1' : P ∘L stabilization B 1 0 ∘L Q = B ∘L fst ℝ Xb ℝ := by
    ext <;> simp [P, Q, stabilization]
  rw [e1'] at h1
  let K : (Xb × ℝ) →L[ℝ] (Yb × Lb') :=
    (inr ℝ Yb Lb' ∘L (ContinuousLinearMap.id ℝ ℝ).smulRight D.volumeForm) ∘L snd ℝ Xb ℝ
  have hK : IsFiniteRankLimit K := isFiniteRankLimit_comp_clm _ (isFiniteRankLimit_of_finiteDimensional _ (Or.inl inferInstance))
  have e2 : D.augmentedFormOperator = B ∘L fst ℝ Xb ℝ + K := by
    ext <;> simp [LinearPairingData.augmentedFormOperator, K, hBdef]
  have h2 := isFiniteIndex_add_and_index_add_eq h1.1 hK
  rw [← e2] at h2
  refine isInvertible_of_index_eq_zero_of_injective h2.1 ?_ (augmentedFormOperator_injective D hD)
  rw [h2.2, h1.2, hst.2, hi]; norm_num

theorem augmentedSecondOrderOperator_isInvertible [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (hD : D.IsAdmissible)
    (hB : IsFiniteIndex (D.codifferential ∘L D.functionDifferential)) (hi : index (D.codifferential ∘L D.functionDifferential) = 0) : D.augmentedSecondOrderOperator.IsInvertible := by
  let K : Lb →L[ℝ] Lb' := ((ContinuousLinearMap.id ℝ ℝ).smulRight D.volumeForm) ∘L D.circlePairing D.volumeForm
  have hK : IsFiniteRankLimit K := isFiniteRankLimit_comp_clm _ (isFiniteRankLimit_of_finiteDimensional _ (Or.inl inferInstance))
  have e : D.augmentedSecondOrderOperator = D.codifferential ∘L D.functionDifferential + K := by ext f; simp [LinearPairingData.augmentedSecondOrderOperator, K]
  have h := isFiniteIndex_add_and_index_add_eq hB hK
  rw [← e] at h
  exact isInvertible_of_index_eq_zero_of_injective h.1 (h.2.trans hi) (augmentedSecondOrderOperator_injective D hD)

theorem exists_gaugeFixingProjection (hD : D.IsAdmissible) (hL : D.augmentedSecondOrderOperator.IsInvertible) :
    ∃ χ : Xb →L[ℝ] Lb, (∀ b, D.codifferential (b - D.functionDifferential (χ b)) = 0) ∧ ∀ b, D.circleSelfDualDiff b = 0 → b = D.functionDifferential (χ b) := by
  have key : ∀ b, D.codifferential (b - D.functionDifferential ((D.augmentedSecondOrderOperator.inverse ∘L D.codifferential) b)) = 0 := by
    intro b
    set f := D.augmentedSecondOrderOperator.inverse (D.codifferential b)
    have hf : D.augmentedSecondOrderOperator f = D.codifferential b := apply_inverse_apply hL _
    rw [augmentedSecondOrderOperator_apply] at hf
    have h3 : D.circlePairing (D.codifferential (D.functionDifferential f) + (D.circlePairing D.volumeForm f) • D.volumeForm) D.constOne = 0 := by
      rw [hf]; exact circlePairing_codifferential_constOne_eq_zero D hD b
    rw [map_add, map_smul, add_apply, smul_apply, circlePairing_codifferential_constOne_eq_zero D hD, zero_add, smul_eq_mul] at h3
    have hp : D.circlePairing D.volumeForm f = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h hD.pairing_volumeForm_constOne_pos.ne'
    rw [hp, zero_smul, add_zero] at hf
    simp only [comp_apply, map_sub]
    rw [hf, sub_self]
  refine ⟨D.augmentedSecondOrderOperator.inverse ∘L D.codifferential, key, fun b hb => ?_⟩
  have h1 : D.circleSelfDualDiff (b - D.functionDifferential ((D.augmentedSecondOrderOperator.inverse ∘L D.codifferential) b)) = 0 := by
    rw [map_sub, hb, zero_sub, neg_eq_zero]
    have := congrArg (fun T => T ((D.augmentedSecondOrderOperator.inverse ∘L D.codifferential) b)) hD.plusDifferential_comp_functionDifferential
    simpa using this
  exact (sub_eq_zero.1 (hD.eq_zero_of_circleSelfDualDiff_of_codifferential _ h1 (key b)))

end
end ProductDecompositionIndex
end MonopoleEquations
