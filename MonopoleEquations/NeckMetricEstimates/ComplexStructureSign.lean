import MonopoleEquations.NeckMetricEstimates.ComplexStructureNormalizer
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ComplexStructureNormalizer
open LeftRightQuaternionMul QuaternionStarNorm

def complexPairLinearEquiv : (ℂ × ℂ) ≃ₗ[ℝ] RealFourSpace where
  toFun := complexPairToRealFourSpace
  invFun := realFourSpaceToComplexPair
  map_add' z w := by ext m; fin_cases m <;> simp [complexPairToRealFourSpace]
  map_smul' c z := by ext m; fin_cases m <;> simp [complexPairToRealFourSpace]
  left_inv z := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]
  right_inv v := by ext m; fin_cases m <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]

theorem exists_continuousLinearEquiv_complexPair : ∃ L : (ℂ × ℂ) ≃L[ℝ] RealFourSpace, (L : ℂ × ℂ → RealFourSpace) = complexPairToRealFourSpace ∧ (L.symm : RealFourSpace → ℂ × ℂ) = realFourSpaceToComplexPair :=
  ⟨complexPairLinearEquiv.toContinuousLinearEquiv, rfl, rfl⟩

theorem isOrientedOrthogonalNormalizingIf_one (p : Prop) : IsOrientedOrthogonalNormalizingIf 1 p :=
  ⟨fun v => rfl, by simp [ContinuousLinearMap.det], fun _ => Or.inl fun v => rfl⟩

theorem isOrientedOrthogonalNormalizingIf_comp {O O' : RealFourSpace →L[ℝ] RealFourSpace} {p : Prop} (h : IsOrientedOrthogonalNormalizingIf O p) (h' : IsOrientedOrthogonalNormalizingIf O' p) : IsOrientedOrthogonalNormalizingIf (O ∘L O') p := by
  refine ⟨fun v => by simp [h.1, h'.1], ?_, fun hp => ?_⟩
  · show 0 < LinearMap.det ((O : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (O' : RealFourSpace →ₗ[ℝ] RealFourSpace))
    rw [LinearMap.det_comp]
    exact mul_pos h.2.1 h'.2.1
  · obtain ⟨c, hc, hO⟩ := (normalizesComplexStructure_iff O).1 (h.2.2 hp)
    obtain ⟨c', hc', hO'⟩ := (normalizesComplexStructure_iff O').1 (h'.2.2 hp)
    refine (normalizesComplexStructure_iff _).2 ⟨c * c', ?_, commutesWithComplexStructureUpTo_comp hO hO'⟩
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> norm_num

theorem inj {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) : Function.Injective O := by
  intro x y hxy
  have : ‖O (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
  rw [hO, norm_eq_zero, sub_eq_zero] at this
  exact this

theorem isOrientedOrthogonalNormalizingIf_inverse {O : RealFourSpace →L[ℝ] RealFourSpace} {p : Prop} (h : IsOrientedOrthogonalNormalizingIf O p) : O.IsInvertible ∧ IsOrientedOrthogonalNormalizingIf O.inverse p := by
  have hi : O.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (O : RealFourSpace →ₗ[ℝ] RealFourSpace) (inj h.1)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v => rfl⟩
  refine ⟨hi, ?_⟩
  obtain ⟨e, rfl⟩ := hi
  rw [ContinuousLinearMap.inverse_equiv]
  refine ⟨fun v => ?_, ?_, fun hp => ?_⟩
  · have := h.1 (e.symm v)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at this
    exact this.symm
  · rw [ContinuousLinearEquiv.det_coe_symm]
    exact inv_pos.2 h.2.1
  · obtain ⟨c, hc, hO⟩ := (normalizesComplexStructure_iff _).1 (h.2.2 hp)
    refine (normalizesComplexStructure_iff _).2 ⟨c, hc, fun v => ?_⟩
    have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
    apply e.injective
    have := hO (e.symm v)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at this ⊢
    rw [map_smul, this, smul_smul, hcc, one_smul]

theorem complexStructureSign_eq_one_or_neg_one {O : RealFourSpace →L[ℝ] RealFourSpace} (h : IsOrientedOrthogonalNormalizingIf O True) :
    (complexStructureSign O = 1 ∧ ∀ v, O (complexStructure v) = complexStructure (O v)) ∨ (complexStructureSign O = -1 ∧ ∀ v, O (complexStructure v) = -complexStructure (O v)) := by
  obtain ⟨c, hc, hO⟩ := (normalizesComplexStructure_iff O).1 (h.2.2 trivial)
  rcases hc with rfl | rfl
  · exact Or.inl ⟨complexStructureSign_eq_of_isometry h.1 hO, fun v => by rw [hO, one_smul]⟩
  · exact Or.inr ⟨complexStructureSign_eq_of_isometry h.1 hO, fun v => by rw [hO, neg_one_smul]⟩

theorem complexStructureSign_comp {O O' : RealFourSpace →L[ℝ] RealFourSpace} (h : IsOrientedOrthogonalNormalizingIf O True) (h' : IsOrientedOrthogonalNormalizingIf O' True) :
    complexStructureSign (O ∘L O') = complexStructureSign O * complexStructureSign O' := by
  obtain ⟨c, -, hO⟩ := (normalizesComplexStructure_iff O).1 (h.2.2 trivial)
  obtain ⟨c', -, hO'⟩ := (normalizesComplexStructure_iff O').1 (h'.2.2 trivial)
  rw [complexStructureSign_eq_of_isometry h.1 hO, complexStructureSign_eq_of_isometry h'.1 hO', complexStructureSign_eq_of_isometry (isOrientedOrthogonalNormalizingIf_comp h h').1 (commutesWithComplexStructureUpTo_comp hO hO')]

end ComplexStructureNormalizer
end MonopoleEquations
