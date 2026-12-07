import MonopoleEquations.ConnectionsAndCurvature.WedgeProductComplexForms
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WedgePairingCalculus

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem selfDualPart_zero (F : CotangentTensor (CotangentTensor W)) : selfDualComponents W F 0 = F 0 1 + F 2 3 := by simp [selfDualComponents]
theorem selfDualPart_one (F : CotangentTensor (CotangentTensor W)) : selfDualComponents W F 1 = F 0 2 + F 3 1 := by simp [selfDualComponents]
theorem selfDualPart_two (F : CotangentTensor (CotangentTensor W)) : selfDualComponents W F 2 = F 0 3 + F 1 2 := by simp [selfDualComponents]
theorem antiSelfDualPart_zero (F : CotangentTensor (CotangentTensor W)) : antiSelfDualComponents W F 0 = F 0 1 - F 2 3 := by simp [antiSelfDualComponents]
theorem antiSelfDualPart_one (F : CotangentTensor (CotangentTensor W)) : antiSelfDualComponents W F 1 = F 0 2 - F 3 1 := by simp [antiSelfDualComponents]
theorem antiSelfDualPart_two (F : CotangentTensor (CotangentTensor W)) : antiSelfDualComponents W F 2 = F 0 3 - F 1 2 := by simp [antiSelfDualComponents]

theorem selfDualMinusAntiSelfDual_apply (b : CotangentTensor (CotangentTensor W)) : selfDualMinusAntiSelfDual W b = selfDualToTwoTensor W (selfDualComponents W b) - antiSelfDualInclusion W (antiSelfDualComponents W b) := by
  simp [selfDualMinusAntiSelfDual]

theorem inner_selfDualInclusion (hFA : TwoFormDecomposition) (u v : SelfDualTensor W) : ⟪selfDualToTwoTensor W u, selfDualToTwoTensor W v⟫ = ⟪u, v⟫ := by
  have h1 := (hFA.parts_of_inclusions (u + v)).2.2.2.2.1
  have h2 := (hFA.parts_of_inclusions u).2.2.2.2.1
  have h3 := (hFA.parts_of_inclusions v).2.2.2.2.1
  rw [map_add] at h1
  have e1 := norm_add_sq_real (selfDualToTwoTensor W u) (selfDualToTwoTensor W v)
  have e2 := norm_add_sq_real u v
  rw [h1, h2, h3] at e1
  linarith

theorem inner_antiSelfDualInclusion (hFA : TwoFormDecomposition) (u v : SelfDualTensor W) : ⟪antiSelfDualInclusion W u, antiSelfDualInclusion W v⟫ = ⟪u, v⟫ := by
  have h1 := (hFA.parts_of_inclusions (u + v)).2.2.2.2.2.1
  have h2 := (hFA.parts_of_inclusions u).2.2.2.2.2.1
  have h3 := (hFA.parts_of_inclusions v).2.2.2.2.2.1
  rw [map_add] at h1
  have e1 := norm_add_sq_real (antiSelfDualInclusion W u) (antiSelfDualInclusion W v)
  have e2 := norm_add_sq_real u v
  rw [h1, h2, h3] at e1
  linarith

theorem inner_selfDualInclusion_antiSelfDualInclusion (hFA : TwoFormDecomposition) (u v : SelfDualTensor W) : ⟪selfDualToTwoTensor W u, antiSelfDualInclusion W v⟫ = 0 := by
  set F := selfDualToTwoTensor W u + antiSelfDualInclusion W v with hF
  have hs : ∀ i j, F j i = -F i j := by
    intro i j
    simp only [hF, PiLp.add_apply, (hFA.parts_of_inclusions u).2.2.2.2.2.2.1 i j, (hFA.parts_of_inclusions v).2.2.2.2.2.2.2 i j,
      neg_add]
  have hn := (hFA.eq_selfDual_add_antiSelfDual_of_skew F hs).2.1
  have hP : selfDualComponents W F = u := by
    rw [hF, map_add, (hFA.parts_of_inclusions u).1, (hFA.parts_of_inclusions v).2.2.1, add_zero]
  have hM : antiSelfDualComponents W F = v := by
    rw [hF, map_add, (hFA.parts_of_inclusions u).2.2.2.1, (hFA.parts_of_inclusions v).2.1, zero_add]
  rw [hP, hM] at hn
  have e1 := norm_add_sq_real (selfDualToTwoTensor W u) (antiSelfDualInclusion W v)
  rw [← hF, hn, (hFA.parts_of_inclusions u).2.2.2.2.1, (hFA.parts_of_inclusions v).2.2.2.2.2.1] at e1
  linarith

theorem inner_antiSelfDualInclusion_selfDualInclusion (hFA : TwoFormDecomposition) (u v : SelfDualTensor W) : ⟪antiSelfDualInclusion W v, selfDualToTwoTensor W u⟫ = 0 := by
  rw [real_inner_comm]; exact inner_selfDualInclusion_antiSelfDualInclusion hFA u v

theorem wedgePairing_eq_inner (hFA : TwoFormDecomposition) (a b : CotangentTensor (CotangentTensor W)) (ha : ∀ i j, a j i = -a i j) :
    wedgePairing a b = ⟪a, selfDualMinusAntiSelfDual W b⟫ := by
  have hs := (hFA.eq_selfDual_add_antiSelfDual_of_skew a ha).1
  rw [selfDualMinusAntiSelfDual_apply]
  conv_rhs => rw [hs]
  simp only [inner_sub_right, inner_add_left, inner_selfDualInclusion hFA, inner_antiSelfDualInclusion hFA, inner_selfDualInclusion_antiSelfDualInclusion hFA,
    inner_antiSelfDualInclusion_selfDualInclusion hFA, wedgePairing]
  ring

theorem selfDualMinusAntiSelfDual_apply_swap (hFA : TwoFormDecomposition) (b : CotangentTensor (CotangentTensor W)) (i j : Fin 4) :
    selfDualMinusAntiSelfDual W b j i = -selfDualMinusAntiSelfDual W b i j := by
  simp only [selfDualMinusAntiSelfDual_apply, PiLp.sub_apply, (hFA.parts_of_inclusions (selfDualComponents W b)).2.2.2.2.2.2.1 i j,
    (hFA.parts_of_inclusions (antiSelfDualComponents W b)).2.2.2.2.2.2.2 i j]
  abel

theorem norm_selfDualMinusAntiSelfDual (hFA : TwoFormDecomposition) (b : CotangentTensor (CotangentTensor W)) (hb : ∀ i j, b j i = -b i j) :
    ‖selfDualMinusAntiSelfDual W b‖ = ‖b‖ := by
  have h := norm_sub_sq_real (selfDualToTwoTensor W (selfDualComponents W b)) (antiSelfDualInclusion W (antiSelfDualComponents W b))
  rw [inner_selfDualInclusion_antiSelfDualInclusion hFA, (hFA.parts_of_inclusions _).2.2.2.2.1, (hFA.parts_of_inclusions _).2.2.2.2.2.1, ← selfDualMinusAntiSelfDual_apply] at h
  have hn := (hFA.eq_selfDual_add_antiSelfDual_of_skew b hb).2.1
  have h2 : ‖selfDualMinusAntiSelfDual W b‖ ^ 2 = ‖b‖ ^ 2 := by linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem wedgePairing_eq_inner_comm_abs_le (hFA : TwoFormDecomposition) (a b : CotangentTensor (CotangentTensor W)) (ha : ∀ i j, a j i = -a i j) :
    wedgePairing a b = ⟪a, selfDualMinusAntiSelfDual W b⟫ ∧ wedgePairing a b = wedgePairing b a ∧
      ((∀ i j, b j i = -b i j) → |wedgePairing a b| ≤ ‖a‖ * ‖b‖) := by
  refine ⟨wedgePairing_eq_inner hFA a b ha, ?_, fun hb => ?_⟩
  · simp only [wedgePairing, real_inner_comm]
  · rw [wedgePairing_eq_inner hFA a b ha, ← norm_selfDualMinusAntiSelfDual hFA b hb]
    exact abs_real_inner_le_norm _ _

theorem inner_antisymmetrize (C Y : CotangentTensor (CotangentTensor W)) (hY : ∀ i j, Y j i = -Y i j) :
    ⟪antisymmetrize W C, Y⟫ = 2 * ⟪C, Y⟫ := by
  simp only [PiLp.inner_apply, antisymmetrize_apply, inner_sub_left, Finset.sum_sub_distrib]
  have : ∑ i, ∑ j, ⟪C j i, Y i j⟫ = -∑ i, ∑ j, ⟪C i j, Y i j⟫ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hY i j, inner_neg_right]
  rw [this]; ring
end

theorem complexStructure_apply_zero (v : RealFourSpace) : complexStructure v 0 = -v 1 := by
  simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
theorem complexStructure_apply_one (v : RealFourSpace) : complexStructure v 1 = v 0 := by
  simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
theorem complexStructure_apply_two (v : RealFourSpace) : complexStructure v 2 = -v 3 := by
  simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
theorem complexStructure_apply_three (v : RealFourSpace) : complexStructure v 3 = v 2 := by
  simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]

theorem standardSymplecticForm_apply (i j : Fin 4) : standardSymplecticForm i j = selfDualFormCoeff 0 i j := rfl
theorem standardSymplecticForm_apply_values : standardSymplecticForm 0 1 = 1 ∧ standardSymplecticForm 2 3 = 1 ∧ standardSymplecticForm 0 2 = 0 ∧ standardSymplecticForm 3 1 = 0 ∧
    standardSymplecticForm 0 3 = 0 ∧ standardSymplecticForm 1 2 = 0 := by
  simp [standardSymplecticForm_apply, selfDualFormCoeff, quaternionBasis, imCoords, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem wedgeOneForm_apply (v α : RealFourSpace) (i j : Fin 4) : wedgeOneForm v α i j = v i * α j - v j * α i := by
  simp [wedgeOneForm]

theorem wedgePairing_apply (a b : CotangentTensor (CotangentTensor ℝ)) : wedgePairing a b =
    selfDualComponents ℝ a 0 * selfDualComponents ℝ b 0 + selfDualComponents ℝ a 1 * selfDualComponents ℝ b 1 + selfDualComponents ℝ a 2 * selfDualComponents ℝ b 2 -
    (antiSelfDualComponents ℝ a 0 * antiSelfDualComponents ℝ b 0 + antiSelfDualComponents ℝ a 1 * antiSelfDualComponents ℝ b 1 + antiSelfDualComponents ℝ a 2 * antiSelfDualComponents ℝ b 2) := by
  simp [wedgePairing, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_realFourSpace (v w : RealFourSpace) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem wedgePairing_wedgeOneForm_complexStructure (v w : RealFourSpace) (b : CotangentTensor (CotangentTensor ℝ)) : IsTypeOneOne (wedgeOneForm v (complexStructure v)) ∧
    wedgePairing (wedgeOneForm v (complexStructure w)) standardSymplecticForm = 2 * ⟪v, w⟫ ∧ wedgePairing (wedgeOneForm v (complexStructure v)) (wedgeOneForm v (complexStructure v)) = 0 ∧
    wedgePairing standardSymplecticForm standardSymplecticForm = 4 ∧ wedgePairing b standardSymplecticForm = 2 * selfDualComponents ℝ b 0 ∧
    (IsTypeOneOne b → wedgePairing (wedgeOneForm v (complexStructure w)) b = wedgePairing (wedgeOneForm w (complexStructure v)) b) := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := standardSymplecticForm_apply_values
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, fun hb => ?_⟩
  · rw [selfDualPart_one]; simp only [wedgeOneForm_apply, complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]; ring
  · rw [selfDualPart_two]; simp only [wedgeOneForm_apply, complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]; ring
  · rw [wedgePairing_apply, inner_realFourSpace]
    simp only [selfDualPart_zero, selfDualPart_one, selfDualPart_two, antiSelfDualPart_zero, antiSelfDualPart_one, antiSelfDualPart_two, wedgeOneForm_apply, complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three, o1, o2,
      o3, o4, o5, o6]
    ring
  · rw [wedgePairing_apply]
    simp only [selfDualPart_zero, selfDualPart_one, selfDualPart_two, antiSelfDualPart_zero, antiSelfDualPart_one, antiSelfDualPart_two, wedgeOneForm_apply, complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]
    ring
  · rw [wedgePairing_apply]
    simp only [selfDualPart_zero, selfDualPart_one, selfDualPart_two, antiSelfDualPart_zero, antiSelfDualPart_one, antiSelfDualPart_two, o1, o2, o3, o4, o5, o6]
    norm_num
  · rw [wedgePairing_apply]
    simp only [selfDualPart_zero, selfDualPart_one, selfDualPart_two, antiSelfDualPart_zero, antiSelfDualPart_one, antiSelfDualPart_two, o1, o2, o3, o4, o5, o6]
    ring
  · obtain ⟨h1, h2⟩ := hb
    rw [wedgePairing_apply, wedgePairing_apply, h1, h2]
    simp only [selfDualPart_zero, antiSelfDualPart_zero, antiSelfDualPart_one, antiSelfDualPart_two, wedgeOneForm_apply, complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three]
    ring

end WedgePairingCalculus
end MonopoleEquations
