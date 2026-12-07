import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm

def complexInlCLM : ℂ →L[ℝ] RealFourSpace := (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘L ContinuousLinearMap.inl ℝ ℂ ℂ
def complexInrCLM : ℂ →L[ℝ] RealFourSpace := (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ

theorem complexInlCLM_apply (s : ℂ) : complexInlCLM s = complexPairToRealFourSpace (s, 0) := rfl
theorem complexInrCLM_apply (s : ℂ) : complexInrCLM s = complexPairToRealFourSpace (0, s) := rfl

theorem firstComplexCoord_apply (v : RealFourSpace) : firstComplexCoord v = (realFourSpaceToComplexPair v).1 := by
  apply Complex.ext <;> simp [firstComplexCoord, realFourSpaceToComplexPair]
theorem secondComplexCoord_apply (v : RealFourSpace) : secondComplexCoord v = (realFourSpaceToComplexPair v).2 := by
  apply Complex.ext <;> simp [secondComplexCoord, realFourSpaceToComplexPair]

theorem complexPairToRealFourSpace_add (a b : ℂ × ℂ) : complexPairToRealFourSpace (a + b) = complexPairToRealFourSpace a + complexPairToRealFourSpace b := by
  rw [← complexPairCLE_apply, ← complexPairCLE_apply, ← complexPairCLE_apply, map_add]

theorem eq_complexInlCLM_add_complexInrCLM (v : RealFourSpace) : v = complexInlCLM (firstComplexCoord v) + complexInrCLM (secondComplexCoord v) := by
  rw [complexInlCLM_apply, complexInrCLM_apply, ← complexPairToRealFourSpace_add, firstComplexCoord_apply, secondComplexCoord_apply]
  conv_lhs => rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair v]
  simp

theorem firstComplexCoord_complexInlCLM (s : ℂ) : firstComplexCoord (complexInlCLM s) = s := by rw [firstComplexCoord_apply, complexInlCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem secondComplexCoord_complexInlCLM (s : ℂ) : secondComplexCoord (complexInlCLM s) = 0 := by rw [secondComplexCoord_apply, complexInlCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem firstComplexCoord_complexInrCLM (s : ℂ) : firstComplexCoord (complexInrCLM s) = 0 := by rw [firstComplexCoord_apply, complexInrCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem secondComplexCoord_complexInrCLM (s : ℂ) : secondComplexCoord (complexInrCLM s) = s := by rw [secondComplexCoord_apply, complexInrCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem complex_norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_sq_eq_norm_sq_complexCoords (v : RealFourSpace) : ‖v‖ ^ 2 = ‖firstComplexCoord v‖ ^ 2 + ‖secondComplexCoord v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), complex_norm_sq_eq_re_sq_add_im_sq, complex_norm_sq_eq_re_sq_add_im_sq,
    firstComplexCoord_apply, secondComplexCoord_apply]
  simp [realFourSpaceToComplexPair, Fin.sum_univ_four]; ring

theorem firstComplexCoord_complexStructure (v : RealFourSpace) : firstComplexCoord (complexStructure v) = Complex.I * firstComplexCoord v := by
  rw [firstComplexCoord_apply, firstComplexCoord_apply, realFourSpaceToComplexPair_complexStructure]; rfl
theorem secondComplexCoord_complexStructure (v : RealFourSpace) : secondComplexCoord (complexStructure v) = Complex.I * secondComplexCoord v := by
  rw [secondComplexCoord_apply, secondComplexCoord_apply, realFourSpaceToComplexPair_complexStructure]; rfl

theorem ofComplexCoords_apply (l m : RealFourSpace →L[ℝ] ℂ) (y : RealFourSpace) : ofComplexCoords l m y = complexPairToRealFourSpace (l y, m y) := by
  ext i; fin_cases i <;> simp [ofComplexCoords, complexPairToRealFourSpace]

theorem secondComplexCoord_ofComplexCoords_apply (l m : RealFourSpace →L[ℝ] ℂ) (y : RealFourSpace) : secondComplexCoord (ofComplexCoords l m y) = m y := by
  rw [ofComplexCoords_apply, secondComplexCoord_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem complexInlCLM_apply_zero (s : ℂ) : complexInlCLM s 0 = s.re := by simp [complexInlCLM_apply, complexPairToRealFourSpace]

def diagonalCLM (a b : ℝ) : RealFourSpace →L[ℝ] RealFourSpace := realMatrixActionCLM !![a, 0; 0, b]

theorem realFourSpaceToComplexPair_diagonalCLM (a b : ℝ) (v : RealFourSpace) : realFourSpaceToComplexPair (diagonalCLM a b v) = ((a : ℂ) * (realFourSpaceToComplexPair v).1, (b : ℂ) * (realFourSpaceToComplexPair v).2) := by
  rw [diagonalCLM, ((multiplicityCalculus.realMatrixActionCLM_spec !![a, 0; 0, b] 1).2.2.2.2.2 v)]; simp

theorem secondComplexCoord_diagonalCLM (a b : ℝ) (v : RealFourSpace) : secondComplexCoord (diagonalCLM a b v) = b * secondComplexCoord v := by rw [secondComplexCoord_apply, secondComplexCoord_apply, realFourSpaceToComplexPair_diagonalCLM]

theorem diagonalCLM_complexStructure (a b : ℝ) (v : RealFourSpace) : diagonalCLM a b (complexStructure v) = complexStructure (diagonalCLM a b v) :=
  (multiplicityCalculus.realMatrixActionCLM_spec !![a, 0; 0, b] 1).1 v

theorem normalizesComplexStructure_diagonalCLM (a b : ℝ) : NormalizesComplexStructure (diagonalCLM a b) := Or.inl (diagonalCLM_complexStructure a b)

theorem det_diagonalCLM (a b : ℝ) : (diagonalCLM a b).det = (a * b) ^ 2 := by
  rw [diagonalCLM, (multiplicityCalculus.realMatrixActionCLM_spec !![a, 0; 0, b] 1).2.1, Matrix.det_fin_two_of]; ring

theorem diagonalCLM_comp (a b a' b' : ℝ) : diagonalCLM a b ∘L diagonalCLM a' b' = diagonalCLM (a * a') (b * b') := by
  rw [diagonalCLM, diagonalCLM, diagonalCLM, ← (multiplicityCalculus.realMatrixActionCLM_spec !![a, 0; 0, b] !![a', 0; 0, b']).2.2.1, Matrix.mul_fin_two]; simp

theorem diagonalCLM_one_one : diagonalCLM 1 1 = 1 := by
  rw [diagonalCLM, ← (multiplicityCalculus.realMatrixActionCLM_spec 1 1).2.2.2.1, Matrix.one_fin_two]

theorem diagonalCLM_comp_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : diagonalCLM a b ∘L diagonalCLM a⁻¹ b⁻¹ = 1 := by
  rw [diagonalCLM_comp, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, diagonalCLM_one_one]

theorem diagonalCLM_apply_diagonalCLM_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (v : RealFourSpace) : diagonalCLM a b (diagonalCLM a⁻¹ b⁻¹ v) = v := by
  have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) (diagonalCLM_comp_inv ha hb); simpa using this

theorem diagonalCLM_inv_apply_diagonalCLM {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (v : RealFourSpace) : diagonalCLM a⁻¹ b⁻¹ (diagonalCLM a b v) = v := by
  have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) (diagonalCLM_comp a⁻¹ b⁻¹ a b)
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [this, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, diagonalCLM_one_one]; rfl

theorem diagonalCLM_injective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : Function.Injective (diagonalCLM a b) := by
  intro v w h
  have := congrArg (diagonalCLM a⁻¹ b⁻¹) h
  rwa [diagonalCLM_inv_apply_diagonalCLM ha hb, diagonalCLM_inv_apply_diagonalCLM ha hb] at this

theorem diagonalCLM_complexInlCLM (a b : ℝ) (s : ℂ) : diagonalCLM a b (complexInlCLM s) = complexInlCLM (a * s) := by
  rw [complexInlCLM_apply, complexInlCLM_apply, ← complexPairToRealFourSpace_realFourSpaceToComplexPair (diagonalCLM a b _), realFourSpaceToComplexPair_diagonalCLM, realFourSpaceToComplexPair_complexPairToRealFourSpace]; simp

theorem inner_diagonalCLM_left_eq_right (a b : ℝ) (v w : RealFourSpace) : ⟪diagonalCLM a b v, w⟫ = ⟪v, diagonalCLM a b w⟫ := by
  simp [diagonalCLM, realMatrixActionCLM, PiLp.inner_apply, Fin.sum_univ_four]; ring

theorem inner_diagonalCLM_conj_apply (a b : ℝ) (H : RealFourSpace →L[ℝ] RealFourSpace) (v w : RealFourSpace) :
    ⟪(diagonalCLM a b ∘L H ∘L diagonalCLM a b) v, w⟫ = ⟪H (diagonalCLM a b v), diagonalCLM a b w⟫ := by
  simp only [ContinuousLinearMap.comp_apply]; rw [inner_diagonalCLM_left_eq_right]

theorem diagonalCLM_conj_complexSymmProduct (a b : ℝ) (α β : RealFourSpace →L[ℝ] ℝ) :
    diagonalCLM a b ∘L complexSymmProduct α β ∘L diagonalCLM a b = complexSymmProduct (α ∘L diagonalCLM a b) (β ∘L diagonalCLM a b) := by
  ext1 v
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_diagonalCLM_conj_apply, ComplexSymmetricProduct.inner_complexSymmProduct_apply_eq_comp α β _ (normalizesComplexStructure_diagonalCLM a b)]

theorem complexSymmProduct_smul_smul (c : ℝ) (α β : RealFourSpace →L[ℝ] ℝ) : complexSymmProduct (c • α) (c • β) = (c * c) • complexSymmProduct α β := by
  ext1 v
  refine ext_inner_right ℝ fun w => ?_
  rw [smul_apply, real_inner_smul_left, ComplexSymmetricProduct.inner_complexSymmProduct_apply, ComplexSymmetricProduct.inner_complexSymmProduct_apply]
  simp only [smul_apply, smul_eq_mul]; ring

theorem diagonalCLM_conj_mem_posDefComplexLinearOperators {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {H : RealFourSpace →L[ℝ] RealFourSpace} (hH : H ∈ posDefComplexLinearOperators) :
    diagonalCLM a b ∘L H ∘L diagonalCLM a b ∈ posDefComplexLinearOperators := by
  obtain ⟨⟨hs, hp⟩, hJ⟩ := hH
  refine ⟨⟨fun v w => ?_, fun v hv => ?_⟩, fun v => ?_⟩
  · rw [inner_diagonalCLM_conj_apply, hs]; simp only [ContinuousLinearMap.comp_apply]; rw [← inner_diagonalCLM_left_eq_right]
  · rw [inner_diagonalCLM_conj_apply]
    exact hp _ fun h0 => hv (diagonalCLM_injective ha hb (by rw [h0, map_zero]))
  · simp only [ContinuousLinearMap.comp_apply]; rw [diagonalCLM_complexStructure, hJ, diagonalCLM_complexStructure]

theorem isInvertible_and_inverse_comp_of_eq_comp {A B M T T' : RealFourSpace →L[ℝ] RealFourSpace} (hT : ∀ v, T (T' v) = v) (hTi : Function.Injective T)
    (hM : M.IsInvertible) (hB : B.IsInvertible) (hdef : M = T' ∘L A ∘L B) :
    A.IsInvertible ∧ A.inverse ∘L T = B ∘L M.inverse := by
  have hAB : ∀ u, A (B u) = T (M u) := fun u => by rw [hdef]; simp [hT]
  have hA : A.IsInvertible := by
    refine InvertibleOperatorSmoothness.isInvertible_of_injective fun y y' h => ?_
    obtain ⟨u, rfl⟩ := hB.surjective y
    obtain ⟨u', rfl⟩ := hB.surjective y'
    rw [hAB, hAB] at h
    rw [hM.injective (hTi h)]
  refine ⟨hA, ?_⟩
  ext1 v
  simp only [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← hM.self_apply_inverse v, ← hAB, hA.inverse_apply_self]

end ScaledChartComparisonBounds
end MonopoleEquations
