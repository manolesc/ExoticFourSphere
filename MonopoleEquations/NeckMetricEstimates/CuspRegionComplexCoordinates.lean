import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem complexPairToRealFourSpace_apply_zero (z : ℂ × ℂ) : complexPairToRealFourSpace z 0 = z.1.re := rfl
theorem complexPairToRealFourSpace_apply_one (z : ℂ × ℂ) : complexPairToRealFourSpace z 1 = z.1.im := rfl
theorem complexPairToRealFourSpace_apply_two (z : ℂ × ℂ) : complexPairToRealFourSpace z 2 = z.2.re := rfl
theorem complexPairToRealFourSpace_apply_three (z : ℂ × ℂ) : complexPairToRealFourSpace z 3 = z.2.im := rfl
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (v : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := by
  ext i; fin_cases i <;> rfl
theorem realFourSpaceToComplexPair_snd (y : RealFourSpace) : (realFourSpaceToComplexPair y).2 = secondComplexCoord y := by
  apply Complex.ext <;> simp [realFourSpaceToComplexPair, secondComplexCoord]
theorem complexStructure_eq_I_smul (v : RealFourSpace) : complexStructure v = complexPairToRealFourSpace (Complex.I • realFourSpaceToComplexPair v) := by
  have h := orthogonalComplexStructureFacts_holds.complexStructure_complexPairToRealFourSpace (realFourSpaceToComplexPair v); rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h
theorem complexStructure_apply_zero (v : RealFourSpace) : complexStructure v 0 = -v 1 := by rw [complexStructure_eq_I_smul]; simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]
theorem complexStructure_apply_two (v : RealFourSpace) : complexStructure v 2 = -v 3 := by rw [complexStructure_eq_I_smul]; simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]
theorem norm_secondComplexCoord_sq (v : RealFourSpace) : ‖secondComplexCoord v‖ ^ 2 = v 2 ^ 2 + v 3 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [secondComplexCoord]; ring
def firstBasisVector : RealFourSpace := EuclideanSpace.single 0 1
def negFirstAddThirdCoord : RealFourSpace →L[ℝ] ℝ := -piLpProj ℝ (0 : Fin 4) + piLpProj ℝ (2 : Fin 4)
def negTwoThirdCoord : RealFourSpace →L[ℝ] ℝ := (-2 : ℝ) • piLpProj ℝ (2 : Fin 4)
def firstCoordProj : RealFourSpace →L[ℝ] ℝ := piLpProj ℝ (0 : Fin 4)
theorem negFirstAddThirdCoord_apply (v : RealFourSpace) : negFirstAddThirdCoord v = -v 0 + v 2 := by simp [negFirstAddThirdCoord]
theorem negTwoThirdCoord_apply (v : RealFourSpace) : negTwoThirdCoord v = -2 * v 2 := by simp [negTwoThirdCoord]
theorem firstCoordProj_apply (v : RealFourSpace) : firstCoordProj v = v 0 := by simp [firstCoordProj]
theorem firstBasisVector_apply (i : Fin 4) : firstBasisVector i = if i = 0 then 1 else 0 := by
  simp [firstBasisVector, EuclideanSpace.single_apply]
theorem negFirstAddThirdCoord_firstBasisVector : negFirstAddThirdCoord firstBasisVector = -1 := by rw [negFirstAddThirdCoord_apply]; simp [firstBasisVector_apply]
theorem negTwoThirdCoord_firstBasisVector : negTwoThirdCoord firstBasisVector = 0 := by rw [negTwoThirdCoord_apply]; simp [firstBasisVector_apply]
theorem ofComplexCoords_ofReal_comp_zero (φ : RealFourSpace →L[ℝ] ℝ) : ofComplexCoords (Complex.ofRealCLM ∘L φ) 0 = φ.smulRight firstBasisVector := by
  ext w i
  fin_cases i <;> simp [ofComplexCoords, firstBasisVector_apply]
theorem inner_complexSymmProduct_self_apply (α : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : ⟪complexSymmProduct α α v, v⟫ = (α v ^ 2 + α (complexStructure v) ^ 2) / 2 :=
  ComplexSymmetricProduct.inner_complexSymmProduct_diag_apply_self α v
theorem inner_complexSymmProduct_firstCoordProj (v : RealFourSpace) : ⟪complexSymmProduct firstCoordProj firstCoordProj v, v⟫ = (v 0 ^ 2 + v 1 ^ 2) / 2 := by
  rw [inner_complexSymmProduct_self_apply, firstCoordProj_apply, firstCoordProj_apply, complexStructure_apply_zero]; ring
theorem inner_complexSymmProduct_negTwoThirdCoord (v : RealFourSpace) : ⟪complexSymmProduct negTwoThirdCoord negTwoThirdCoord v, v⟫ = 2 * (v 2 ^ 2 + v 3 ^ 2) := by
  rw [inner_complexSymmProduct_self_apply, negTwoThirdCoord_apply, negTwoThirdCoord_apply, complexStructure_apply_two]; ring
theorem inner_complexSymmProduct_add_smul (m : ℝ) (v : RealFourSpace) : ⟪complexSymmProduct (negFirstAddThirdCoord + m • negTwoThirdCoord) (negFirstAddThirdCoord + m • negTwoThirdCoord) v, v⟫ =
    ((-v 0 + (1 - 2 * m) * v 2) ^ 2 + (v 1 - (1 - 2 * m) * v 3) ^ 2) / 2 := by
  rw [inner_complexSymmProduct_self_apply]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    negFirstAddThirdCoord_apply, negTwoThirdCoord_apply, complexStructure_apply_zero, complexStructure_apply_two]; ring
theorem comp_inverse_eq_of_comp_eq {T : RealFourSpace →L[ℝ] RealFourSpace} (hT : T.IsInvertible) {γ δ : RealFourSpace →L[ℝ] ℝ} (h : δ ∘L T = γ) :
    γ ∘L T.inverse = δ := by
  rw [← h, ContinuousLinearMap.comp_assoc, hT.self_comp_inverse, ContinuousLinearMap.comp_id]
theorem comp_inverse_comp {T : RealFourSpace →L[ℝ] RealFourSpace} (hT : T.IsInvertible) (γ : RealFourSpace →L[ℝ] ℝ) :
    (γ ∘L T.inverse) ∘L T = γ := by
  rw [ContinuousLinearMap.comp_assoc, hT.inverse_comp_self, ContinuousLinearMap.comp_id]
end MonopoleEquations.CuspRegionPositivity
