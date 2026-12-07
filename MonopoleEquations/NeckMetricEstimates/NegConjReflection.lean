import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldReflection
open MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rcases z with ⟨a, b⟩; simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_add (a b : ℂ × ℂ) : complexPairToRealFourSpace (a + b) = complexPairToRealFourSpace a + complexPairToRealFourSpace b := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_neg (a : ℂ × ℂ) : complexPairToRealFourSpace (-a) = -complexPairToRealFourSpace a := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace]

theorem firstComplexCoord_apply (v : RealFourSpace) : firstComplexCoord v = (realFourSpaceToComplexPair v).1 := by
  apply Complex.ext <;> simp [firstComplexCoord, realFourSpaceToComplexPair]

theorem secondComplexCoord_apply (v : RealFourSpace) : secondComplexCoord v = (realFourSpaceToComplexPair v).2 := by
  apply Complex.ext <;> simp [secondComplexCoord, realFourSpaceToComplexPair]

theorem ofComplexCoords_apply (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) : ofComplexCoords l m v = complexPairToRealFourSpace (l v, m v) := by
  ext i; fin_cases i <;> simp [ofComplexCoords, complexPairToRealFourSpace]

theorem firstComplexCoord_comp_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) : firstComplexCoord ∘L ofComplexCoords l m = l := by
  ext1 v; simp [firstComplexCoord_apply, ofComplexCoords_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem secondComplexCoord_comp_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) : secondComplexCoord ∘L ofComplexCoords l m = m := by
  ext1 v; simp [secondComplexCoord_apply, ofComplexCoords_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem ofComplexCoords_comp (l m : RealFourSpace →L[ℝ] ℂ) (L : RealFourSpace →L[ℝ] RealFourSpace) : ofComplexCoords l m ∘L L = ofComplexCoords (l ∘L L) (m ∘L L) := by
  ext1 v; simp [ofComplexCoords_apply]

theorem ofComplexCoords_add (l m l' m' : RealFourSpace →L[ℝ] ℂ) : ofComplexCoords l m + ofComplexCoords l' m' = ofComplexCoords (l + l') (m + m') := by
  ext1 v
  rw [ContinuousLinearMap.add_apply, ofComplexCoords_apply, ofComplexCoords_apply, ofComplexCoords_apply, ← complexPairToRealFourSpace_add]
  rfl

def negConjCLM : ℂ →L[ℝ] ℂ := -Complex.conjCLE.toContinuousLinearMap

theorem negConjCLM_apply (z : ℂ) : negConjCLM z = -conj z := by simp [negConjCLM]

def negConjProdCLM : RealFourSpace →L[ℝ] RealFourSpace := ofComplexCoords (negConjCLM ∘L firstComplexCoord) (negConjCLM ∘L secondComplexCoord)

theorem negConjProdCLM_apply (v : RealFourSpace) : negConjProdCLM v = complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair v).1, -conj (realFourSpaceToComplexPair v).2) := by
  simp [negConjProdCLM, ofComplexCoords_apply, negConjCLM_apply, firstComplexCoord_apply, secondComplexCoord_apply]

theorem negConjProdCLM_comp_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) : negConjProdCLM ∘L ofComplexCoords l m = ofComplexCoords (negConjCLM ∘L l) (negConjCLM ∘L m) := by
  rw [negConjProdCLM, ofComplexCoords_comp, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, firstComplexCoord_comp_ofComplexCoords, secondComplexCoord_comp_ofComplexCoords]

theorem negConjProdCLM_negConjProdCLM (v : RealFourSpace) : negConjProdCLM (negConjProdCLM v) = v := by
  rw [negConjProdCLM_apply, negConjProdCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]; simp only [map_neg, Complex.conj_conj, neg_neg]; exact complexPairToRealFourSpace_realFourSpaceToComplexPair v

theorem negConjProdCLM_complexStructure (v : RealFourSpace) : negConjProdCLM (complexStructure v) = -complexStructure (negConjProdCLM v) := by
  have hJ := orthogonalComplexStructureFacts_holds.complexStructure_complexPairToRealFourSpace
  rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair v, hJ, negConjProdCLM_apply, negConjProdCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace, hJ, ← complexPairToRealFourSpace_neg]
  congr 1
  ext <;> simp [Complex.conj_I]

theorem normalizesComplexStructure_negConjProdCLM : NormalizesComplexStructure negConjProdCLM := Or.inr negConjProdCLM_complexStructure

theorem isInvertible_negConjProdCLM : negConjProdCLM.IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse negConjProdCLM negConjProdCLM negConjProdCLM_negConjProdCLM negConjProdCLM_negConjProdCLM, rfl⟩

theorem det_negConjProdCLM_pos : 0 < negConjProdCLM.det := orthogonalComplexStructureFacts_holds.det_pos_of_normalizesComplexStructure isInvertible_negConjProdCLM normalizesComplexStructure_negConjProdCLM

theorem det_negConjProdCLM_sq : negConjProdCLM.det ^ 2 = 1 := by
  have h : negConjProdCLM ∘L negConjProdCLM = 1 := by ext1 v; exact negConjProdCLM_negConjProdCLM v
  have h2 : (negConjProdCLM ∘L negConjProdCLM).det = negConjProdCLM.det * negConjProdCLM.det :=
    LinearMap.det_comp (negConjProdCLM : RealFourSpace →ₗ[ℝ] RealFourSpace) (negConjProdCLM : RealFourSpace →ₗ[ℝ] RealFourSpace)
  rw [h] at h2
  rw [sq, ← h2]; simp [ContinuousLinearMap.det]

theorem hasFDerivAt_complexPairToRealFourSpace {g1 g2 : RealFourSpace → ℂ} {l m : RealFourSpace →L[ℝ] ℂ} {y : RealFourSpace} (h1 : HasFDerivAt g1 l y)
    (h2 : HasFDerivAt g2 m y) : HasFDerivAt (fun w => complexPairToRealFourSpace (g1 w, g2 w)) (ofComplexCoords l m) y := by
  obtain ⟨L, hL, -⟩ := orthogonalComplexStructureFacts_holds.exists_continuousLinearEquiv_complexPair
  have h := (L : (ℂ × ℂ) →L[ℝ] RealFourSpace).hasFDerivAt.comp y (h1.prodMk h2)
  have e1 : (fun w => complexPairToRealFourSpace (g1 w, g2 w)) = (L : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘ fun w => (g1 w, g2 w) := by
    funext w; simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]; rw [hL]
  rw [e1]
  refine h.congr_fderiv ?_
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe]
  rw [hL, ofComplexCoords_apply]

theorem contDiffAt_complexPairToRealFourSpace {g1 g2 : RealFourSpace → ℂ} {y : RealFourSpace} (h1 : ContDiffAt ℝ ∞ g1 y) (h2 : ContDiffAt ℝ ∞ g2 y) :
    ContDiffAt ℝ ∞ (fun w => complexPairToRealFourSpace (g1 w, g2 w)) y := by
  obtain ⟨L, hL, -⟩ := orthogonalComplexStructureFacts_holds.exists_continuousLinearEquiv_complexPair
  have h := (L : (ℂ × ℂ) →L[ℝ] RealFourSpace).contDiff.contDiffAt.comp y (h1.prodMk h2)
  have e1 : (fun w => complexPairToRealFourSpace (g1 w, g2 w)) = (L : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘ fun w => (g1 w, g2 w) := by
    funext w; simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]; rw [hL]
  rw [e1]; exact h

theorem smoothStep_one_sub (t : ℝ) : smoothStep (1 - t) = 1 - smoothStep t := by
  have h1 := Real.smoothTransition.pos_denom t
  have h2 := Real.smoothTransition.pos_denom (1 - t)
  simp only [smoothStep, Real.smoothTransition, sub_sub_cancel] at *
  rw [eq_sub_iff_add_eq, div_add_div _ _ h2.ne' h1.ne', div_eq_one_iff_eq (by positivity)]
  ring

theorem logSincProfile_eq_neg_two_mul_log_add_regularized {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : logSincProfile y = -2 * Real.log y + regularizedLogSincProfile y := by
  have hs : 0 < Real.sin (π * y) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hy1 : 0 < 1 - y := by linarith
  have e1 : Real.sinc (π * (1 - y)) = Real.sin (π * y) / (π * (1 - y)) := by
    rw [Real.sinc_of_ne_zero (by positivity)]
    congr 1; rw [show π * (1 - y) = π - π * y by ring, Real.sin_pi_sub]
  have e2 : Real.sinc (π * y) = Real.sin (π * y) / (π * y) := Real.sinc_of_ne_zero (by positivity)
  simp only [logSincProfile, regularizedLogSincProfile, e1, e2]
  rw [Real.log_div hs.ne' (by positivity), Real.log_div hs.ne' (by positivity),
    Real.log_mul Real.pi_pos.ne' hy1.ne', Real.log_mul Real.pi_pos.ne' h0.ne']
  ring

end MonopoleEquations.FoldReflection
