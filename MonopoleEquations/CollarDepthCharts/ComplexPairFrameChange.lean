import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData

open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartDeckSymmetry
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  ext <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
theorem complexPairToRealFourSpace_add (z w : ℂ × ℂ) : complexPairToRealFourSpace (z + w) = complexPairToRealFourSpace z + complexPairToRealFourSpace w := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace]
theorem realFourSpaceToComplexPair_add (x y : RealFourSpace) : realFourSpaceToComplexPair (x + y) = realFourSpaceToComplexPair x + realFourSpaceToComplexPair y := by
  apply Prod.ext <;> apply Complex.ext <;> simp [realFourSpaceToComplexPair]

theorem inverse_comp_of_isInvertible {A B : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) (hB : B.IsInvertible) :
    (A ∘L B).inverse = B.inverse ∘L A.inverse := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have : (a : RealFourSpace →L[ℝ] RealFourSpace) ∘L (b : RealFourSpace →L[ℝ] RealFourSpace) = ((b.trans a : RealFourSpace ≃L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace) := by
    ext v; simp
  rw [this, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearMap.inverse_equiv]
  ext v; simp

theorem isInvertible_inverse {A : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) : A.inverse.IsInvertible := by
  obtain ⟨a, rfl⟩ := hA
  rw [ContinuousLinearMap.inverse_equiv]; exact ⟨a.symm, rfl⟩

theorem isInvertible_comp {A B : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) (hB : B.IsInvertible) :
    (A ∘L B).IsInvertible := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  exact ⟨b.trans a, by ext v; simp⟩

theorem frameChangeDerivative_pullbackFrame {E E' : Frame} {Θ φ ψ : RealFourSpace → RealFourSpace} {y : RealFourSpace}
    (hΘy : DifferentiableAt ℝ Θ y) (hΘφ : DifferentiableAt ℝ Θ (φ y)) (hφ : DifferentiableAt ℝ φ y)
    (hψ : DifferentiableAt ℝ ψ (Θ y)) (hc : (Θ ∘ φ) =ᶠ[𝓝 y] (ψ ∘ Θ))
    (hiy : (fderiv ℝ Θ y).IsInvertible) (hiφ : (fderiv ℝ Θ (φ y)).IsInvertible)
    (hE' : (E' (Θ (φ y))).IsInvertible) :
    frameChangeDerivative (pullbackFrame E Θ) (pullbackFrame E' Θ) φ y = frameChangeDerivative E E' ψ (Θ y) := by
  have hpt : Θ (φ y) = ψ (Θ y) := hc.self_of_nhds
  have hd : fderiv ℝ Θ (φ y) ∘L fderiv ℝ φ y = fderiv ℝ ψ (Θ y) ∘L fderiv ℝ Θ y := by
    rw [← fderiv_comp y hΘφ hφ, ← fderiv_comp y hψ hΘy, hc.fderiv_eq]
  simp only [frameChangeDerivative, pullbackFrame, Frame.coframe]
  rw [inverse_comp_of_isInvertible (isInvertible_inverse hiφ) hE', hpt]
  obtain ⟨a, ha⟩ := hiφ
  obtain ⟨b, hb⟩ := hiy
  rw [← ha, ← hb] at hd ⊢
  rw [ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  ext v
  have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T (b.symm (E (Θ y) v))) hd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at this
  simp [this, ← hpt]

theorem frameChangeDerivative_pullbackFrame_self {E : Frame} {Θ : RealFourSpace → RealFourSpace} {y : RealFourSpace} (hiy : (fderiv ℝ Θ y).IsInvertible)
    (hE : (E (Θ y)).IsInvertible) : frameChangeDerivative (pullbackFrame E Θ) E Θ y = 1 := by
  simp only [frameChangeDerivative, pullbackFrame, Frame.coframe]
  obtain ⟨b, hb⟩ := hiy
  obtain ⟨e, he⟩ := hE
  rw [← hb, ← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  ext v; simp

theorem volumeDensity_pullbackFrame {E : Frame} {Θ : RealFourSpace → RealFourSpace} {y : RealFourSpace} (hiy : (fderiv ℝ Θ y).IsInvertible)
    (hdet : 0 < (fderiv ℝ Θ y).det) :
    (pullbackFrame E Θ).volumeDensity y = E.volumeDensity (Θ y) * (fderiv ℝ Θ y).det := by
  simp only [Frame.volumeDensity, pullbackFrame]
  obtain ⟨b, hb⟩ := hiy
  rw [← hb] at hdet ⊢
  rw [ContinuousLinearMap.inverse_equiv]
  rw [show ((b.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L E (Θ y)).det = (b.symm : RealFourSpace →L[ℝ] RealFourSpace).det * (E (Θ y)).det from
    LinearMap.det_comp _ _]
  rw [
    ContinuousLinearEquiv.det_coe_symm, abs_mul, mul_inv, abs_inv, inv_inv, abs_of_pos hdet, mul_comm]

theorem frameChangeDerivative_congr {E E' F F' : Frame} {ψ : RealFourSpace → RealFourSpace} {u : RealFourSpace} (h1 : E u = F u) (h2 : E' (ψ u) = F' (ψ u)) :
    frameChangeDerivative E E' ψ u = frameChangeDerivative F F' ψ u := by
  simp only [frameChangeDerivative, Frame.coframe, h1, h2]

theorem isReflection_symm {g : GluingData} {z z' : ℂ} (h : g.IsReflection z z') : g.IsReflection z' z := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.symm, ?_⟩
  rw [h1]; linarith

theorem isReflection_unique {g : GluingData} {z z' z'' : ℂ} (h : g.IsReflection z z') (h' : g.IsReflection z z'') : z' = z'' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have hS : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos
  apply Complex.ext
  · exact hS.injective (by linarith)
  · rw [h1, h1']

end MonopoleEquations.FoldChartDeckSymmetry
