import MonopoleEquations.QuasiCharts.TubeModelDefs
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace FillingChartTransition
open TubeModelGeometry

theorem evenCoordsToComplex_toLp (a b c d : ℝ) : evenCoordsToComplex (WithLp.toLp 2 ![a, b, c, d] : RealFourSpace) = ⟨a, c⟩ := rfl

theorem norm_sq_eq_sum_sq (v : RealFourSpace) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]

theorem det_eq_re_sq_add_im_sq_of_apply_eq (O : RealFourSpace →L[ℝ] RealFourSpace) (c : ℂ)
    (hO : ∀ v, O v = WithLp.toLp 2 ![(c * evenCoordsToComplex v).re, v 1, (c * evenCoordsToComplex v).im, v 3]) :
    O.det = c.re ^ 2 + c.im ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, LinearMap.toMatrix_apply, hO, evenCoordsToComplex, Matrix.submatrix,
    Fin.succAbove]
  ring

theorem isOrientedOrthogonalNormalizingIf_of_norm_eq_one (O : RealFourSpace →L[ℝ] RealFourSpace) (c : ℂ) (hc : ‖c‖ = 1)
    (hO : ∀ v, O v = WithLp.toLp 2 ![(c * evenCoordsToComplex v).re, v 1, (c * evenCoordsToComplex v).im, v 3]) : IsOrientedOrthogonalNormalizingIf O False := by
  refine ⟨fun v => ?_, ?_, fun h => h.elim⟩
  · have h1 : ‖O v‖ ^ 2 = ‖v‖ ^ 2 := by
      have e0 : O v 0 = (c * evenCoordsToComplex v).re := by rw [hO]; rfl
      have e1 : O v 1 = v 1 := by rw [hO]; rfl
      have e2 : O v 2 = (c * evenCoordsToComplex v).im := by rw [hO]; rfl
      have e3 : O v 3 = v 3 := by rw [hO]; rfl
      rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, e0, e1, e2, e3]
      have hn : (c * evenCoordsToComplex v).re ^ 2 + (c * evenCoordsToComplex v).im ^ 2 = (v 0 ^ 2 + v 2 ^ 2) := by
        have := Complex.normSq_mul c (evenCoordsToComplex v)
        rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply] at this
        have hc2 : c.re * c.re + c.im * c.im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc]; norm_num
        rw [hc2, one_mul] at this
        simp only [evenCoordsToComplex] at this ⊢; nlinarith [this]
      linarith [hn]
    rw [← Real.sqrt_sq (norm_nonneg (O v)), h1, Real.sqrt_sq (norm_nonneg v)]
  · rw [det_eq_re_sq_add_im_sq_of_apply_eq O c hO]
    have hc2 : c.re ^ 2 + c.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq c; rw [Complex.normSq_apply, hc] at this; nlinarith [this]
    rw [hc2]; norm_num

end FillingChartTransition
end MonopoleEquations
