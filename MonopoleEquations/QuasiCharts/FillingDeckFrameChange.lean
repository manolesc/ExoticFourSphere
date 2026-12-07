import MonopoleEquations.QuasiCharts.TubeModelDefs
import MonopoleEquations.QuasiCharts.FillingDeckTransformation
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient FourManifoldQuotient.TorusAngleCoordinates
noncomputable section
namespace MonopoleEquations
namespace TorusFillingCharts
open TubeModelGeometry

def evenCoordsMulLinear (w : ℂ) : RealFourSpace →ₗ[ℝ] RealFourSpace where
  toFun v := WithLp.toLp 2 ![(w * evenCoordsToComplex v).re, v 1, (w * evenCoordsToComplex v).im, v 3]
  map_add' u v := by
    ext i; fin_cases i <;> simp [evenCoordsToComplex, Complex.mul_re, Complex.mul_im] <;> ring
  map_smul' c v := by
    ext i; fin_cases i <;> simp [evenCoordsToComplex, Complex.mul_re, Complex.mul_im] <;> ring

def evenCoordsMulCLM (w : ℂ) : RealFourSpace →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap (evenCoordsMulLinear w)

theorem evenCoordsMulCLM_apply (w : ℂ) (v : RealFourSpace) : evenCoordsMulCLM w v = WithLp.toLp 2 ![(w * evenCoordsToComplex v).re, v 1, (w * evenCoordsToComplex v).im, v 3] := rfl

def latticeTranslation (k a b : ℤ) : RealFourSpace := WithLp.toLp 2 ![0, -(a * (2 * π * k / 3)), 0, b * (2 * π)]

theorem fillingDeckTransformation_eq_evenCoordsMulCLM_add (k a b : ℤ) : fillingDeckTransformation k a b = fun y => evenCoordsMulCLM (cubeRootOfUnity ^ a) y + latticeTranslation k a b := by
  funext y
  ext i; fin_cases i <;> simp [fillingDeckTransformation, evenCoordsMulCLM_apply, latticeTranslation, evenCoordsToComplex] <;> ring

theorem fderiv_fillingDeckTransformation (k a b : ℤ) (y : RealFourSpace) : fderiv ℝ (fillingDeckTransformation k a b) y = evenCoordsMulCLM (cubeRootOfUnity ^ a) := by
  rw [fillingDeckTransformation_eq_evenCoordsMulCLM_add]; exact ((evenCoordsMulCLM (cubeRootOfUnity ^ a)).hasFDerivAt.add_const _).fderiv

theorem isSmoothNear_fillingDeckTransformation (k a b : ℤ) (y : RealFourSpace) : IsSmoothNear (fillingDeckTransformation k a b) y := by
  rw [fillingDeckTransformation_eq_evenCoordsMulCLM_add]
  exact Eventually.of_forall fun z => ((evenCoordsMulCLM (cubeRootOfUnity ^ a)).contDiff.add contDiff_const).contDiffAt

theorem cubeRootOfUnity_zpow_re_sq_add_im_sq (a : ℤ) : (cubeRootOfUnity ^ a).re ^ 2 + (cubeRootOfUnity ^ a).im ^ 2 = 1 := by
  have h : ‖cubeRootOfUnity ^ a‖ = 1 := by
    rw [cubeRootOfUnity_zpow, Complex.norm_exp_ofReal_mul_I]
  have h2 := Complex.normSq_eq_norm_sq (cubeRootOfUnity ^ a)
  rw [h, Complex.normSq_apply] at h2
  nlinarith [h2]

theorem norm_evenCoordsMulCLM {w : ℂ} (hw : w.re ^ 2 + w.im ^ 2 = 1) (v : RealFourSpace) : ‖evenCoordsMulCLM w v‖ = ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four, evenCoordsMulCLM_apply]
  congr 1
  simp [evenCoordsToComplex, Complex.mul_re, Complex.mul_im]
  linear_combination (v 0 ^ 2 + v 2 ^ 2) * hw

theorem det_evenCoordsMulCLM_pos {w : ℂ} (hw : w.re ^ 2 + w.im ^ 2 = 1) : 0 < (evenCoordsMulCLM w).det := by
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (evenCoordsMulLinear w) =
      !![w.re, 0, -w.im, 0; 0, 1, 0, 0; w.im, 0, w.re, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, evenCoordsMulLinear, evenCoordsToComplex]
  rw [ContinuousLinearMap.det, evenCoordsMulCLM, LinearMap.coe_toContinuousLinearMap,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hm]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  nlinarith [hw]

def diagonalScaling (l ε : ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => ![2 / 3, l⁻¹, 2 / 3, ε⁻¹] i • piLpProj ℝ i
def diagonalScalingInv (l ε : ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => ![3 / 2, l, 3 / 2, ε] i • piLpProj ℝ i

theorem inverse_diagonalScaling {l ε : ℝ} (hl : l ≠ 0) (hε : ε ≠ 0) : (diagonalScaling l ε).inverse = diagonalScalingInv l ε := by
  have h1 : Function.LeftInverse (diagonalScalingInv l ε) (diagonalScaling l ε) := fun v => by
    ext i; fin_cases i <;> simp [diagonalScaling, diagonalScalingInv] <;> field_simp
  have h2 : Function.RightInverse (diagonalScalingInv l ε) (diagonalScaling l ε) := fun v => by
    ext i; fin_cases i <;> simp [diagonalScaling, diagonalScalingInv] <;> field_simp
  have : ((ContinuousLinearEquiv.equivOfInverse (diagonalScaling l ε) (diagonalScalingInv l ε) h1 h2 : RealFourSpace ≃L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace) =
    diagonalScaling l ε := rfl
  rw [← this, ContinuousLinearMap.inverse_equiv]
  rfl

theorem frameChange_fillingDeckTransformation {l ε : ℝ} (hl : l ≠ 0) (hε : ε ≠ 0) (k a b : ℤ) (y : RealFourSpace) :
    TubeModelGeometry.frameChange (fillingFrame l ε) (fillingFrame l ε) (fillingDeckTransformation k a b) y = evenCoordsMulCLM (cubeRootOfUnity ^ a) := by
  have he : ∀ z, fillingFrame l ε z = diagonalScaling l ε := fun _ => rfl
  simp only [TubeModelGeometry.frameChange, Frame.coframe, he, inverse_diagonalScaling hl hε, fderiv_fillingDeckTransformation]
  ext v i; fin_cases i <;> simp [diagonalScaling, diagonalScalingInv, evenCoordsMulCLM_apply, evenCoordsToComplex, Complex.mul_re, Complex.mul_im, hl, hε] <;> ring

theorem isSmoothNear_and_frameChange_isOrientedOrthogonal {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (k a b : ℤ) (y : RealFourSpace) :
    IsSmoothNear (fillingDeckTransformation k a b) y ∧ IsOrientedOrthogonalNormalizingIf (TubeModelGeometry.frameChange (fillingFrame l ε) (fillingFrame l ε) (fillingDeckTransformation k a b) y) False := by
  refine ⟨isSmoothNear_fillingDeckTransformation k a b y, ?_⟩
  rw [frameChange_fillingDeckTransformation hl.ne' hε.ne']
  exact ⟨norm_evenCoordsMulCLM (cubeRootOfUnity_zpow_re_sq_add_im_sq a), det_evenCoordsMulCLM_pos (cubeRootOfUnity_zpow_re_sq_add_im_sq a), False.elim⟩

end TorusFillingCharts
end MonopoleEquations
