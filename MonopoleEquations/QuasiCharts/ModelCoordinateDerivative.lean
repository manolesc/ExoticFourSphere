import MonopoleEquations.QuasiCharts.DiagonalMapDeterminant
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ModelFrameChange
open TubeModelGeometry

def evenCoordsToComplexCLM : RealFourSpace →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ)) ∘L piLpProj ℝ (0 : Fin 4) +
  (ContinuousLinearMap.toSpanSingleton ℝ Complex.I) ∘L piLpProj ℝ (2 : Fin 4)

theorem evenCoordsToComplexCLM_apply (x : RealFourSpace) : evenCoordsToComplexCLM x = evenCoordsToComplex x := by
  apply Complex.ext <;> simp [evenCoordsToComplexCLM, evenCoordsToComplex]

theorem evenCoordsToComplex_eq_coe : evenCoordsToComplex = ⇑evenCoordsToComplexCLM := funext fun x => (evenCoordsToComplexCLM_apply x).symm

theorem evenCoordsToComplex_complexToEvenCoords (w : ℂ) : evenCoordsToComplex (complexToEvenCoords w) = w := by apply Complex.ext <;> simp [evenCoordsToComplex, complexToEvenCoords]

theorem evenCoordsToComplex_negPlaneInvolution (x : RealFourSpace) : evenCoordsToComplex (negPlaneInvolution x) = -evenCoordsToComplex x := by apply Complex.ext <;> simp [evenCoordsToComplex, negPlaneInvolution]

theorem evenCoordsToComplex_modelCoord (k : ℤ) (z₀ : ℂ) (x : RealFourSpace) : evenCoordsToComplex (modelCoord k z₀ x) = modelCoordinate (evenCoordsToComplex x) := by
  apply Complex.ext <;> simp [evenCoordsToComplex, modelCoord]

def shiftVector (a b : ℝ) : RealFourSpace := WithLp.toLp 2 ![0, a, 0, b]

theorem angleShift_eq_add_shiftVector (a b : ℝ) (x : RealFourSpace) : angleShift a b x = x + shiftVector a b := by
  ext i; fin_cases i <;> simp [angleShift, shiftVector]

theorem evenCoordsToComplex_add_shiftVector (a b : ℝ) (x : RealFourSpace) : evenCoordsToComplex (x + shiftVector a b) = evenCoordsToComplex x := by
  apply Complex.ext <;> simp [evenCoordsToComplex, shiftVector]

theorem isOpen_adaptedDomain : IsOpen adaptedDomain := by
  show IsOpen {x | evenCoordsToComplex x ≠ 0}
  rw [evenCoordsToComplex_eq_coe]; exact isOpen_ne_fun evenCoordsToComplexCLM.continuous continuous_const

theorem isOpen_fillingDomain : IsOpen fillingDomain := by
  show IsOpen {y | ‖evenCoordsToComplex y‖ < invTubeRadius ^ 2}
  rw [evenCoordsToComplex_eq_coe]; exact isOpen_lt (continuous_norm.comp evenCoordsToComplexCLM.continuous) continuous_const

theorem ne_zero_of_div_mem_slitPlane {z z₀ : ℂ} (hs : z / z₀ ∈ Complex.slitPlane) : z ≠ 0 := by
  rintro rfl; rw [zero_div] at hs; exact Complex.slitPlane_ne_zero hs rfl

def blockDiagonalMetric (l ε : ℝ) (w : ℂ) : RealFourSpace →L[ℝ] RealFourSpace :=
  diagonalCLM (Real.exp (-logConformalFactor w)) ((l * coshReWeight w)⁻¹) (Real.exp (-logConformalFactor w)) ((ε * coshImWeight w)⁻¹)

theorem scaledModelFrame_eq (l ε : ℝ) (y : RealFourSpace) : scaledModelFrame l ε y = blockDiagonalMetric l ε (evenCoordsToComplex y) := rfl

theorem adaptedFrame_eq (k : ℤ) (l ε : ℝ) (x : RealFourSpace) : adaptedFrame k l ε x = (modelCoordDeriv k x).inverse ∘L blockDiagonalMetric l ε (modelCoordinate (evenCoordsToComplex x)) := by
  show (modelCoordDeriv k x).inverse ∘L scaledModelFrame l ε (complexToEvenCoords (modelCoordinate (evenCoordsToComplex x))) = _
  rw [scaledModelFrame_eq, evenCoordsToComplex_complexToEvenCoords]

section
variable [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties]

theorem coshReWeight_pos (w : ℂ) : 0 < coshReWeight w := lt_of_lt_of_le one_pos ((Fact.out : IsModelMetric).cosh_bounds w).1
theorem coshImWeight_pos (w : ℂ) : 0 < coshImWeight w := lt_of_lt_of_le one_pos ((Fact.out : IsModelMetric).cosh_bounds w).2.2.2.1

theorem blockDiagonalMetric_isInvertible {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (w : ℂ) : (blockDiagonalMetric l ε w).IsInvertible := by
  have := coshReWeight_pos w; have := coshImWeight_pos w
  exact diagonalCLM_isInvertible (Real.exp_pos _).ne' (by positivity) (Real.exp_pos _).ne' (by positivity)

theorem blockDiagonalMetric_neg (l ε : ℝ) (w : ℂ) : blockDiagonalMetric l ε (-w) = blockDiagonalMetric l ε w := by
  obtain ⟨h1, h2, h3⟩ := (Fact.out : IsModelMetric).even w
  simp only [blockDiagonalMetric, h1, h2, h3]

theorem det_blockDiagonalMetric (l ε : ℝ) (w : ℂ) : (blockDiagonalMetric l ε w).det =
    Real.exp (-logConformalFactor w) * (l * coshReWeight w)⁻¹ * Real.exp (-logConformalFactor w) * (ε * coshImWeight w)⁻¹ := det_diagonalCLM _ _ _ _

theorem contDiffAt_modelCoordinate {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ modelCoordinate z :=
  ((Fact.out : IsRadialChange).smooth_of_ne_zero z hz).2.1.self_of_nhds

theorem modelCoordinate_ne_zero {z : ℂ} (hz : z ≠ 0) : modelCoordinate z ≠ 0 := ((Fact.out : IsRadialChange).smooth_of_ne_zero z hz).2.2.2.2.1

theorem det_fderiv_modelCoordinate_pos {z : ℂ} (hz : z ≠ 0) : 0 < (fderiv ℝ modelCoordinate z).det :=
  ((Fact.out : IsRadialChange).smooth_of_ne_zero z hz).2.2.2.2.2

theorem contDiffAt_modelCoordinate_evenCoordsToComplex {y : RealFourSpace} (hy : evenCoordsToComplex y ≠ 0) : ContDiffAt ℝ ∞ (fun y => modelCoordinate (evenCoordsToComplex y)) y := by
  have h := contDiffAt_modelCoordinate hy
  rw [evenCoordsToComplex_eq_coe] at h ⊢
  exact h.comp y evenCoordsToComplexCLM.contDiff.contDiffAt

theorem hasFDerivAt_modelCoordinate_evenCoordsToComplex {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) :
    HasFDerivAt (fun y => modelCoordinate (evenCoordsToComplex y)) (fderiv ℝ modelCoordinate (evenCoordsToComplex x) ∘L evenCoordsToComplexCLM) x := by
  have h := ((contDiffAt_modelCoordinate hx).differentiableAt (by simp)).hasFDerivAt
  rw [evenCoordsToComplex_eq_coe] at h ⊢
  exact h.comp x evenCoordsToComplexCLM.hasFDerivAt

theorem fderiv_re_modelCoordinate_evenCoordsToComplex {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) x =
    Complex.reCLM ∘L (fderiv ℝ modelCoordinate (evenCoordsToComplex x) ∘L evenCoordsToComplexCLM) :=
  (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_modelCoordinate_evenCoordsToComplex hx)).fderiv

theorem fderiv_im_modelCoordinate_evenCoordsToComplex {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) x =
    Complex.imCLM ∘L (fderiv ℝ modelCoordinate (evenCoordsToComplex x) ∘L evenCoordsToComplexCLM) :=
  (Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_modelCoordinate_evenCoordsToComplex hx)).fderiv

theorem modelCoordDeriv_apply (k : ℤ) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) (v : RealFourSpace) : modelCoordDeriv k x v = WithLp.toLp 2
    ![(fderiv ℝ modelCoordinate (evenCoordsToComplex x) (evenCoordsToComplexCLM v)).re, v 1 - (2 * k / 3 : ℝ) * argOneForm x v,
      (fderiv ℝ modelCoordinate (evenCoordsToComplex x) (evenCoordsToComplexCLM v)).im, v 3] := by
  ext i; fin_cases i <;> simp [modelCoordDeriv, fderiv_re_modelCoordinate_evenCoordsToComplex hx, fderiv_im_modelCoordinate_evenCoordsToComplex hx]

theorem det_complexCLM_eq (D : ℂ →L[ℝ] ℂ) : D.det = (D 1).re * (D Complex.I).im - (D Complex.I).re * (D 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]

theorem det_modelCoordDeriv (k : ℤ) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) : (modelCoordDeriv k x).det = (fderiv ℝ modelCoordinate (evenCoordsToComplex x)).det := by
  obtain ⟨h1, h3⟩ := (Fact.out : ArgumentFormProperties).form_apply_single_eq_zero x
  rw [det_eq_det_matrix, det_complexCLM_eq]
  have hm : (Matrix.of fun i j : Fin 4 => modelCoordDeriv k x (EuclideanSpace.single j 1) i) =
      !![(fderiv ℝ modelCoordinate (evenCoordsToComplex x) 1).re, 0, (fderiv ℝ modelCoordinate (evenCoordsToComplex x) Complex.I).re, 0;
        -((2 * k / 3 : ℝ) * argOneForm x (EuclideanSpace.single 0 1)), 1,
          -((2 * k / 3 : ℝ) * argOneForm x (EuclideanSpace.single 2 1)), 0;
        (fderiv ℝ modelCoordinate (evenCoordsToComplex x) 1).im, 0, (fderiv ℝ modelCoordinate (evenCoordsToComplex x) Complex.I).im, 0;
        0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [modelCoordDeriv_apply k hx, evenCoordsToComplexCLM, h1, h3]
  rw [hm]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem modelCoordDeriv_isInvertible (k : ℤ) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) : (modelCoordDeriv k x).IsInvertible :=
  isInvertible_of_det_ne_zero (by rw [det_modelCoordDeriv k hx]; exact (det_fderiv_modelCoordinate_pos hx).ne')

end
end ModelFrameChange
end MonopoleEquations
