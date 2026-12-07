import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace QuasiChartConstruction
open TubeModelGeometry

def quasiChartRadius (K : ℝ) : ℝ := min (invTubeRadius / 20) (1 / (1000 * (|K| + 1)))

theorem quasiChartRadius_pos (K : ℝ) : 0 < quasiChartRadius K := by
  unfold quasiChartRadius invTubeRadius; apply lt_min (by norm_num); positivity

theorem quasiChartRadius_le_invTubeRadius_div (K : ℝ) : quasiChartRadius K ≤ invTubeRadius / 20 := min_le_left _ _

theorem quasiChartRadius_le_one (K : ℝ) : quasiChartRadius K ≤ 1 := by have := quasiChartRadius_le_invTubeRadius_div K; unfold invTubeRadius at this; linarith

theorem abs_mul_quasiChartRadius_le (K : ℝ) : |K| * quasiChartRadius K ≤ 1 / 1000 * (|K| / (|K| + 1)) := by
  have h := min_le_right (invTubeRadius / 20) (1 / (1000 * (|K| + 1)))
  have hK : 0 ≤ |K| := abs_nonneg K
  calc |K| * quasiChartRadius K ≤ |K| * (1 / (1000 * (|K| + 1))) := mul_le_mul_of_nonneg_left h hK
    _ = _ := by field_simp

theorem abs_mul_quasiChartRadius_lt (K : ℝ) : |K| * quasiChartRadius K < 1 / 1000 := by
  have := abs_mul_quasiChartRadius_le K
  have hK : |K| / (|K| + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  nlinarith

def evenCoordsToComplexCLM : RealFourSpace →L[ℝ] ℂ := (piLpProj ℝ (0 : Fin 4)).smulRight (1 : ℂ) + (piLpProj ℝ (2 : Fin 4)).smulRight Complex.I

def complexToEvenCoordsCLM : ℂ →L[ℝ] RealFourSpace := Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
  Complex.imCLM.smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))

def diagonalCLM (d : Fin 4 → ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => d i • piLpProj ℝ i

@[simp] theorem diagonalCLM_apply (d : Fin 4 → ℝ) (v : RealFourSpace) (i : Fin 4) : diagonalCLM d v i = d i * v i := by
  simp [diagonalCLM]

@[simp] theorem evenCoordsToComplexCLM_re (v : RealFourSpace) : (evenCoordsToComplexCLM v).re = v 0 := by simp [evenCoordsToComplexCLM]
@[simp] theorem evenCoordsToComplexCLM_im (v : RealFourSpace) : (evenCoordsToComplexCLM v).im = v 2 := by simp [evenCoordsToComplexCLM]

theorem evenCoordsToComplexCLM_apply (v : RealFourSpace) : evenCoordsToComplexCLM v = evenCoordsToComplex v := Complex.ext (by simp [evenCoordsToComplex]) (by simp [evenCoordsToComplex])

@[simp] theorem evenCoordsToComplex_re (v : RealFourSpace) : (evenCoordsToComplex v).re = v 0 := rfl
@[simp] theorem evenCoordsToComplex_im (v : RealFourSpace) : (evenCoordsToComplex v).im = v 2 := rfl

@[simp] theorem complexToEvenCoordsCLM_apply_zero (z : ℂ) : complexToEvenCoordsCLM z 0 = z.re := by simp [complexToEvenCoordsCLM]
@[simp] theorem complexToEvenCoordsCLM_apply_one (z : ℂ) : complexToEvenCoordsCLM z 1 = 0 := by simp [complexToEvenCoordsCLM]
@[simp] theorem complexToEvenCoordsCLM_apply_two (z : ℂ) : complexToEvenCoordsCLM z 2 = z.im := by simp [complexToEvenCoordsCLM]
@[simp] theorem complexToEvenCoordsCLM_apply_three (z : ℂ) : complexToEvenCoordsCLM z 3 = 0 := by simp [complexToEvenCoordsCLM]

@[simp] theorem evenCoordsToComplexCLM_complexToEvenCoordsCLM (z : ℂ) : evenCoordsToComplexCLM (complexToEvenCoordsCLM z) = z := Complex.ext (by simp) (by simp)

@[simp] theorem evenCoordsToComplex_complexToEvenCoordsCLM (z : ℂ) : evenCoordsToComplex (complexToEvenCoordsCLM z) = z := by rw [← evenCoordsToComplexCLM_apply]; simp

theorem norm_sq_realFourSpace (v : RealFourSpace) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_four]

theorem complex_norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_evenCoordsToComplexCLM_le (v : RealFourSpace) : ‖evenCoordsToComplexCLM v‖ ≤ ‖v‖ := by
  have h1 := norm_sq_realFourSpace v
  have h2 := complex_norm_sq_eq_re_sq_add_im_sq (evenCoordsToComplexCLM v)
  simp only [evenCoordsToComplexCLM_re, evenCoordsToComplexCLM_im] at h2
  have : ‖evenCoordsToComplexCLM v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

theorem abs_apply_le_norm (v : RealFourSpace) (i : Fin 4) : |v i| ≤ ‖v‖ := by
  have h := norm_sq_realFourSpace v
  have : v i ^ 2 ≤ ‖v‖ ^ 2 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  exact abs_le_of_sq_le_sq' this (norm_nonneg _) |> fun h => abs_le.2 h

abbrev stdBasisOne : RealFourSpace := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)

def quasiChartLinearPart (K l ε : ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  diagonalCLM ![quasiChartRadius K, quasiChartRadius K / (l * Real.cosh (x 0)), quasiChartRadius K, quasiChartRadius K / (ε * Real.cosh (x 2))]

def relativeArgSubCutoff (z₀ : ℂ) (y : RealFourSpace) : ℝ := Complex.arg (evenCoordsToComplex y / z₀) - cutoffArgSubStep (evenCoordsToComplex y)

def quasiChart (K : ℝ) (k : ℤ) (l ε : ℝ) (x : RealFourSpace) (ξ : RealFourSpace) : RealFourSpace :=
  x + quasiChartLinearPart K l ε x ξ + (2 * k / 3 * (relativeArgSubCutoff (evenCoordsToComplex x) (x + quasiChartLinearPart K l ε x ξ) - relativeArgSubCutoff (evenCoordsToComplex x) x)) • stdBasisOne

def quasiChartPlaneCoord (K : ℝ) (z₀ : ℂ) (ξ : RealFourSpace) : ℂ := z₀ + quasiChartRadius K • evenCoordsToComplexCLM ξ

theorem evenCoordsToComplex_add_quasiChartLinearPart (K l ε : ℝ) (x ξ : RealFourSpace) : evenCoordsToComplex (x + quasiChartLinearPart K l ε x ξ) = quasiChartPlaneCoord K (evenCoordsToComplex x) ξ := by
  apply Complex.ext <;> simp [quasiChartPlaneCoord, quasiChartLinearPart, evenCoordsToComplex]

theorem evenCoordsToComplex_quasiChart (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) : evenCoordsToComplex (quasiChart K k l ε x ξ) = quasiChartPlaneCoord K (evenCoordsToComplex x) ξ := by
  rw [← evenCoordsToComplex_add_quasiChartLinearPart K l ε x ξ]; apply Complex.ext <;> simp [quasiChart, evenCoordsToComplex]

theorem quasiChart_zero (K : ℝ) (k : ℤ) (l ε : ℝ) (x : RealFourSpace) : quasiChart K k l ε x 0 = x := by
  simp [quasiChart]

theorem quasiChart_apply_zero (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) : quasiChart K k l ε x ξ 0 = x 0 + quasiChartRadius K * ξ 0 := by
  simp [quasiChart, quasiChartLinearPart]
theorem quasiChart_apply_two (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) : quasiChart K k l ε x ξ 2 = x 2 + quasiChartRadius K * ξ 2 := by
  simp [quasiChart, quasiChartLinearPart]
theorem quasiChart_apply_three (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) :
    quasiChart K k l ε x ξ 3 = x 3 + quasiChartRadius K / (ε * Real.cosh (x 2)) * ξ 3 := by
  simp [quasiChart, quasiChartLinearPart]
theorem quasiChart_apply_one (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) :
    quasiChart K k l ε x ξ 1 = x 1 + quasiChartRadius K / (l * Real.cosh (x 0)) * ξ 1 +
      2 * k / 3 * (relativeArgSubCutoff (evenCoordsToComplex x) (x + quasiChartLinearPart K l ε x ξ) - relativeArgSubCutoff (evenCoordsToComplex x) x) := by
  simp [quasiChart, quasiChartLinearPart]

theorem norm_quasiChartPlaneCoord_sub_le (K : ℝ) (z₀ : ℂ) (ξ : RealFourSpace) : ‖quasiChartPlaneCoord K z₀ ξ - z₀‖ ≤ quasiChartRadius K * ‖ξ‖ := by
  simp only [quasiChartPlaneCoord, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (quasiChartRadius_pos K)]
  exact mul_le_mul_of_nonneg_left (norm_evenCoordsToComplexCLM_le ξ) (quasiChartRadius_pos K).le

end QuasiChartConstruction
end MonopoleEquations
