import MonopoleEquations.QuasiCharts.TubeModelDefs
import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrames
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace DiagonalAffineChart

def diagonalCLM (d : Fin 4 → ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => d i • piLpProj ℝ i

@[simp] theorem diagonalCLM_apply (d : Fin 4 → ℝ) (v : RealFourSpace) (i : Fin 4) : diagonalCLM d v i = d i * v i := by
  simp [diagonalCLM]

theorem diagonalCLM_comp (d d' : Fin 4 → ℝ) : diagonalCLM d ∘L diagonalCLM d' = diagonalCLM (fun i => d i * d' i) := by
  ext v i; simp [mul_assoc]

theorem exists_continuousLinearEquiv_diagonalCLM (d : Fin 4 → ℝ) (h : ∀ i, d i ≠ 0) :
    ∃ L : RealFourSpace ≃L[ℝ] RealFourSpace, (L : RealFourSpace →L[ℝ] RealFourSpace) = diagonalCLM d ∧ (L.symm : RealFourSpace →L[ℝ] RealFourSpace) = diagonalCLM fun i => (d i)⁻¹ := by
  have h1 : Function.LeftInverse (diagonalCLM fun i => (d i)⁻¹) (diagonalCLM d) := by
    intro v; ext i; simp [h i]
  have h2 : Function.RightInverse (diagonalCLM fun i => (d i)⁻¹) (diagonalCLM d) := by
    intro v; ext i; simp [h i]
  exact ⟨ContinuousLinearEquiv.equivOfInverse (diagonalCLM d) (diagonalCLM fun i => (d i)⁻¹) h1 h2, rfl, rfl⟩

theorem isInvertible_diagonalCLM (d : Fin 4 → ℝ) (h : ∀ i, d i ≠ 0) : (diagonalCLM d).IsInvertible := by
  obtain ⟨L, hL, -⟩ := exists_continuousLinearEquiv_diagonalCLM d h
  exact ⟨L, hL⟩

theorem diagonalCLM_inverse (d : Fin 4 → ℝ) (h : ∀ i, d i ≠ 0) : (diagonalCLM d).inverse = diagonalCLM fun i => (d i)⁻¹ := by
  obtain ⟨L, hL, hL'⟩ := exists_continuousLinearEquiv_diagonalCLM d h
  rw [← hL, ContinuousLinearMap.inverse_equiv, hL']

theorem norm_diagonalCLM_le (d : Fin 4 → ℝ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, |d i| ≤ M) : ‖diagonalCLM d‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  calc √(∑ i, ‖diagonalCLM d v i‖ ^ 2) ≤ √(M ^ 2 * ∑ i, ‖v i‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        simp only [diagonalCLM_apply, Real.norm_eq_abs, abs_mul, mul_pow]
        have h1 := h i
        have h2 := abs_nonneg (d i)
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = M * √(∑ i, ‖v i‖ ^ 2) := by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

theorem norm_iteratedFDeriv_const_le (c : RealFourSpace →L[ℝ] RealFourSpace) (j : ℕ) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j (fun _ : RealFourSpace => c) x‖ ≤ ‖c‖ := by
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ j => rw [iteratedFDeriv_succ_const]; simp

theorem norm_iteratedFDeriv_zero_fun (j : ℕ) (x : RealFourSpace) : ‖iteratedFDeriv ℝ j (fun _ : RealFourSpace => (0 : ℝ)) x‖ = 0 := by
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero]; simp
  | succ j => rw [iteratedFDeriv_succ_const]; simp

def chartRadius (K : ℝ) : ℝ := min (invTubeRadius ^ 2 / 20) (1 / (1000 * (|K| + 1)))

theorem chartRadius_pos (K : ℝ) : 0 < chartRadius K := by
  unfold chartRadius invTubeRadius; apply lt_min (by norm_num); positivity

theorem chartRadius_le_invTubeRadius_sq_div (K : ℝ) : chartRadius K ≤ invTubeRadius ^ 2 / 20 := min_le_left _ _
theorem chartRadius_le_inv_mul_abs_add_one (K : ℝ) : chartRadius K ≤ 1 / (1000 * (|K| + 1)) := min_le_right _ _
theorem chartRadius_le_inv_thousand (K : ℝ) : chartRadius K ≤ 1 / 1000 := (chartRadius_le_invTubeRadius_sq_div K).trans (by unfold invTubeRadius; norm_num)

def affineChartScales (r l ε : ℝ) : Fin 4 → ℝ := ![r, r / l, r, r / ε]
def affineChart (y : RealFourSpace) (r l ε : ℝ) (ξ : RealFourSpace) : RealFourSpace := y + diagonalCLM (affineChartScales r l ε) ξ
def affineChartInv (y : RealFourSpace) (r l ε : ℝ) (z : RealFourSpace) : RealFourSpace := diagonalCLM (fun i => (affineChartScales r l ε i)⁻¹) (z - y)
def constantFrameScales (r : ℝ) : Fin 4 → ℝ := ![2 / (3 * r), 1 / r, 2 / (3 * r), 1 / r]
def constantFrame (r : ℝ) : Frame := diagonalFrame fun i _ => constantFrameScales r i

theorem constantFrame_apply (r : ℝ) (x : RealFourSpace) : constantFrame r x = diagonalCLM (constantFrameScales r) := rfl
theorem fillingFrame_apply (l ε : ℝ) (x : RealFourSpace) : fillingFrame l ε x = diagonalCLM ![2 / 3, l⁻¹, 2 / 3, ε⁻¹] := rfl

theorem affineChartScales_ne_zero {r l ε : ℝ} (hr : 0 < r) (hl : 0 < l) (hε : 0 < ε) (i : Fin 4) : affineChartScales r l ε i ≠ 0 := by
  fin_cases i <;> simp [affineChartScales, hr.ne', hl.ne', hε.ne']

theorem constantFrameScales_ne_zero {r : ℝ} (hr : 0 < r) (i : Fin 4) : constantFrameScales r i ≠ 0 := by
  fin_cases i <;> simp [constantFrameScales] <;> positivity

theorem affineChart_apply (y : RealFourSpace) (r l ε : ℝ) (ξ : RealFourSpace) (i : Fin 4) :
    affineChart y r l ε ξ i = y i + affineChartScales r l ε i * ξ i := by simp [affineChart]

theorem affineChart_zero (y : RealFourSpace) (r l ε : ℝ) : affineChart y r l ε 0 = y := by simp [affineChart]

theorem contDiff_affineChart (y : RealFourSpace) (r l ε : ℝ) : ContDiff ℝ ∞ (affineChart y r l ε) :=
  contDiff_const.add (diagonalCLM (affineChartScales r l ε)).contDiff

theorem fderiv_affineChart (y : RealFourSpace) (r l ε : ℝ) (x : RealFourSpace) : fderiv ℝ (affineChart y r l ε) x = diagonalCLM (affineChartScales r l ε) :=
  ((diagonalCLM (affineChartScales r l ε)).hasFDerivAt.const_add y).fderiv

theorem affineChartInv_affineChart {r l ε : ℝ} (hr : 0 < r) (hl : 0 < l) (hε : 0 < ε) (y ξ : RealFourSpace) :
    affineChartInv y r l ε (affineChart y r l ε ξ) = ξ := by
  ext i; simp [affineChartInv, affineChart, affineChartScales_ne_zero hr hl hε i]

theorem frameChange_affineChart_eq_one {r l ε : ℝ} (hr : 0 < r) (hl : 0 < l) (hε : 0 < ε) (y x : RealFourSpace) :
    frameChange (constantFrame r) (fillingFrame l ε) (affineChart y r l ε) x = 1 := by
  have hC : ∀ i, (![2 / 3, l⁻¹, 2 / 3, ε⁻¹] : Fin 4 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> simp <;> positivity
  show (fillingFrame l ε (affineChart y r l ε x)).inverse ∘L fderiv ℝ (affineChart y r l ε) x ∘L constantFrame r x = 1
  rw [fderiv_affineChart, fillingFrame_apply, constantFrame_apply, diagonalCLM_inverse _ hC, diagonalCLM_comp, diagonalCLM_comp]
  ext v i
  fin_cases i <;> simp [affineChartScales, constantFrameScales] <;> field_simp

theorem constantFrame_isSmoothOn {r : ℝ} (hr : 0 < r) (U : Set RealFourSpace) (hU : IsOpen U) : (constantFrame r).IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => isInvertible_diagonalCLM _ (constantFrameScales_ne_zero hr)⟩

theorem constantFrame_frameBoundedOn {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 1000) (hC1 : 1 ≤ C) (hCr : 1 / r ≤ C)
    (S : Set RealFourSpace) : FrameBoundedOn (constantFrame r) S 12 C := by
  intro x _
  constructor
  · show ‖(constantFrame r x).inverse‖ ≤ C
    rw [constantFrame_apply, diagonalCLM_inverse _ (constantFrameScales_ne_zero hr)]
    refine (norm_diagonalCLM_le _ 1 zero_le_one fun i => ?_).trans hC1
    fin_cases i <;> simp [constantFrameScales] <;> rw [abs_le] <;> constructor <;> linarith
  · intro j _
    refine (norm_iteratedFDeriv_const_le (diagonalCLM (constantFrameScales r)) j x).trans ((norm_diagonalCLM_le _ (1 / r) (by positivity) fun i => ?_).trans hCr)
    have h3 : 2 / (3 * r) ≤ 1 / r := by
      rw [div_le_div_iff₀ (by positivity) hr]; nlinarith
    fin_cases i <;> simp only [constantFrameScales] <;> simp <;>
      first
      | (rw [abs_of_pos (by positivity)]; simpa using h3)
      | (rw [abs_of_pos (by positivity)])

end DiagonalAffineChart
end TubeModelGeometry
end MonopoleEquations
