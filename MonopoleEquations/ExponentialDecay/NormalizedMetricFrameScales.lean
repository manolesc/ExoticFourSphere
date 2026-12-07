import MonopoleEquations.ExponentialDecay.CoshQuotientDerivBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

def diagonalCLM (a : Fin 4 → ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => a i • piLpProj ℝ i

@[simp] theorem diagonalCLM_apply (a : Fin 4 → ℝ) (v : RealFourSpace) (k : Fin 4) : diagonalCLM a v k = a k * v k := by
  simp [diagonalCLM]

theorem diagonalCLM_eq_sum_smul_single (a : Fin 4 → ℝ) : diagonalCLM a = ∑ i, a i • diagonalCLM (Pi.single i 1) := by
  ext v k
  simp [Pi.single_apply]

theorem orthonormalFrame_eq_diagonalCLM (m : WarpedMetric) (y : RealFourSpace) : m.orthonormalFrame y = diagonalCLM (m.frameScales (planeComplexCoord y)) := rfl

theorem norm_diagonalCLM_le (a : Fin 4 → ℝ) : ‖diagonalCLM a‖ ≤ ∑ i, |a i| * ‖diagonalCLM (Pi.single i 1)‖ := by
  rw [diagonalCLM_eq_sum_smul_single]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_smul]

theorem inverse_diagonalCLM (a : Fin 4 → ℝ) (ha : ∀ i, a i ≠ 0) :
    (diagonalCLM a).inverse = diagonalCLM fun i => (a i)⁻¹ := by
  let E : RealFourSpace ≃L[ℝ] RealFourSpace := ContinuousLinearEquiv.equivOfInverse (diagonalCLM a) (diagonalCLM fun i => (a i)⁻¹)
    (fun v => by ext k; simp [ha]) (fun v => by ext k; simp [ha])
  have : diagonalCLM a = (E : RealFourSpace →L[ℝ] RealFourSpace) := rfl
  rw [this, ContinuousLinearMap.inverse_equiv]
  rfl

def normalizedMetricFrameScales (z₀ : ℂ) (i : Fin 4) (y : RealFourSpace) : ℝ := (normalizedHyperbolicProductMetric z₀).frameScales (planeComplexCoord y) i

theorem normalizedMetricFrameScales_zero (z₀ : ℂ) : normalizedMetricFrameScales z₀ 0 = fun _ => 1 := by funext y; simp [normalizedMetricFrameScales, WarpedMetric.frameScales, normalizedHyperbolicProductMetric]
theorem normalizedMetricFrameScales_two (z₀ : ℂ) : normalizedMetricFrameScales z₀ 2 = fun _ => 1 := by funext y; simp [normalizedMetricFrameScales, WarpedMetric.frameScales, normalizedHyperbolicProductMetric]
theorem normalizedMetricFrameScales_one (z₀ : ℂ) : normalizedMetricFrameScales z₀ 1 = fun y => Real.cosh z₀.re / Real.cosh (y 0) := by
  funext y; simp [normalizedMetricFrameScales, WarpedMetric.frameScales, normalizedHyperbolicProductMetric, planeComplexCoord]
theorem normalizedMetricFrameScales_three (z₀ : ℂ) : normalizedMetricFrameScales z₀ 3 = fun y => Real.cosh z₀.im / Real.cosh (y 2) := by
  funext y; simp [normalizedMetricFrameScales, WarpedMetric.frameScales, normalizedHyperbolicProductMetric, planeComplexCoord]

theorem contDiff_cosh_div_cosh_coord (a : ℝ) (k : Fin 4) : ContDiff ℝ ∞ (fun y : RealFourSpace => Real.cosh a / Real.cosh (y k)) :=
  contDiff_const.div (Real.contDiff_cosh.comp (EuclideanSpace.proj k : RealFourSpace →L[ℝ] ℝ).contDiff)
    fun y => (Real.cosh_pos _).ne'

theorem contDiff_normalizedMetricFrameScales (z₀ : ℂ) (i : Fin 4) : ContDiff ℝ ∞ (normalizedMetricFrameScales z₀ i) := by
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, normalizedMetricFrameScales_zero]; exact contDiff_const
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, normalizedMetricFrameScales_one]; exact contDiff_cosh_div_cosh_coord _ _
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, normalizedMetricFrameScales_two]; exact contDiff_const
  · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl, normalizedMetricFrameScales_three]; exact contDiff_cosh_div_cosh_coord _ _

theorem normalizedMetricFrameScales_pos (z₀ : ℂ) (i : Fin 4) (y : RealFourSpace) : 0 < normalizedMetricFrameScales z₀ i y := by
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, normalizedMetricFrameScales_zero]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, normalizedMetricFrameScales_one]; exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, normalizedMetricFrameScales_two]; norm_num
  · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl, normalizedMetricFrameScales_three]; exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem orthonormalFrame_normalized_eq_sum (z₀ : ℂ) : (normalizedHyperbolicProductMetric z₀).orthonormalFrame = ∑ i : Fin 4, fun y => normalizedMetricFrameScales z₀ i y • diagonalCLM (Pi.single i 1) := by
  funext y
  rw [Finset.sum_apply, orthonormalFrame_eq_diagonalCLM, diagonalCLM_eq_sum_smul_single]
  rfl

theorem orthonormalFrame_normalized_eq_fun_sum (z₀ : ℂ) : (normalizedHyperbolicProductMetric z₀).orthonormalFrame = fun y => ∑ i : Fin 4, normalizedMetricFrameScales z₀ i y • diagonalCLM (Pi.single i 1) := by
  funext y
  rw [orthonormalFrame_eq_diagonalCLM, diagonalCLM_eq_sum_smul_single]
  rfl

theorem contDiff_orthonormalFrame_normalized (z₀ : ℂ) : ContDiff ℝ ∞ (normalizedHyperbolicProductMetric z₀).orthonormalFrame := by
  rw [orthonormalFrame_normalized_eq_fun_sum]
  exact ContDiff.sum fun i _ => (contDiff_normalizedMetricFrameScales z₀ i).smul (contDiff_const (c := diagonalCLM (Pi.single i 1)))

theorem coframe_orthonormalFrame_normalized_eq (z₀ : ℂ) (y : RealFourSpace) : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.coframe y = diagonalCLM fun i => (normalizedMetricFrameScales z₀ i y)⁻¹ := by
  show ((normalizedHyperbolicProductMetric z₀).orthonormalFrame y).inverse = _
  rw [orthonormalFrame_eq_diagonalCLM]
  exact inverse_diagonalCLM _ fun i => (normalizedMetricFrameScales_pos z₀ i y).ne'

theorem continuous_coframe_orthonormalFrame_normalized (z₀ : ℂ) : Continuous (normalizedHyperbolicProductMetric z₀).orthonormalFrame.coframe := by
  have : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.coframe = fun y => ∑ i, (normalizedMetricFrameScales z₀ i y)⁻¹ • diagonalCLM (Pi.single i 1) := by
    funext y; rw [coframe_orthonormalFrame_normalized_eq, diagonalCLM_eq_sum_smul_single]
  rw [this]
  exact continuous_finsetSum _ fun i _ =>
    ((contDiff_normalizedMetricFrameScales z₀ i).continuous.inv₀ fun y => (normalizedMetricFrameScales_pos z₀ i y).ne').smul continuous_const

theorem norm_coordProj_le_one (k : Fin 4) : ‖(EuclideanSpace.proj k : RealFourSpace →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    simpa using PiLp.norm_apply_le y k

theorem exists_bound_iteratedFDeriv_cosh_div_cosh_coord (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (k : Fin 4) (y : RealFourSpace), |y k - a| ≤ 6 →
    ‖iteratedFDeriv ℝ j (fun y : RealFourSpace => Real.cosh a / Real.cosh (y k)) y‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedDeriv_cosh_div_cosh j
  refine ⟨M, hM0, fun a k y hy => ?_⟩
  have hf : (fun y : RealFourSpace => Real.cosh a / Real.cosh (y k)) =
      (fun s => Real.cosh a / Real.cosh s) ∘ (EuclideanSpace.proj k : RealFourSpace →L[ℝ] ℝ) := rfl
  have hc : ContDiff ℝ ∞ (fun s : ℝ => Real.cosh a / Real.cosh s) :=
    contDiff_const.div Real.contDiff_cosh fun s => (Real.cosh_pos _).ne'
  rw [hf, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hp : ∏ _i : Fin j, ‖(EuclideanSpace.proj k : RealFourSpace →L[ℝ] ℝ)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => norm_coordProj_le_one k
  calc |iteratedDeriv j (fun s => Real.cosh a / Real.cosh s) ((EuclideanSpace.proj k : RealFourSpace →L[ℝ] ℝ) y)| *
        ∏ _i : Fin j, ‖(EuclideanSpace.proj k : RealFourSpace →L[ℝ] ℝ)‖ ≤ M * 1 :=
        mul_le_mul (hM a _ (by simpa using hy)) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM0
    _ = M := mul_one M

end PolynomialPerturbationJets
end MonopoleEquations
