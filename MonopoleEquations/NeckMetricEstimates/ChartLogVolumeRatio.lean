import MonopoleEquations.NeckMetricEstimates.ScaledBlendedMetricDerivBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

variable {κ A CB r : ℝ}

theorem det_comp (f g : RealFourSpace →L[ℝ] RealFourSpace) : (f ∘L g).det = f.det * g.det :=
  LinearMap.det_comp (f : RealFourSpace →ₗ[ℝ] RealFourSpace) (g : RealFourSpace →ₗ[ℝ] RealFourSpace)

theorem hasUniformDerivBounds_scaledComplexSecondDerivMatrix [hL : Fact CoframeComplexSecondDerivCalculus] (hT : UniformScaledCoframeBounds κ A CB r) :
    HasUniformDerivBounds 12 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledComplexSecondDerivMatrix) := by
  obtain ⟨hth, hη, hu, ⟨c, hc, hlow⟩, hrest⟩ := hT
  exact ((hL.out.hasUniformDerivBounds 12 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledCoframe) (fun I => I.1.scaledPotential) c hc hth
      (fun I z hz v => (hlow I z hz v).1) hu).1).congr_eventuallyEq fun I z hz => ((hrest I).2 z hz).1

theorem mul_norm_le_norm_apply_of_coercive {H : RealFourSpace →L[ℝ] RealFourSpace} {c : ℝ} (hc : 0 < c) (h : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (v : RealFourSpace) :
    c * ‖v‖ ≤ ‖H v‖ := by
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | h0
  · rw [← h0]; simp
  · have h1 := (h v).trans (real_inner_le_norm _ _)
    nlinarith

def ChartPointPair (κ A CB r c : ℝ) : Type := {q : AdmissibleChart κ A CB r × (ℝ × RealFourSpace) // q.1.1.IsUniformlyPositiveOnImage c ∧ q.2 ∈ q.1.1.domain}

theorem chartLogVolumeRatio_eventually_eq_zero {I : ScaledChart} {z : ℝ × RealFourSpace} (hd : DifferentiableAt ℝ I.localChart z.2)
    (h : ∀ᶠ z' : ℝ × RealFourSpace in 𝓝 (I.exponent, I.localChart z.2), (I.baseChartData z.1).interpolationWeight z'.1 z'.2 = 0) : ∀ᶠ w in 𝓝 z, I.chartLogVolumeRatio w = 0 := by
  have h1 : ∀ᶠ y in 𝓝 (I.localChart z.2), (I.baseChartData z.1).interpolationWeight I.exponent y = 0 :=
    (((continuous_const.prodMk continuous_id).tendsto (I.localChart z.2))).eventually h
  have hc : ContinuousAt (fun w : ℝ × RealFourSpace => I.localChart w.2) z :=
    hd.continuousAt.comp continuous_snd.continuousAt
  filter_upwards [hc.eventually h1] with w hw
  show (I.baseChartData w.1).interpolationWeight I.exponent (I.localChart w.2) * _ = 0
  rw [ScaledCuspChart.baseChartData_interpolationWeight, ← ScaledCuspChart.baseChartData_interpolationWeight I z.1, hw, zero_mul]

theorem chartLogVolumeRatio_eq_log_abs_det {I : ScaledChart} (hr : 0 < I.scale) (ha : 0 < I.centerHeight) {w : ℝ × RealFourSpace} (hdet : (I.scaledComplexSecondDerivMatrix w).det ≠ 0) :
    I.chartLogVolumeRatio w = I.bubblingData.interpolationWeight I.exponent (I.chartMap w.2) * (ContinuousLinearMap.id ℝ ℝ) ((1 / 2 : ℝ) • Real.log |(I.scaledComplexSecondDerivMatrix w).det|) -
      I.bubblingData.interpolationWeight I.exponent (I.chartMap w.2) * I.scaledPotential w := by
  have hHl : I.scaledComplexSecondDerivMatrix w = I.scaling ∘L (I.baseChartData w.1).complexSecondDerivMatrix I.exponent 0 (I.localChart w.2) ∘L I.scaling := rfl
  have hd : (I.scaledComplexSecondDerivMatrix w).det = ((I.scale * I.centerHeight) * I.scale) ^ 2 * (((I.baseChartData w.1).complexSecondDerivMatrix I.exponent 0 (I.localChart w.2)).det *
      ((I.scale * I.centerHeight) * I.scale) ^ 2) := by
    rw [hHl, det_comp, det_comp, ScaledCuspChart.scaling_eq_diagonalCLM, det_diagonalCLM]
  have hK : ((I.baseChartData w.1).complexSecondDerivMatrix I.exponent 0 (I.localChart w.2)).det ≠ 0 := by
    intro h0; apply hdet; rw [hd, h0]; ring
  have hpos : 0 < (I.scale * I.centerHeight) * I.scale := by positivity
  show (I.baseChartData w.1).interpolationWeight I.exponent (I.localChart w.2) * (Real.log ((I.baseChartData w.1).complexSecondDerivMatrix I.exponent 0 (I.localChart w.2)).det / 2 -
    (I.baseChartData w.1).potential I.exponent 0 (I.localChart w.2)) = _
  rw [hd, ScaledCuspChart.baseChartData_interpolationWeight]
  simp only [ContinuousLinearMap.id_apply, smul_eq_mul]
  have hu : I.scaledPotential w = (I.baseChartData w.1).potential I.exponent 0 (I.localChart w.2) + 2 * Real.log (I.scale ^ 2 * I.centerHeight) := rfl
  rw [hu, abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    abs_of_pos (by positivity : (0 : ℝ) < ((I.scale * I.centerHeight) * I.scale) ^ 2), Real.log_abs, Real.log_pow,
    show (I.scale * I.centerHeight) * I.scale = I.scale ^ 2 * I.centerHeight by ring]
  have e : I.bubblingData.interpolationWeight I.exponent (I.chartMap w.2) = I.bubblingData.interpolationWeight I.exponent (BubblingData.baseMapLift I.complexChart (I.localChart w.2)) := rfl
  rw [e]; push_cast; ring

end ScaledChartComparisonBounds
end MonopoleEquations
