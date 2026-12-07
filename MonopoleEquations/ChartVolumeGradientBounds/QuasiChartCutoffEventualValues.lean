import MonopoleEquations.ChartVolumeGradientBounds.QuasiChartCutoffContinuity
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.QuasiChartCutoffs
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem cutoff_eventually_eq_zero_of_geometricCutoff (a : DeformationData) (s : ℝ) (x : RealFourSpace) (hΘ : ContinuousAt (a.pathGeometricChart s) x)
    (h : ∀ᶠ z in 𝓝 (a.pathGeometricChart s x), a.geometricCutoff s z = 0) : ∀ᶠ y in 𝓝 x, a.cutoff s y = 0 :=
  (Filter.Tendsto.eventually hΘ h).mono fun y hy => by simp only [DeformationData.cutoff, hy, mul_zero]

section
variable (a : DeformationData) {C₁ : ℝ} (hok : a.IsAdmissible C₁)
include hok

theorem dislocationCutoff_eventually_eq_one_of_frequently_ne (hL : 1 < a.depth) (p : ℝ) {x₀ : RealFourSpace} (hz : secondComplexCoordinate x₀ ∈ a.constantData.gluing.cuspComplement)
    (hk : ∃ᶠ y in 𝓝 x₀, a.constantData.neckCutoff p y ≠ 0) : ∀ᶠ y in 𝓝 x₀, a.dislocationCutoff p y = 1 := by
  have hb := continuousAt_baseDepth a hok hz
  have hb0 := baseDepth_nonneg a hok hz
  have hA : (1 : ℝ) ≤ a.constantData.constants.lengthOffset := hok.constant_bounds.2.2.2.2.2.2.2.1
  have hκ : 0 < a.constantData.kappa := hok.constant_bounds.2.2.2.2.2.2.2.2.1
  have hL' : 1 < a.constantData.gluing.depth := hL
  have hM := continuousAt_widthAt_of_mem_cuspComplement a hok hL p hz
  have hM0 := widthAt_pos a hok hL p x₀
  have hs : 0 < √a.constantData.gluing.depth := Real.sqrt_pos.mpr (by linarith)
  have hAb : 0 < a.constantData.constants.lengthOffset + a.constantData.baseDepth x₀ := by linarith
  have c1 : ContinuousAt (fun y => Real.log ((a.constantData.constants.lengthOffset + a.constantData.baseDepth y) / (a.constantData.kappa * √a.constantData.gluing.depth)) + 1) x₀ :=
    (((continuousAt_const.add hb).div_const _).log (div_pos hAb (mul_pos hκ hs)).ne').add continuousAt_const
  have c2 : ContinuousAt (fun y => Real.log (a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + a.constantData.baseDepth y)) + 1) x₀ :=
    ((continuousAt_const.div (continuousAt_const.add hb) hAb.ne').log
      (div_pos (mul_pos hκ (by linarith)) hAb).ne').add continuousAt_const
  have c3 : ContinuousAt (fun y => BubblingData.height y / a.constantData.widthAt p y / a.constantData.kappa - 1) x₀ :=
    (((continuousAt_height (x₀ := x₀)).div hM hM0.ne').div_const _).sub continuousAt_const
  have c4 : ContinuousAt (fun y => a.constantData.oppositeHeight p y / a.constantData.widthAt p y / a.constantData.kappa - 1) x₀ := by
    have : ContinuousAt (fun y => a.constantData.oppositeHeight p y) x₀ :=
      show ContinuousAt (fun y => a.constantData.widthAt p y - a.constantData.baseDepth y - BubblingData.height y) x₀ from (hM.sub hb).sub continuousAt_height
    exact ((this.div hM hM0.ne').div_const _).sub continuousAt_const
  have hk' : ∀ y, a.constantData.neckCutoff p y ≠ 0 → 0 < Real.log ((a.constantData.constants.lengthOffset + a.constantData.baseDepth y) / (a.constantData.kappa * √a.constantData.gluing.depth)) + 1 ∧
      0 < Real.log (a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + a.constantData.baseDepth y)) + 1 ∧ 0 < BubblingData.height y / a.constantData.widthAt p y / a.constantData.kappa - 1 ∧
      0 < a.constantData.oppositeHeight p y / a.constantData.widthAt p y / a.constantData.kappa - 1 := by
    intro y hy
    simp only [BubblingData.neckCutoff, BubblingData.depthCutoff, ne_eq, mul_eq_zero, not_or] at hy
    exact ⟨pos_of_smoothStep_ne_zero hy.1.1.1, pos_of_smoothStep_ne_zero hy.1.1.2, pos_of_smoothStep_ne_zero hy.1.2, pos_of_smoothStep_ne_zero hy.2⟩
  have e1 := eventually_lt_of_frequently_pos c1 (hk.mono fun y hy => (hk' y hy).1) (c := -1) (by norm_num)
  have e2 := eventually_lt_of_frequently_pos c2 (hk.mono fun y hy => (hk' y hy).2.1) (c := -1) (by norm_num)
  have e3 := eventually_lt_of_frequently_pos c3 (hk.mono fun y hy => (hk' y hy).2.2.1) (c := -1 / 4) (by norm_num)
  have e4 := eventually_lt_of_frequently_pos c4 (hk.mono fun y hy => (hk' y hy).2.2.2) (c := -1 / 4) (by norm_num)
  filter_upwards [e1, e2, e3, e4] with y h1 h2 h3 h4
  simp only [DeformationData.dislocationCutoff, DeformationData.lengthOffset, DeformationData.depth]
  have g3 : 4 * (BubblingData.height y / a.constantData.widthAt p y) / a.constantData.kappa - 2 = 4 * (BubblingData.height y / a.constantData.widthAt p y / a.constantData.kappa - 1) + 2 := by ring
  have hratio : 4 * (a.constantData.oppositeHeight p y / a.constantData.widthAt p y) / a.constantData.kappa - 2 =
    4 * (a.constantData.oppositeHeight p y / a.constantData.widthAt p y / a.constantData.kappa - 1) + 2 := by ring
  rw [g3, hratio, smoothStep_of_one_le (by linarith), smoothStep_of_one_le (by linarith), smoothStep_of_one_le (by linarith), smoothStep_of_one_le (by linarith)]
  norm_num

theorem seamCutoff_eventually_eq_one (hL : 1 < a.depth) {x₀ : RealFourSpace} (hz : secondComplexCoordinate x₀ ∈ a.constantData.gluing.cuspComplement) (h1 : a.depth ^ 3 / 2 < BubblingData.height x₀)
    (h2 : BubblingData.height x₀ < 2 * a.depth ^ (7 / 2 : ℝ)) (h3 : a.lengthOffset + a.constantData.baseDepth x₀ < a.depthThreshold) : ∀ᶠ y in 𝓝 x₀, a.seamCutoff y = 1 := by
  have hb := continuousAt_baseDepth a hok hz
  have hb0 := baseDepth_nonneg a hok hz
  have hA : (1 : ℝ) ≤ a.lengthOffset := hok.constant_bounds.2.2.2.2.2.2.2.1
  have hL0 : 0 < a.depth := by linarith
  have hL3 : 0 < a.depth ^ 3 := by positivity
  have ha0 : 0 < BubblingData.height x₀ := by linarith
  have hAb : 0 < a.lengthOffset + a.constantData.baseDepth x₀ := by linarith
  have hl2 := Real.log_two_lt_d9
  have k1 : Real.log (a.depth ^ 3 / 2) = 3 * Real.log a.depth - Real.log 2 := by
    rw [Real.log_div hL3.ne' (by norm_num), Real.log_pow]; norm_num
  have k2 : Real.log (2 * a.depth ^ (7 / 2 : ℝ)) = Real.log 2 + 7 / 2 * Real.log a.depth := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL0]
  have l1 := Real.log_lt_log (by positivity) h1
  have l2 := Real.log_lt_log ha0 h2
  have l3 := Real.log_lt_log hAb h3
  have c1 : ContinuousAt (fun y => Real.log (BubblingData.height y) - 3 * Real.log a.depth + 2) x₀ :=
    (((continuousAt_height (x₀ := x₀)).log ha0.ne').sub continuousAt_const).add continuousAt_const
  have c2 : ContinuousAt (fun y => 7 / 2 * Real.log a.depth + 2 - Real.log (BubblingData.height y)) x₀ :=
    continuousAt_const.sub ((continuousAt_height (x₀ := x₀)).log ha0.ne')
  have c3 : ContinuousAt (fun y => Real.log a.depthThreshold + 2 - Real.log (a.lengthOffset + a.constantData.baseDepth y)) x₀ :=
    continuousAt_const.sub ((continuousAt_const.add hb).log hAb.ne')
  have e1 := eventually_lt_of_lt c1 (c := 1) (by linarith)
  have e2 := eventually_lt_of_lt c2 (c := 1) (by linarith)
  have e3 := eventually_lt_of_lt c3 (c := 1) (by linarith)
  filter_upwards [e1, e2, e3] with y g1 g2 g3
  simp only [DeformationData.seamCutoff]
  rw [smoothStep_of_one_le g1.le, smoothStep_of_one_le g2.le, smoothStep_of_one_le g3.le]; norm_num

theorem interpolationWeight_eventually_eq_one_of_frequently_ne (hL : 1 < a.depth) (s : ℝ) (x : RealFourSpace) (hΘ : ContinuousAt (a.pathGeometricChart s) x)
    (hz : secondComplexCoordinate (a.pathGeometricChart s x) ∈ a.constantData.gluing.cuspComplement) (hpp : 4 / 6 ≤ s → DeformationData.widthParameter s = -1) (hfr : ∃ᶠ y in 𝓝 x, a.cutoff s y ≠ 0) :
    ∀ᶠ y in 𝓝 (a.pathGeometricChart s x), a.constantData.interpolationWeight (DeformationData.widthParameter s) y = 1 := by
  by_cases h46 : 4 / 6 ≤ s
  · rw [hpp h46]
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [BubblingData.interpolationWeight, BubblingData.parameterSwitch]
    rw [smoothStep_of_nonpos (by norm_num)]; ring
  · by_contra hne
    have hk : ∃ᶠ y in 𝓝 (a.pathGeometricChart s x), a.constantData.neckCutoff (DeformationData.widthParameter s) y ≠ 0 := by
      rw [Filter.not_eventually] at hne
      exact hne.mono fun y hy h => hy (by simp [BubblingData.interpolationWeight, h])
    have hw := dislocationCutoff_eventually_eq_one_of_frequently_ne a hok hL (DeformationData.widthParameter s) hz hk
    have h46' : s ≤ 4 / 6 := le_of_lt (not_le.mp h46)
    refine hfr ((cutoff_eventually_eq_zero_of_geometricCutoff a s x hΘ ?_).mono fun y hy h => h hy)
    filter_upwards [hw] with z hz
    simp only [DeformationData.geometricCutoff, if_pos h46', hz, sub_self, mul_zero]

end
end MonopoleEquations.QuasiChartCutoffs
