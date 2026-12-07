import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.QuasiChartCutoffs
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
theorem continuous_smoothStep : Continuous smoothStep := Real.smoothTransition.continuous
theorem pos_of_smoothStep_ne_zero {x : ℝ} (h : smoothStep x ≠ 0) : 0 < x := by
  by_contra h'; exact h (smoothStep_of_nonpos (not_lt.mp h'))

theorem secondComplexCoord_eq : secondComplexCoordinate = fun x : RealFourSpace => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
  funext x; apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]
theorem continuous_secondComplexCoord : Continuous secondComplexCoordinate := by
  rw [secondComplexCoord_eq]; fun_prop
theorem secondComplexCoord_geometricChart (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    secondComplexCoordinate (geometricChart c g be S cW y x) = secondComplexCoordinate x := by simp [geometricChart, secondComplexCoordinate, realFourSpaceToComplexPair]

def LargeScaleInequalities (L : ℝ) : Prop := 1 < L ∧ 4 * L ^ (1 / 5 : ℝ) ≤ L / 10 ^ 7 ∧ L ^ (1 / 10 : ℝ) ≤ L ^ (1 / 5 : ℝ) / 2 ∧
  4 * L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) ∧ 8 * L ^ (1 / 5 : ℝ) ≤ L ^ 3

theorem eventually_largeScaleInequalities : ∀ᶠ L in atTop, LargeScaleInequalities L := by
  have hu := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually_ge_atTop (4 * 10 ^ 7 : ℝ)
  filter_upwards [hu, eventually_gt_atTop (1 : ℝ)] with L hu hL
  have hL0 : 0 ≤ L := by linarith
  have ek : ∀ k : ℕ, L ^ ((1 / 20 : ℝ) * k) = (L ^ (1 / 20 : ℝ)) ^ k := fun k => by
    rw [Real.rpow_mul hL0, Real.rpow_natCast]
  have e10 : L ^ (1 / 10 : ℝ) = (L ^ (1 / 20 : ℝ)) ^ 2 := by rw [← ek]; norm_num
  have e5 : L ^ (1 / 5 : ℝ) = (L ^ (1 / 20 : ℝ)) ^ 4 := by rw [← ek]; norm_num
  have e4 : L ^ (1 / 4 : ℝ) = (L ^ (1 / 20 : ℝ)) ^ 5 := by rw [← ek]; norm_num
  have e1 : L = (L ^ (1 / 20 : ℝ)) ^ 20 := by rw [← ek]; norm_num
  set u := L ^ (1 / 20 : ℝ) with hu_def
  have hu1 : 1 ≤ u := by linarith
  have h4 : 0 < u ^ 4 := by positivity
  have h16 : u ≤ u ^ 16 := le_self_pow₀ hu1 (by norm_num)
  have h56 : u ≤ u ^ 56 := le_self_pow₀ hu1 (by norm_num)
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · rw [e5, e1]
    have : u ^ 20 = u ^ 4 * u ^ 16 := by ring
    rw [this]; rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [e10, e5]
    have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
    rw [this]; have : 2 ≤ u ^ 2 := by nlinarith
    nlinarith [pow_pos (by linarith : (0:ℝ) < u) 2]
  · rw [e5, e4]
    have : u ^ 5 = u ^ 4 * u := by ring
    rw [this]; nlinarith
  · rw [e5, e1]
    have : (u ^ 20) ^ 3 = u ^ 4 * u ^ 56 := by ring
    rw [this]; nlinarith

theorem eventually_lt_of_frequently_pos {f : RealFourSpace → ℝ} {x₀ : RealFourSpace} (hf : ContinuousAt f x₀) (hfr : ∃ᶠ y in 𝓝 x₀, 0 < f y)
    {c : ℝ} (hc : c < 0) : ∀ᶠ y in 𝓝 x₀, c < f y := by
  have h0 : 0 ≤ f x₀ := by
    by_contra h
    push_neg at h
    have hev : ∀ᶠ y in 𝓝 x₀, f y < 0 := Filter.Tendsto.eventually hf (gt_mem_nhds h)
    obtain ⟨y, h1, h2⟩ := (hfr.and_eventually hev).exists
    linarith
  exact Filter.Tendsto.eventually hf (lt_mem_nhds (by linarith))

theorem eventually_lt_of_lt {f : RealFourSpace → ℝ} {x₀ : RealFourSpace} (hf : ContinuousAt f x₀) {c : ℝ} (h : c < f x₀) :
    ∀ᶠ y in 𝓝 x₀, c < f y := Filter.Tendsto.eventually hf (lt_mem_nhds h)

theorem continuousAt_height {x₀ : RealFourSpace} : ContinuousAt BubblingData.height x₀ := by
  unfold BubblingData.height; fun_prop

section
variable (a : DeformationData) {C₁ : ℝ} (hok : a.IsAdmissible C₁)
include hok

theorem continuousAt_baseDepth {x₀ : RealFourSpace} (hz : secondComplexCoordinate x₀ ∈ a.constantData.gluing.cuspComplement) : ContinuousAt a.constantData.baseDepth x₀ := by
  have h1 : ContinuousAt a.constantData.baseData.depth (secondComplexCoordinate x₀) :=
    (hok.baseGeometry.contDiffOn_depth_contDiff_length_coeff.1.continuousOn).continuousAt (hok.baseGeometry.isOpen_cuspComplement.mem_nhds hz)
  exact h1.comp continuous_secondComplexCoord.continuousAt

theorem baseDepth_nonneg {x₀ : RealFourSpace} (hz : secondComplexCoordinate x₀ ∈ a.constantData.gluing.cuspComplement) : 0 ≤ a.constantData.baseDepth x₀ :=
  (hok.lowest_order_estimate.2.2.2 _ hz).2.1

theorem fullWidth_pos (hL : 1 < a.depth) : 0 < a.constantData.fullWidth := by
  have := hok.constant_bounds
  unfold BubblingData.fullWidth; have h1 : (1 : ℝ) ≤ a.lengthOffset := this.2.2.2.2.2.2.2.1
  unfold DeformationData.lengthOffset at h1; unfold DeformationData.depth at hL; linarith

theorem widthAt_pos (hL : 1 < a.depth) (p : ℝ) (x : RealFourSpace) : 0 < a.constantData.widthAt p x := by
  unfold BubblingData.widthAt BubblingData.widthOfDepth; exact mul_pos (fullWidth_pos a hok hL) (Real.exp_pos _)

theorem continuousAt_widthAt_of_mem_cuspComplement (hL : 1 < a.depth) (p : ℝ) {x₀ : RealFourSpace} (hz : secondComplexCoordinate x₀ ∈ a.constantData.gluing.cuspComplement) : ContinuousAt (a.constantData.widthAt p) x₀ := by
  have hb := continuousAt_baseDepth a hok hz
  have hb0 := baseDepth_nonneg a hok hz
  have hA : (1 : ℝ) ≤ a.constantData.constants.lengthOffset := hok.constant_bounds.2.2.2.2.2.2.2.1
  have hk : 0 < a.constantData.kappa := hok.constant_bounds.2.2.2.2.2.2.2.2.1
  have hL' : 1 < a.constantData.gluing.depth := hL
  have hne : a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + a.constantData.baseDepth x₀) ≠ 0 := by
    apply ne_of_gt; apply div_pos (mul_pos hk (by linarith)) (by linarith)
  unfold BubblingData.widthAt BubblingData.widthOfDepth
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.rexp
  apply ContinuousAt.mul continuousAt_const
  apply continuous_smoothStep.continuousAt.comp (f := fun x => Real.log (a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + a.constantData.baseDepth x)) / (Real.log a.constantData.gluing.depth / 2))
  apply ContinuousAt.div_const
  exact (continuousAt_const.div (continuousAt_const.add hb)
    (show a.constantData.constants.lengthOffset + a.constantData.baseDepth x₀ ≠ 0 from ne_of_gt (by linarith))).log hne

end
end MonopoleEquations.QuasiChartCutoffs
