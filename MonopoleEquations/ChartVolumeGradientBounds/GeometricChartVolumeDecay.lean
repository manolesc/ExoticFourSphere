import MonopoleEquations.ChartVolumeGradientBounds.BaseDensityIntegralBound
import MonopoleEquations.NeckMetricEstimates.LIntegralProductFormulas
open scoped ContDiff Topology Real ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GeometricChartVolume

def baseDensity (a : DeformationData) (σ : ℝ) (z : ℂ) : ℝ := Real.exp ((a.constantData.baseData.baseData σ).logDensity z) * |(fderiv ℝ (a.constantData.baseData.baseData σ).coord z).det|

theorem geometricChart_apply_one (a : DeformationData) (s : ℝ) (x : RealFourSpace) : a.pathGeometricChart s x 1 = x 1 := by
  simp [DeformationData.pathGeometricChart, geometricChart]

theorem fullWidth_nonneg {C₁ : ℝ} (a : DeformationData) (ok : a.IsAdmissible C₁) (hL : 0 ≤ a.depth) : 0 ≤ a.constantData.fullWidth := by
  have h1 : 1 ≤ a.constantData.constants.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  have h2 : 0 ≤ a.constantData.gluing.depth := hL
  unfold BubblingData.fullWidth; linarith

theorem ofReal_volumeDensity_le_abs_det_mul_baseDensity {C₁ : ℝ} (a : DeformationData) (ok : a.IsAdmissible C₁) (hsmooth : SmoothnessCondition a) (hTh : DepthMapProperties a) (hSc : ScheduleProperties a)
    (hL : 0 ≤ a.depth) (s : ℝ) (x : RealFourSpace) (hxF : x ∈ a.innerRegion) (hz : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 = secondComplexCoordinate x)
    (hd : 0 < (fderiv ℝ (a.pathGeometricChart s) x).det) :
    ENNReal.ofReal ((a.pulledBackFrame s).volumeDensity x) ≤ ENNReal.ofReal |(fderiv ℝ (a.pathGeometricChart s) x).det| *
      ENNReal.ofReal (a.constant * baseDensity a (a.schedule s (BubblingData.height (a.pathGeometricChart s x))) (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 / BubblingData.height (a.pathGeometricChart s x) ^ 2) := by
  have hxU : x ∈ a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).2.1 hxF
  have hvol := (hsmooth.2.2.2 s x hxU).2
  obtain ⟨hah, hXX⟩ := (hTh s).2 x hxF
  have hMM : 0 ≤ a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by
    unfold BubblingData.widthAt BubblingData.widthOfDepth; exact mul_nonneg (fullWidth_nonneg a ok hL) (Real.exp_pos _).le
  have hZB' : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 ∈ a.constantData.gluing.cuspComplementBoundedLog := by rw [hz]; exact hxF.1
  have hσ : a.schedule s (BubblingData.height (a.pathGeometricChart s x)) ∈ Icc 0 (a.constantData.baseData.deformationTime + 1) := (hSc.2.2.2.2.2.2.2.2.2 s).2.2.1 _ |>.1
  have hgeo : (a.constantData.frame (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s x)))).volumeDensity (a.pathGeometricChart s x) ≤
      a.constant * baseDensity a (a.schedule s (BubblingData.height (a.pathGeometricChart s x))) (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 / BubblingData.height (a.pathGeometricChart s x) ^ 2 :=
    ok.geometricChartProperties.volumeDensity_bound (DeformationData.widthParameter s) _ hσ (a.pathGeometricChart s x) hZB' hah (by linarith)
  have hev : (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)).volumeDensity (a.pathGeometricChart s x) =
      (a.constantData.frame (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s x)))).volumeDensity (a.pathGeometricChart s x) := by
    simp only [Frame.volumeDensity, BubblingData.frameOfSchedule]
  rw [hvol, hev, abs_of_pos hd, ← ENNReal.ofReal_mul hd.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hgeo hd.le

theorem two_pi_mul_div_le_seven_mul_div (C CB t₀ b : ℝ) (hC : 0 ≤ C) (hCB : 0 ≤ CB) (ht : 1 ≤ t₀) (hb : 0 ≤ b) :
    2 * π * C * (CB / (1 + b)) / t₀ ≤ 7 * C * CB / (t₀ * (1 + b)) := by
  have ht0 : (0 : ℝ) < t₀ := by linarith
  have hb0 : (0 : ℝ) < 1 + b := by linarith
  have hX : 0 ≤ C * CB / (t₀ * (1 + b)) := div_nonneg (mul_nonneg hC hCB) (by positivity)
  rw [show 2 * π * C * (CB / (1 + b)) / t₀ = (2 * π) * (C * CB / (t₀ * (1 + b))) by field_simp,
    show 7 * C * CB / (t₀ * (1 + b)) = 7 * (C * CB / (t₀ * (1 + b))) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hX

theorem volumeDecayInGeometricChart_seven_mul {C₁ : ℝ} (a : DeformationData) (ok : a.IsAdmissible C₁) (hsmooth : SmoothnessCondition a) (hTh : DepthMapProperties a) (hSc : ScheduleProperties a)
    (hPI : LIntegralProductFormulas) (hκL : 1 ≤ a.constantData.kappa * √a.depth) (hL : 0 ≤ a.depth) : VolumeDecayInGeometricChart a (7 * a.constant * a.boundConstant) := by
  intro s t₀ b ht hb
  simp only []
  have hC : 1 ≤ a.constant := ok.constant_bounds.2.2.1
  have hCB : 1 ≤ a.boundConstant := ok.constant_bounds.1
  have hFU : a.innerRegion ⊆ a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).2.1
  have hUZ : ∀ x ∈ a.domainAwayFromTube, x ∈ chartCuspComplement a.constantData.gluing := fun x hx => hx.1.1
  have hsm : ∀ x ∈ a.domainAwayFromTube, ContDiffAt ℝ ∞ (a.pathGeometricChart s) x := fun x hx => ((hTh s).1 x hx).2.1.self_of_nhds
  have hD := measurableSet_innerRegion_inter_height_le a ok s t₀ b fun x hx => (hsm x hx).continuousAt
  have hy : 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter s) := (hSc.2.2.2.2.2.2.2.2.2 s).1
  have hdep := (ok.depth_estimate a.stepFunctions a.constantData.kappa hκL (by linarith [ok.constant_bounds.2.2.2.2.2.2.2.2.2])).2.2 _ hy
  obtain ⟨Ti, -, hTi⟩ := hdep.1
  refine ⟨hD, ?_⟩
  have hinj : InjOn (a.pathGeometricChart s) {x | x ∈ a.innerRegion ∧ secondComplexCoordinate x ∈ a.constantData.baseData.exceptionalSet ∧ x 1 ∈ Ico 0 (2 * π) ∧
      t₀ ≤ BubblingData.height (a.pathGeometricChart s x) ∧ b ≤ a.constantData.baseData.depth (secondComplexCoordinate x)} := by
    intro x hx x' hx' h
    have h1 : Ti (a.pathGeometricChart s x) = x := (hTi x (hUZ x (hFU hx.1))).1
    have h2 : Ti (a.pathGeometricChart s x') = x' := (hTi x' (hUZ x' (hFU hx'.1))).1
    rw [← h1, ← h2, h]
  have hz : ∀ x ∈ a.domainAwayFromTube, (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 = secondComplexCoordinate x := fun x hx => (hdep.2 x (hUZ x hx)).1
  have hdet : ∀ x ∈ a.domainAwayFromTube, 0 < (fderiv ℝ (a.pathGeometricChart s) x).det := fun x hx => (hdep.2 x (hUZ x hx)).2.2.1
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
    (fun x hx => ((hsm x (hFU hx.1)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun y => ENNReal.ofReal (a.constant * baseDensity a (a.schedule s (BubblingData.height y)) (realFourSpaceToComplexPair y).2 / BubblingData.height y ^ 2))
  have hE := lintegral_baseDensity_div_height_sq_le hPI a.constant a.boundConstant t₀ b (by linarith) (by linarith) ht hb a.constantData.baseData.exceptionalSet a.constantData.gluing.cuspComplement a.constantData.baseData.depth
    ok.baseGeometry.isOpen_cuspComplement ok.baseGeometry.measurableSet_fundamentalDomain.2.1 ok.baseGeometry.measurableSet_fundamentalDomain.1 ok.baseGeometry.contDiffOn_depth_contDiff_length_coeff.1.continuousOn (baseDensity a) (a.schedule s)
    (fun σ => ok.baseGeometry.lintegral_superlevel_bound σ b hb)
  refine le_trans (setLIntegral_mono' hD fun x hx =>
    ofReal_volumeDensity_le_abs_det_mul_baseDensity a ok hsmooth hTh hSc hL s x hx.1 (hz x (hFU hx.1)) (hdet x (hFU hx.1))) ?_
  rw [← hcov]
  refine le_trans (lintegral_mono_set ?_) (hE.trans (ENNReal.ofReal_le_ofReal
    (two_pi_mul_div_le_seven_mul_div a.constant a.boundConstant t₀ b (by linarith) (by linarith) ht hb)))
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨by rw [hz x (hFU hx.1)]; exact hx.2.1, by rw [hz x (hFU hx.1)]; exact hx.2.2.2.2, ?_, hx.2.2.2.1⟩
  rw [geometricChart_apply_one]; exact hx.2.2.1

end GeometricChartVolume

theorem volumeDecayInGeometricChart_holds [Fact SmoothnessConditionHolds] [Fact GeometricChartPropertiesHold] [Fact SchedulePropertiesHold] : UniformVolumeDecayInGeometricChart := by
  intro c κ CB Ks C C₁
  obtain ⟨A1, -, h1⟩ := (Fact.out : SmoothnessConditionHolds) c κ CB Ks C C₁
  obtain ⟨A2, -, h2⟩ := (Fact.out : GeometricChartPropertiesHold) c κ CB Ks C C₁
  obtain ⟨A3, -, h3⟩ := (Fact.out : SchedulePropertiesHold) c κ CB Ks C C₁
  refine ⟨7 * max 1 C * max 1 CB, ?_, fun R C₀ η θ => ?_⟩
  · have := le_max_left 1 C; have := le_max_left 1 CB; nlinarith
  filter_upwards [h1 R C₀ η θ, h2 R C₀ η θ, h3 R C₀ η θ] with R₁ g1 g2 g3
  filter_upwards [g1, g2, g3, eventually_ge_atTop ((1 / κ) ^ 2 + 1)] with L k1 k2 k3 hL a e1 e2 e3 e4 e5
    e6 e7 e8 e9 e10 e11 ok
  have hmC : max 1 C = a.constant := by rw [← e5]; exact max_eq_right ok.constant_bounds.2.2.1
  have hmB : max 1 CB = a.boundConstant := by rw [← e3]; exact max_eq_right ok.constant_bounds.1
  have hκ : 0 < a.constantData.kappa := ok.constant_bounds.2.2.2.2.2.2.2.2.1
  have hL0 : 0 ≤ a.depth := by rw [e11]; nlinarith
  have hκL : 1 ≤ a.constantData.kappa * √a.depth := by
    have hs : 1 / a.constantData.kappa ≤ √a.depth := by
      rw [show 1 / a.constantData.kappa = √((1 / a.constantData.kappa) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by rw [e2, e11]; linarith)
    calc (1 : ℝ) = a.constantData.kappa * (1 / a.constantData.kappa) := by field_simp
      _ ≤ a.constantData.kappa * √a.depth := mul_le_mul_of_nonneg_left hs hκ.le
  rw [hmC, hmB]
  exact GeometricChartVolume.volumeDecayInGeometricChart_seven_mul a ok (k1 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok)
    (k2 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok) (k3 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok)
    lIntegralProductFormulas_holds hκL hL0

instance instFactVolumeGrowthHolds [Fact SmoothnessConditionHolds] [Fact GeometricChartPropertiesHold] [Fact SchedulePropertiesHold] : Fact UniformVolumeDecayInGeometricChart :=
  ⟨volumeDecayInGeometricChart_holds⟩

end MonopoleEquations.BubbleGluing
