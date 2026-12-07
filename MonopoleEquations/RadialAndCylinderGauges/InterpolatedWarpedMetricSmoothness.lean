import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace InterpolatedWarpedMetric
open PlanarFieldEquations

theorem radialCutoff_eq_one_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : radialCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem radialCutoff_eq_zero_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : radialCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem radialCutoff_nonneg (z : ℂ) : 0 ≤ radialCutoff z := Real.smoothTransition.nonneg _

theorem radialCutoff_le_one (z : ℂ) : radialCutoff z ≤ 1 := Real.smoothTransition.le_one _

theorem radialCutoff_neg (z : ℂ) : radialCutoff (-z) = radialCutoff z := by simp [radialCutoff]

theorem radialCutoff_negConj (z : ℂ) : radialCutoff (negConj z) = radialCutoff z := by simp [radialCutoff, negConj]

theorem eventually_norm_lt {z : ℂ} {r : ℝ} (h : ‖z‖ < r) : ∀ᶠ w in 𝓝 z, ‖w‖ < r :=
  (continuous_norm.tendsto z).eventually (gt_mem_nhds h)

theorem eventually_lt_norm {z : ℂ} {r : ℝ} (h : r < ‖z‖) : ∀ᶠ w in 𝓝 z, r < ‖w‖ :=
  (continuous_norm.tendsto z).eventually (lt_mem_nhds h)

theorem contDiff_radialCutoff : ContDiff ℝ ∞ radialCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h : radialCutoff =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_norm_lt (z := (0 : ℂ)) (r := 1 / 2) (by norm_num)] with w hw
      exact radialCutoff_eq_one_of_norm_le hw.le
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => 2 - 2 * ‖w‖) z := contDiffAt_const.sub (contDiffAt_const.mul h1)
    exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp z h2

def smoothLowerCutoff (a x : ℝ) : ℝ :=
  Real.smoothTransition (x / a - 1) * x + (1 - Real.smoothTransition (x / a - 1)) * a

theorem le_smoothLowerCutoff {a : ℝ} (ha : 0 < a) (x : ℝ) : a ≤ smoothLowerCutoff a x := by
  unfold smoothLowerCutoff
  have h0 := Real.smoothTransition.nonneg (x / a - 1)
  have h1 := Real.smoothTransition.le_one (x / a - 1)
  by_cases h : x / a - 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h]; simp
  · have : a < x := by
      push Not at h
      have := (lt_div_iff₀ ha).mp (by linarith : (1 : ℝ) < x / a)
      linarith
    nlinarith

theorem smoothLowerCutoff_eq_self {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ x) : smoothLowerCutoff a x = x := by
  unfold smoothLowerCutoff
  have : 1 ≤ x / a - 1 := by
    have := (le_div_iff₀ ha).mpr (by linarith : 2 * a ≤ x)
    linarith
  rw [Real.smoothTransition.one_of_one_le this]; ring

theorem contDiff_smoothLowerCutoff (a : ℝ) : ContDiff ℝ ∞ (smoothLowerCutoff a) := by
  unfold smoothLowerCutoff
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (x / a - 1)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.div_const a).sub contDiff_const)
  exact (hs.mul contDiff_id).add ((contDiff_const.sub hs).mul contDiff_const)

def smoothLog (a x : ℝ) : ℝ := Real.log (smoothLowerCutoff a x)

theorem contDiff_smoothLog {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (smoothLog a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contDiff_smoothLowerCutoff a).contDiffAt).log (by linarith [le_smoothLowerCutoff ha x])

theorem smoothLog_eq_log {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ x) : smoothLog a x = Real.log x := by
  rw [smoothLog, smoothLowerCutoff_eq_self ha hx]

def interpolatedCoshRe (p : ℝ × ℂ) : ℝ := 1 + (1 - (1 - p.1) * radialCutoff p.2) * (Real.cosh p.2.re - 1)
def interpolatedCoshIm (p : ℝ × ℂ) : ℝ := 1 + (1 - (1 - p.1) * radialCutoff p.2) * (Real.cosh p.2.im - 1)
def logInterpolatedCoshRe (p : ℝ × ℂ) : ℝ := smoothLog (1 / 2) (interpolatedCoshRe p)
def logInterpolatedCoshIm (p : ℝ × ℂ) : ℝ := smoothLog (1 / 2) (interpolatedCoshIm p)
def cutoffLogRadius (z : ℂ) : ℝ := radialCutoff z * (smoothLog (1 / 256) (‖z‖ ^ 2) / 2)
def coneExponentLogWeight (p : ℝ × ℂ) : ℝ := (coneExponent p.1 - 1) * cutoffLogRadius p.2

theorem contDiff_radialCutoff_snd : ContDiff ℝ ∞ (fun p : ℝ × ℂ => radialCutoff p.2) := contDiff_radialCutoff.comp contDiff_snd

theorem contDiff_interpolatedCoshRe : ContDiff ℝ ∞ interpolatedCoshRe := by
  unfold interpolatedCoshRe
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℂ => Real.cosh p.2.re) :=
    Real.contDiff_cosh.comp (Complex.reCLM.contDiff.comp contDiff_snd)
  exact contDiff_const.add ((contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul contDiff_radialCutoff_snd)).mul
    (hr.sub contDiff_const))

theorem contDiff_interpolatedCoshIm : ContDiff ℝ ∞ interpolatedCoshIm := by
  unfold interpolatedCoshIm
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℂ => Real.cosh p.2.im) :=
    Real.contDiff_cosh.comp (Complex.imCLM.contDiff.comp contDiff_snd)
  exact contDiff_const.add ((contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul contDiff_radialCutoff_snd)).mul
    (hr.sub contDiff_const))

theorem contDiff_logInterpolatedCoshRe : ContDiff ℝ ∞ logInterpolatedCoshRe := (contDiff_smoothLog (by norm_num)).comp contDiff_interpolatedCoshRe
theorem contDiff_logInterpolatedCoshIm : ContDiff ℝ ∞ logInterpolatedCoshIm := (contDiff_smoothLog (by norm_num)).comp contDiff_interpolatedCoshIm

theorem contDiff_cutoffLogRadius : ContDiff ℝ ∞ cutoffLogRadius := by
  unfold cutoffLogRadius
  exact contDiff_radialCutoff.mul (((contDiff_smoothLog (by norm_num)).comp (contDiff_norm_sq ℝ)).div_const 2)

theorem contDiff_coneExponentLogWeight : ContDiff ℝ ∞ coneExponentLogWeight := by
  unfold coneExponentLogWeight coneExponent
  exact (((contDiff_const.add contDiff_fst).div_const 3).sub contDiff_const).mul (contDiff_cutoffLogRadius.comp contDiff_snd)

theorem one_sub_mul_radialCutoff_nonneg_and_le_one {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    0 ≤ 1 - (1 - τ) * radialCutoff z ∧ 1 - (1 - τ) * radialCutoff z ≤ 1 := by
  obtain ⟨h0, h1⟩ := hτ
  have := radialCutoff_nonneg z
  have := radialCutoff_le_one z
  constructor <;> nlinarith

theorem one_le_firstFiberWarp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 1 ≤ (warpedMetric τ).firstFiberWarp z := by
  obtain ⟨a0, a1⟩ := one_sub_mul_radialCutoff_nonneg_and_le_one hτ z
  have := Real.one_le_cosh z.re
  show 1 ≤ 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.re - 1)
  nlinarith

theorem one_le_secondFiberWarp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 1 ≤ (warpedMetric τ).secondFiberWarp z := by
  obtain ⟨a0, a1⟩ := one_sub_mul_radialCutoff_nonneg_and_le_one hτ z
  have := Real.one_le_cosh z.im
  show 1 ≤ 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.im - 1)
  nlinarith

theorem firstFiberWarp_le_cosh_re {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : (warpedMetric τ).firstFiberWarp z ≤ Real.cosh z.re := by
  obtain ⟨a0, a1⟩ := one_sub_mul_radialCutoff_nonneg_and_le_one hτ z
  have := Real.one_le_cosh z.re
  show 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.re - 1) ≤ _
  nlinarith

theorem secondFiberWarp_le_cosh_im {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : (warpedMetric τ).secondFiberWarp z ≤ Real.cosh z.im := by
  obtain ⟨a0, a1⟩ := one_sub_mul_radialCutoff_nonneg_and_le_one hτ z
  have := Real.one_le_cosh z.im
  show 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.im - 1) ≤ _
  nlinarith

theorem fiberWarpProduct_le_coshWeight {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : (warpedMetric τ).fiberWarpProduct z ≤ coshWeight z :=
  mul_le_mul (firstFiberWarp_le_cosh_re hτ z) (secondFiberWarp_le_cosh_im hτ z) (by linarith [one_le_secondFiberWarp hτ z]) (Real.cosh_pos _).le

theorem one_le_fiberWarpProduct {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 1 ≤ (warpedMetric τ).fiberWarpProduct z := by
  have := one_le_firstFiberWarp hτ z; have := one_le_secondFiberWarp hτ z
  show 1 ≤ (warpedMetric τ).firstFiberWarp z * (warpedMetric τ).secondFiberWarp z
  nlinarith

theorem logFirstFiberWarp_eq {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : logFirstFiberWarp (warpedMetric τ) = fun z => logInterpolatedCoshRe (τ, z) := by
  funext z
  show Real.log ((warpedMetric τ).firstFiberWarp z) = smoothLog (1 / 2) (interpolatedCoshRe (τ, z))
  rw [smoothLog_eq_log (by norm_num) (by have h := one_le_firstFiberWarp hτ z; change 1 ≤ interpolatedCoshRe (τ, z) at h; linarith : 2 * (1 / 2 : ℝ) ≤ interpolatedCoshRe (τ, z))]
  rfl

theorem logSecondFiberWarp_eq {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : logSecondFiberWarp (warpedMetric τ) = fun z => logInterpolatedCoshIm (τ, z) := by
  funext z
  show Real.log ((warpedMetric τ).secondFiberWarp z) = smoothLog (1 / 2) (interpolatedCoshIm (τ, z))
  rw [smoothLog_eq_log (by norm_num) (by have h := one_le_secondFiberWarp hτ z; change 1 ≤ interpolatedCoshIm (τ, z) at h; linarith : 2 * (1 / 2 : ℝ) ≤ interpolatedCoshIm (τ, z))]
  rfl

theorem logConformalFactor_eq_coneExponentLogWeight (τ : ℝ) {w : ℂ} (hw : 1 / 10 < ‖w‖) : (warpedMetric τ).logConformalFactor w = coneExponentLogWeight (τ, w) := by
  have h2 : 2 * (1 / 256 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
  show (coneExponent τ - 1) * radialCutoff w * Real.log ‖w‖ = (coneExponent τ - 1) * (radialCutoff w * (smoothLog (1 / 256) (‖w‖ ^ 2) / 2))
  rw [smoothLog_eq_log (by norm_num) h2, Real.log_pow]
  push_cast
  ring

theorem logConformalFactor_eventuallyEq (τ : ℝ) {z : ℂ} (hz : 1 / 10 < ‖z‖) : (warpedMetric τ).logConformalFactor =ᶠ[𝓝 z] fun w => coneExponentLogWeight (τ, w) := by
  filter_upwards [eventually_lt_norm hz] with w hw using logConformalFactor_eq_coneExponentLogWeight τ hw

theorem logConformalFactor_eq_of_norm_le_half (τ : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : (warpedMetric τ).logConformalFactor w = (coneExponent τ - 1) * Real.log ‖w‖ := by
  show (coneExponent τ - 1) * radialCutoff w * Real.log ‖w‖ = _
  rw [radialCutoff_eq_one_of_norm_le hw, mul_one]

theorem firstFiberWarp_eq_of_norm_le_half (τ : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : (warpedMetric τ).firstFiberWarp w = 1 + τ * (Real.cosh w.re - 1) := by
  show 1 + (1 - (1 - τ) * radialCutoff w) * (Real.cosh w.re - 1) = _
  rw [radialCutoff_eq_one_of_norm_le hw]; ring

theorem secondFiberWarp_eq_of_norm_le_half (τ : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : (warpedMetric τ).secondFiberWarp w = 1 + τ * (Real.cosh w.im - 1) := by
  show 1 + (1 - (1 - τ) * radialCutoff w) * (Real.cosh w.im - 1) = _
  rw [radialCutoff_eq_one_of_norm_le hw]; ring

theorem logConformalFactor_eq_zero_of_one_le_norm (τ : ℝ) {w : ℂ} (hw : 1 ≤ ‖w‖) : (warpedMetric τ).logConformalFactor w = 0 := by
  show (coneExponent τ - 1) * radialCutoff w * Real.log ‖w‖ = 0
  rw [radialCutoff_eq_zero_of_one_le_norm hw]; ring

theorem firstFiberWarp_eq_cosh_of_one_le_norm (τ : ℝ) {w : ℂ} (hw : 1 ≤ ‖w‖) : (warpedMetric τ).firstFiberWarp w = Real.cosh w.re := by
  show 1 + (1 - (1 - τ) * radialCutoff w) * (Real.cosh w.re - 1) = _
  rw [radialCutoff_eq_zero_of_one_le_norm hw]; ring

theorem secondFiberWarp_eq_cosh_of_one_le_norm (τ : ℝ) {w : ℂ} (hw : 1 ≤ ‖w‖) : (warpedMetric τ).secondFiberWarp w = Real.cosh w.im := by
  show 1 + (1 - (1 - τ) * radialCutoff w) * (Real.cosh w.im - 1) = _
  rw [radialCutoff_eq_zero_of_one_le_norm hw]; ring

theorem warpedMetric_logConformalFactor_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 0 ≤ (warpedMetric τ).logConformalFactor z := by
  show 0 ≤ (coneExponent τ - 1) * radialCutoff z * Real.log ‖z‖
  by_cases h : ‖z‖ ≤ 1
  · have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h
    have hk : coneExponent τ - 1 ≤ 0 := by unfold coneExponent; linarith [hτ.2]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hk (radialCutoff_nonneg z)) hl
  · rw [radialCutoff_eq_zero_of_one_le_norm (by linarith)]; simp

theorem warpedMetric_logConformalFactor_neg (τ : ℝ) (z : ℂ) : (warpedMetric τ).logConformalFactor (-z) = (warpedMetric τ).logConformalFactor z := by
  show (coneExponent τ - 1) * radialCutoff (-z) * Real.log ‖-z‖ = (coneExponent τ - 1) * radialCutoff z * Real.log ‖z‖
  rw [radialCutoff_neg, norm_neg]

theorem warpedMetric_firstFiberWarp_neg (τ : ℝ) (z : ℂ) : (warpedMetric τ).firstFiberWarp (-z) = (warpedMetric τ).firstFiberWarp z := by
  show 1 + (1 - (1 - τ) * radialCutoff (-z)) * (Real.cosh (-z).re - 1) = 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.re - 1)
  rw [radialCutoff_neg, Complex.neg_re, Real.cosh_neg]

theorem warpedMetric_secondFiberWarp_neg (τ : ℝ) (z : ℂ) : (warpedMetric τ).secondFiberWarp (-z) = (warpedMetric τ).secondFiberWarp z := by
  show 1 + (1 - (1 - τ) * radialCutoff (-z)) * (Real.cosh (-z).im - 1) = 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.im - 1)
  rw [radialCutoff_neg, Complex.neg_im, Real.cosh_neg]

theorem warpedMetric_logConformalFactor_negConj (τ : ℝ) (z : ℂ) : (warpedMetric τ).logConformalFactor (negConj z) = (warpedMetric τ).logConformalFactor z := by
  show (coneExponent τ - 1) * radialCutoff (negConj z) * Real.log ‖negConj z‖ = (coneExponent τ - 1) * radialCutoff z * Real.log ‖z‖
  rw [radialCutoff_negConj]; simp [negConj]

theorem warpedMetric_firstFiberWarp_negConj (τ : ℝ) (z : ℂ) : (warpedMetric τ).firstFiberWarp (negConj z) = (warpedMetric τ).firstFiberWarp z := by
  show 1 + (1 - (1 - τ) * radialCutoff (negConj z)) * (Real.cosh (negConj z).re - 1) = 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.re - 1)
  rw [radialCutoff_negConj]; simp [negConj]

theorem warpedMetric_secondFiberWarp_negConj (τ : ℝ) (z : ℂ) : (warpedMetric τ).secondFiberWarp (negConj z) = (warpedMetric τ).secondFiberWarp z := by
  show 1 + (1 - (1 - τ) * radialCutoff (negConj z)) * (Real.cosh (negConj z).im - 1) = 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.im - 1)
  rw [radialCutoff_negConj]; simp [negConj]

theorem exp_logConformalFactor_of_norm_le_half (τ : ℝ) {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ ≤ 1 / 2) :
    Real.exp ((warpedMetric τ).logConformalFactor z) = ‖z‖ ^ (coneExponent τ - 1) := by
  rw [logConformalFactor_eq_of_norm_le_half τ h, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm]

theorem warpedMetric_one : warpedMetric 1 = hyperbolicPlaneProductMetric := by
  show WarpedMetric.mk _ _ _ = WarpedMetric.mk _ _ _
  congr 1 <;> funext z
  · simp only [coneExponent]; norm_num
  · simp
  · simp

theorem contDiffAt_log_norm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) z :=
  (contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz)

theorem contDiffOn_logConformalFactor (τ : ℝ) : ContDiffOn ℝ ∞ (warpedMetric τ).logConformalFactor puncturedPlane := fun z hz =>
  ((contDiffAt_const.mul contDiff_radialCutoff.contDiffAt).mul
    (contDiffAt_log_norm (Set.mem_compl_singleton_iff.mp hz))).contDiffWithinAt

theorem contDiff_firstFiberWarp (τ : ℝ) : ContDiff ℝ ∞ (warpedMetric τ).firstFiberWarp := contDiff_interpolatedCoshRe.comp (contDiff_const.prodMk contDiff_id)
theorem contDiff_secondFiberWarp (τ : ℝ) : ContDiff ℝ ∞ (warpedMetric τ).secondFiberWarp := contDiff_interpolatedCoshIm.comp (contDiff_const.prodMk contDiff_id)

theorem warpedMetric_isSmoothPositiveOn_puncturedPlane {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane where
  isOpen := isOpen_compl_singleton
  contDiffOn_logConformalFactor := contDiffOn_logConformalFactor τ
  contDiffOn_firstFiberWarp := (contDiff_firstFiberWarp τ).contDiffOn
  contDiffOn_secondFiberWarp := (contDiff_secondFiberWarp τ).contDiffOn
  fiberWarps_pos z _ := ⟨by linarith [one_le_firstFiberWarp hτ z], by linarith [one_le_secondFiberWarp hτ z]⟩

theorem hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ where
  isOpen := isOpen_univ
  contDiffOn_logConformalFactor := contDiffOn_const
  contDiffOn_firstFiberWarp := (Real.contDiff_cosh.comp Complex.reCLM.contDiff).contDiffOn
  contDiffOn_secondFiberWarp := (Real.contDiff_cosh.comp Complex.imCLM.contDiff).contDiffOn
  fiberWarps_pos _ _ := ⟨Real.cosh_pos _, Real.cosh_pos _⟩

theorem contDiffOn_warpedMetric_components : ContDiffOn ℝ ∞
    (fun p : ℝ × ℂ => ((warpedMetric p.1).logConformalFactor p.2, (warpedMetric p.1).firstFiberWarp p.2, (warpedMetric p.1).secondFiberWarp p.2)) (Set.univ ×ˢ puncturedPlane) := by
  intro p hp
  have hz : p.2 ≠ 0 := Set.mem_compl_singleton_iff.mp hp.2
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (coneExponent p.1 - 1) * radialCutoff p.2 * Real.log ‖p.2‖) p := by
    unfold coneExponent
    exact ((((contDiffAt_const.add contDiffAt_fst).div_const 3).sub contDiffAt_const).mul
      contDiff_radialCutoff_snd.contDiffAt).mul ((contDiffAt_log_norm hz).comp p contDiffAt_snd)
  exact (hs.prodMk (contDiff_interpolatedCoshRe.contDiffAt.prodMk contDiff_interpolatedCoshIm.contDiffAt)).contDiffWithinAt

end InterpolatedWarpedMetric
end MonopoleEquations
