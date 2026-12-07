import MonopoleEquations.CollarDepthCharts.DepthAndGeometricChartDefs
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.SmoothBumpPrimitive
open MonopoleEquations.BubbleGluing

def transitionWidth : ℝ := 1 / 10 ^ 7
lemma transitionWidth_pos : 0 < transitionWidth := by norm_num [transitionWidth]

def unitIntervalBump (s : ℝ) : ℝ := Real.smoothTransition (s / transitionWidth) * Real.smoothTransition ((1 - s) / transitionWidth)

lemma contDiff_unitIntervalBump : ContDiff ℝ ∞ unitIntervalBump := by
  unfold unitIntervalBump
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

lemma continuous_unitIntervalBump : Continuous unitIntervalBump := contDiff_unitIntervalBump.continuous

lemma unitIntervalBump_nonneg (s : ℝ) : 0 ≤ unitIntervalBump s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma unitIntervalBump_le_one (s : ℝ) : unitIntervalBump s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma unitIntervalBump_of_nonpos {s : ℝ} (h : s ≤ 0) : unitIntervalBump s = 0 := by
  unfold unitIntervalBump
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h transitionWidth_pos.le), zero_mul]

lemma unitIntervalBump_of_one_le {s : ℝ} (h : 1 ≤ s) : unitIntervalBump s = 0 := by
  unfold unitIntervalBump
  rw [Real.smoothTransition.zero_of_nonpos (x := (1 - s) / transitionWidth)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) transitionWidth_pos.le), mul_zero]

lemma unitIntervalBump_eq_one_of_mem {s : ℝ} (h1 : transitionWidth ≤ s) (h2 : s ≤ 1 - transitionWidth) : unitIntervalBump s = 1 := by
  unfold unitIntervalBump
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ transitionWidth_pos).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ transitionWidth_pos).2 (by linarith)), mul_one]

def bumpPrimitive (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, unitIntervalBump s

lemma hasDerivAt_bumpPrimitive (t : ℝ) : HasDerivAt bumpPrimitive (unitIntervalBump t) t := (continuous_unitIntervalBump.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma contDiff_bumpPrimitive : ContDiff ℝ ∞ bumpPrimitive := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_bumpPrimitive t).differentiableAt, ?_⟩
  rw [show deriv bumpPrimitive = unitIntervalBump from funext fun t => (hasDerivAt_bumpPrimitive t).deriv]
  exact contDiff_unitIntervalBump

lemma bumpPrimitive_of_nonpos {t : ℝ} (h : t ≤ 0) : bumpPrimitive t = 0 := by
  unfold bumpPrimitive
  rw [intervalIntegral.integral_symm]
  have : ∫ s in t..0, unitIntervalBump s = ∫ s in t..0, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h] at hs
    exact unitIntervalBump_of_nonpos hs.2
  rw [this]; simp

lemma bumpPrimitive_of_one_le {t : ℝ} (h : 1 ≤ t) : bumpPrimitive t = bumpPrimitive 1 := by
  unfold bumpPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (continuous_unitIntervalBump.intervalIntegrable _ _)
    (continuous_unitIntervalBump.intervalIntegrable _ _)]
  have : ∫ s in (1 : ℝ)..t, unitIntervalBump s = ∫ s in (1 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h] at hs
    exact unitIntervalBump_of_one_le hs.1
  rw [this]; simp

lemma one_sub_two_mul_transitionWidth_le_bumpPrimitive_one : 1 - 2 * transitionWidth ≤ bumpPrimitive 1 := by
  unfold bumpPrimitive
  have i : ∀ a b : ℝ, IntervalIntegrable unitIntervalBump MeasureTheory.volume a b :=
    fun a b => continuous_unitIntervalBump.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 transitionWidth) (i transitionWidth 1),
    ← intervalIntegral.integral_add_adjacent_intervals (i transitionWidth (1 - transitionWidth)) (i (1 - transitionWidth) 1)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..transitionWidth, unitIntervalBump s :=
    intervalIntegral.integral_nonneg transitionWidth_pos.le fun s _ => unitIntervalBump_nonneg s
  have h3 : 0 ≤ ∫ s in (1 - transitionWidth)..1, unitIntervalBump s :=
    intervalIntegral.integral_nonneg (by linarith [transitionWidth_pos]) fun s _ => unitIntervalBump_nonneg s
  have h2 : ∫ s in transitionWidth..(1 - transitionWidth), unitIntervalBump s = ∫ s in transitionWidth..(1 - transitionWidth), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by norm_num [transitionWidth])] at hs
    exact unitIntervalBump_eq_one_of_mem hs.1 hs.2
  rw [h2, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

lemma bumpPrimitive_one_pos : 0 < bumpPrimitive 1 := by have := one_sub_two_mul_transitionWidth_le_bumpPrimitive_one; norm_num [transitionWidth] at this ⊢; linarith

def normalizedBumpPrimitive (t : ℝ) : ℝ := bumpPrimitive t / bumpPrimitive 1

lemma deriv_normalizedBumpPrimitive (t : ℝ) : deriv normalizedBumpPrimitive t = unitIntervalBump t / bumpPrimitive 1 := ((hasDerivAt_bumpPrimitive t).div_const (bumpPrimitive 1)).deriv

lemma deriv_normalizedBumpPrimitive_le (t : ℝ) : deriv normalizedBumpPrimitive t ≤ 1 + 1 / 10 ^ 6 := by
  rw [deriv_normalizedBumpPrimitive, div_le_iff₀ bumpPrimitive_one_pos]
  have := one_sub_two_mul_transitionWidth_le_bumpPrimitive_one
  have := unitIntervalBump_le_one t
  norm_num [transitionWidth] at *
  nlinarith

def vanishingScale : ℝ := 5 / 10 ^ 6
def smoothlyVanishingIdentity (t : ℝ) : ℝ := t * Real.smoothTransition ((t - vanishingScale) / vanishingScale)
def reflectedCutoffSum (t : ℝ) : ℝ := smoothlyVanishingIdentity t + (1 - t) - smoothlyVanishingIdentity (1 - t)

lemma vanishingScale_pos : 0 < vanishingScale := by norm_num [vanishingScale]

lemma smoothlyVanishingIdentity_eq_zero_of_le {t : ℝ} (h : t ≤ vanishingScale) : smoothlyVanishingIdentity t = 0 := by
  unfold smoothlyVanishingIdentity
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) vanishingScale_pos.le),
    mul_zero]

lemma smoothlyVanishingIdentity_eq_self_of_two_mul_le {t : ℝ} (h : 2 * vanishingScale ≤ t) : smoothlyVanishingIdentity t = t := by
  unfold smoothlyVanishingIdentity
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ vanishingScale_pos).2 (by linarith)), mul_one]

lemma smoothlyVanishingIdentity_nonneg (t : ℝ) : 0 ≤ smoothlyVanishingIdentity t := by
  rcases le_or_gt t vanishingScale with h | h
  · rw [smoothlyVanishingIdentity_eq_zero_of_le h]
  · exact mul_nonneg (by linarith [vanishingScale_pos]) (Real.smoothTransition.nonneg _)

lemma smoothlyVanishingIdentity_monotone : Monotone smoothlyVanishingIdentity := by
  intro x y hxy
  rcases le_or_gt x vanishingScale with h | h
  · rw [smoothlyVanishingIdentity_eq_zero_of_le h]; exact smoothlyVanishingIdentity_nonneg y
  · exact mul_le_mul hxy (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) vanishingScale_pos.le))
      (Real.smoothTransition.nonneg _) (by linarith [vanishingScale_pos])

lemma contDiff_smoothlyVanishingIdentity : ContDiff ℝ ∞ smoothlyVanishingIdentity := by
  unfold smoothlyVanishingIdentity
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

lemma reflectedCutoffSum_eq_of_le_half {t : ℝ} (h : t ≤ 1 / 2) : reflectedCutoffSum t = smoothlyVanishingIdentity t := by
  unfold reflectedCutoffSum; rw [smoothlyVanishingIdentity_eq_self_of_two_mul_le (t := 1 - t) (by norm_num [vanishingScale] at *; linarith)]; ring

lemma reflectedCutoffSum_eq_of_half_le {t : ℝ} (h : 1 / 2 ≤ t) : reflectedCutoffSum t = 1 - smoothlyVanishingIdentity (1 - t) := by
  unfold reflectedCutoffSum; rw [smoothlyVanishingIdentity_eq_self_of_two_mul_le (t := t) (by norm_num [vanishingScale] at *; linarith)]; ring

lemma reflectedCutoffSum_monotone : Monotone reflectedCutoffSum := by
  have lo : ∀ x y, x ≤ y → y ≤ 1 / 2 → reflectedCutoffSum x ≤ reflectedCutoffSum y := fun x y hxy hy => by
    rw [reflectedCutoffSum_eq_of_le_half (hxy.trans hy), reflectedCutoffSum_eq_of_le_half hy]; exact smoothlyVanishingIdentity_monotone hxy
  have hi : ∀ x y, x ≤ y → 1 / 2 ≤ x → reflectedCutoffSum x ≤ reflectedCutoffSum y := fun x y hxy hx => by
    rw [reflectedCutoffSum_eq_of_half_le hx, reflectedCutoffSum_eq_of_half_le (hx.trans hxy)]; linarith [smoothlyVanishingIdentity_monotone (show 1 - y ≤ 1 - x by linarith)]
  intro x y hxy
  rcases le_or_gt y (1 / 2) with hy | hy
  · exact lo x y hxy hy
  rcases le_or_gt (1 / 2) x with hx | hx
  · exact hi x y hxy hx
  exact (lo x (1 / 2) hx.le le_rfl).trans (hi (1 / 2) y hy.le le_rfl)

end MonopoleEquations.SmoothBumpPrimitive
