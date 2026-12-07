import MonopoleEquations.CollarDepthCharts.CutoffLogNormBounds
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

theorem horizontalPosDepth_eq (c : ConstantChoice) (g : GluingData) (w : ℂ) :
    horizontalPosDepth c g w = 3 * g.depth + logNorm (cutoffOneSubAtThreePoints w) - smoothRamp c.initialDepth (2 * logNorm w) / 2 := by
  rw [horizontalPosDepth, rampedDepthCorrection_horizontalDeck]; ring

theorem horizontalNegDepth_eq (c : ConstantChoice) (g : GluingData) (u : ℂ) :
    horizontalNegDepth c g u = g.depth - logNorm (cutoffOneSubAtThreePoints (g.normalizedBaseCoord u)⁻¹) - smoothRamp c.initialDepth (2 * logNorm (g.normalizedBaseCoord u)) / 2 := by
  rw [horizontalNegDepth, rampedDepthCorrection_horizontalNeg, logNorm_twistedBaseCoord]; ring

theorem contDiffAt_localCoordAtOne {w : ℂ} (h : w + 1 ≠ 0) : ContDiffAt ℝ ∞ localCoordAtOne w := by
  have : ContDiffAt ℂ ∞ (fun w : ℂ => 2 * (w - 1) / (w + 1)) w :=
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div
      (contDiffAt_id.add contDiffAt_const) h
  exact this.restrict_scalars ℝ

theorem contDiffAt_horizontalNegBaseCoord (g : GluingData) {ζ : ℂ} (h : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0) : ContDiffAt ℝ ∞ g.horizontalNegBaseCoord ζ := by
  have hF : ContDiffAt ℂ ∞ (fun y : ℂ => (2 * y - (g.expNegDepth : ℂ) ^ 2) / (2 * y + (g.expNegDepth : ℂ) ^ 2))
      (Complex.conjCLE ζ) :=
    ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).div
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) (by simpa using h)
  have e : g.horizontalNegBaseCoord = (fun y : ℂ => (2 * y - (g.expNegDepth : ℂ) ^ 2) / (2 * y + (g.expNegDepth : ℂ) ^ 2)) ∘
      Complex.conjCLE := by
    funext y; simp [GluingData.horizontalNegBaseCoord]
  rw [e]
  exact (hF.restrict_scalars ℝ).comp ζ Complex.conjCLE.contDiff.contDiffAt

theorem contDiffAt_normalizedBaseCoord (g : GluingData) {u : ℂ} (h1 : exp u + 1 ≠ 0)
    (h2 : 2 * conj (localCoordAtOne (exp u)) + (g.expNegDepth : ℂ) ^ 2 ≠ 0) : ContDiffAt ℝ ∞ g.normalizedBaseCoord u :=
  (contDiffAt_horizontalNegBaseCoord g h2).comp u ((contDiffAt_localCoordAtOne h1).comp u (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt)

theorem exp_add_one_ne_zero_of_norm_lt_one {u : ℂ} (h : ‖u‖ < 1) : exp u + 1 ≠ 0 := by
  intro h'
  have h1 : exp (u + π * I) = 1 := by
    rw [exp_add, exp_pi_mul_I]; linear_combination -h'
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have him := congrArg Complex.im hn
  simp at him
  have hu := Complex.abs_im_le_norm u
  have hp := Real.pi_gt_three
  have hu2 := abs_le.1 (hu.trans h.le)
  rcases le_or_gt n 0 with hn0 | hn0
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith

theorem contDiffAt_horizontalPosDepth (c : ConstantChoice) {g : GluingData} (hP : g.CutoffProfileProperties) {w : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1) :
    ContDiffAt ℝ ∞ (horizontalPosDepth c g) w := by
  have e : horizontalPosDepth c g = fun w => 3 * g.depth + logNorm (cutoffOneSubAtThreePoints w) - smoothRamp c.initialDepth (2 * logNorm w) / 2 := funext (horizontalPosDepth_eq c g)
  rw [e]
  have h1 : ContDiffAt ℝ ∞ (fun w => logNorm (cutoffOneSubAtThreePoints w)) w :=
    (contDiffAt_logNorm (hP.cutoffOneSub_ne_zero w hw hw1)).comp w (hP.contDiffAt_cutoffOneSub w hw)
  have h2 : ContDiffAt ℝ ∞ (fun w => smoothRamp c.initialDepth (2 * logNorm w)) w :=
    (contDiff_smoothRamp _).contDiffAt.comp w (contDiffAt_const.mul (contDiffAt_logNorm hw))
  exact (contDiffAt_const.add h1).sub (h2.div_const 2)

theorem contDiffAt_horizontalNegDepth (c : ConstantChoice) {g : GluingData} (hP : g.CutoffProfileProperties) {u : ℂ} (hne : g.normalizedBaseCoord u ≠ 0) (h1 : g.normalizedBaseCoord u ≠ 1)
    (hW : ContDiffAt ℝ ∞ g.normalizedBaseCoord u) : ContDiffAt ℝ ∞ (horizontalNegDepth c g) u := by
  have e : horizontalNegDepth c g = fun u => g.depth - logNorm (cutoffOneSubAtThreePoints (g.normalizedBaseCoord u)⁻¹) - smoothRamp c.initialDepth (2 * logNorm (g.normalizedBaseCoord u)) / 2 :=
    funext (horizontalNegDepth_eq c g)
  rw [e]
  have hi : ContDiffAt ℝ ∞ (fun u => (g.normalizedBaseCoord u)⁻¹) u := hW.inv hne
  have hi0 : (g.normalizedBaseCoord u)⁻¹ ≠ 0 := inv_ne_zero hne
  have hi1 : (g.normalizedBaseCoord u)⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.1 h)
  have hp := (hP.contDiffAt_cutoffOneSub _ hi0).comp u hi
  have ha := (contDiffAt_logNorm (hP.cutoffOneSub_ne_zero _ hi0 hi1)).comp u hp
  have hb : ContDiffAt ℝ ∞ (fun u => smoothRamp c.initialDepth (2 * logNorm (g.normalizedBaseCoord u))) u :=
    (contDiff_smoothRamp _).contDiffAt.comp u (contDiffAt_const.mul ((contDiffAt_logNorm hne).comp u hW))
  exact (contDiffAt_const.sub ha).sub (hb.div_const 2)

end MonopoleEquations.PiecewiseDepth
