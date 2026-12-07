import MonopoleEquations.GeometricFamilyAssembly.GluedDepthHypotheses
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

theorem logNorm_fromNormalized_vertical (g : GluingData) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) :
    logNorm (g.fromNormalized D p).1 = logNorm p.1 - g.depth / 2 - neckProfileAtZero p.2 ∧ (g.fromNormalized D p).2 = p.2 := by
  rcases hD with rfl | rfl | rfl <;>
  · refine ⟨?_, by simp [GluingData.fromNormalized]⟩
    simp only [GluingData.fromNormalized]
    rw [logNorm_mul h1 (ofReal_exp_ne_zero _), logNorm_ofReal_exp]; ring

theorem logNorm_fromNormalized_verticalInvDeck (g : GluingData) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) :
    logNorm (g.fromNormalized .verticalInvDeck p).1 = logNorm p.1 - g.depth / 2 - neckProfileAtInfinity p.2 ∧ (g.fromNormalized .verticalInvDeck p).2 = p.2 := by
  refine ⟨?_, by simp [GluingData.fromNormalized]⟩
  simp only [GluingData.fromNormalized]
  rw [logNorm_mul h1 (ofReal_exp_ne_zero _), logNorm_ofReal_exp]; ring

theorem logNorm_fromNormalized_horizontal (g : GluingData) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) :
    logNorm (g.fromNormalized D p).1 = logNorm p.1 - g.depth ∧ (g.fromNormalized D p).2 = p.2 := by
  rcases hD with rfl | rfl <;>
  · refine ⟨?_, by simp [GluingData.fromNormalized]⟩
    simp only [GluingData.fromNormalized]
    rw [logNorm_mul h1 (expNegDepth_ne_zero g), logNorm_expNegDepth]; ring

theorem logNorm_fromNormalized_horizontalDeck (g : GluingData) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (hp : cutoffOneSubAtThreePoints p.2 ≠ 0) :
    logNorm (g.fromNormalized .horizontalDeck p).1 = logNorm p.1 - 3 * g.depth - logNorm (cutoffOneSubAtThreePoints p.2) ∧ (g.fromNormalized .horizontalDeck p).2 = p.2 := by
  refine ⟨?_, by simp [GluingData.fromNormalized]⟩
  simp only [GluingData.fromNormalized]
  rw [logNorm_div (mul_ne_zero h1 (pow_ne_zero _ (expNegDepth_ne_zero g))) hp, logNorm_mul h1 (pow_ne_zero _ (expNegDepth_ne_zero g))]
  simp only [logNorm, norm_pow, Real.log_pow] at *
  have := logNorm_expNegDepth g; simp only [logNorm] at this; rw [this]; push_cast; ring

theorem logNorm_fromNormalized_horizontalNeg (g : GluingData) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (hp : cutoffOneSubAtThreePoints p.2⁻¹ ≠ 0) :
    logNorm (g.fromNormalized .horizontalNeg p).1 = logNorm p.1 - g.depth + logNorm (cutoffOneSubAtThreePoints p.2⁻¹) ∧ logNorm (g.fromNormalized .horizontalNeg p).2 = logNorm p.2 := by
  simp only [GluingData.fromNormalized]
  constructor
  · rw [logNorm_mul (mul_ne_zero (mul_ne_zero h1 (expNegDepth_ne_zero g)) hp) (Complex.exp_ne_zero _),
      logNorm_mul (mul_ne_zero h1 (expNegDepth_ne_zero g)) hp, logNorm_mul h1 (expNegDepth_ne_zero g), logNorm_expNegDepth]
    have : logNorm (exp (-(g.twists.radialTwist (logNorm p.2) / 2 : ℝ) * I)) = 0 := by
      rw [show (-(g.twists.radialTwist (logNorm p.2) / 2 : ℝ) * I : ℂ) = ((-(g.twists.radialTwist (logNorm p.2) / 2) : ℝ) : ℂ) * I by push_cast; ring]
      exact logNorm_exp_mul_I _
    rw [this]; ring
  · by_cases h2 : p.2 = 0
    · simp [h2]
    rw [logNorm_mul h2 (Complex.exp_ne_zero _)]
    have : logNorm (exp (-(g.twists.radialTwist (logNorm p.2) : ℝ) * I)) = 0 := by
      rw [show (-(g.twists.radialTwist (logNorm p.2) : ℝ) * I : ℂ) = ((-(g.twists.radialTwist (logNorm p.2)) : ℝ) : ℂ) * I by push_cast; ring]
      exact logNorm_exp_mul_I _
    rw [this]; ring

theorem tubeLogWeight_of_isVertical (a : ℝ) (D : TubeFace) (hD : isVertical D = true) (p : ComplexTwoSpace) :
    tubeLogWeight a D p = 2 * (-logNorm p.1 - smoothRamp a (-logNorm (localCoordAtOne p.2)) / 2) := by
  simp only [tubeLogWeight, faceMultiplicity, rampedDepthCorrection, endDepth, hD, if_true]; simp; ring

theorem tubeLogWeight_of_not_isVertical (a : ℝ) (D : TubeFace) (hD : isVertical D = false) (p : ComplexTwoSpace) :
    tubeLogWeight a D p = -logNorm p.1 - smoothRamp a (2 * logNorm p.2) / 2 := by
  simp only [tubeLogWeight, faceMultiplicity, rampedDepthCorrection, endDepth, hD]; simp; ring

end MonopoleEquations.GluedDepthEstimates
