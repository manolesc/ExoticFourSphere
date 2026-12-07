import MonopoleEquations.CollarDepthCharts.AdmissibleDepthLogNorm
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogConformalDepthChart
open MonopoleEquations.BubbleGluing

def logConformalDepthMap (c : ConstantChoice) (g : GluingData) (y : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![-(c.lengthOffset + logConformalFactor c g y), y 1, y 2, y 3]

def faceTwoThreeTubePoint (g : GluingData) (j : ℤ) (y : RealFourSpace) : ComplexTwoSpace :=
  (Complex.exp (realFourSpaceToComplexPair y).1 * Complex.exp (-(π * g.twists.areaTwist (g.areaCoord (logNorm (Complex.exp (secondComplexCoordinate y - j * g.depth)))) * Complex.I)),
    Complex.exp (secondComplexCoordinate y - j * g.depth))

def faceOneThreeTubePoint (g : GluingData) (j k : ℤ) (y : RealFourSpace) : ComplexTwoSpace := (conj (Complex.exp (realFourSpaceToComplexPair y).1), g.normalizedBaseCoord (secondComplexCoordinate y - g.torusLattice j k))

theorem realFourSpaceToComplexPair_logConformalDepthMap_snd (c : ConstantChoice) (g : GluingData) (y : RealFourSpace) : (realFourSpaceToComplexPair (logConformalDepthMap c g y)).2 = secondComplexCoordinate y := by
  simp [logConformalDepthMap, realFourSpaceToComplexPair, secondComplexCoordinate]

theorem realFourSpaceToComplexPair_logConformalDepthMap_fst (c : ConstantChoice) (g : GluingData) (y : RealFourSpace) (X : ℝ) (hX : logConformalFactor c g y + y 0 = X) :
    (c.lengthOffset : ℂ) + (realFourSpaceToComplexPair (logConformalDepthMap c g y)).1 = (realFourSpaceToComplexPair y).1 + ((-X : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [logConformalDepthMap, realFourSpaceToComplexPair]; linarith

theorem tubeCoordHorizontalDeck_logConformalDepthMap (K : BubblingData) (j : ℤ) (y : RealFourSpace)
    (hh : piecewiseDepth K.constants K.gluing (secondComplexCoordinate y) = horizontalPosDepth K.constants K.gluing (Complex.exp (secondComplexCoordinate y - j * K.gluing.depth))) :
    realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j (logConformalDepthMap K.constants K.gluing y)) = K.gluing.fromNormalized .horizontalDeck (faceTwoThreeTubePoint K.gluing j y) := by
  set w := Complex.exp (secondComplexCoordinate y - j * K.gluing.depth) with hw
  set P := cutoffOneSubAtThreePoints w with hP
  set ga := rampedDepthCorrection K.constants.initialDepth .horizontalDeck w with hga
  have hX : logConformalFactor K.constants K.gluing y + y 0 = 3 * K.gluing.depth + logNorm P + ga := by
    simp only [logConformalFactor, hh, horizontalPosDepth]; ring
  have eX : Real.exp (-(3 * K.gluing.depth + logNorm P + ga)) * Real.exp ga = K.gluing.expNegDepth ^ 3 * Real.exp (-logNorm P) := by
    simp only [GluingData.expNegDepth, pow_succ, pow_zero, one_mul, ← Real.exp_add]; congr 1; ring
  have elg : logNorm w = (secondComplexCoordinate y - j * K.gluing.depth).re := logNorm_exp _
  simp only [BubblingData.tubeCoordHorizontalDeck, realFourSpaceToComplexPair_complexPairToRealFourSpace, GluingData.fromNormalized, realFourSpaceToComplexPair_logConformalDepthMap_snd, realFourSpaceToComplexPair_logConformalDepthMap_fst K.constants K.gluing y _ hX, faceTwoThreeTubePoint]
  ext
  · simp only
    rw [← hw, ← hP, elg, Complex.exp_add, ← Complex.ofReal_exp, ← hga]
    have e3 : Complex.exp (-π * (K.gluing.twists.areaTwist (K.gluing.areaCoord (secondComplexCoordinate y - j * K.gluing.depth).re) : ℂ) * Complex.I) =
        Complex.exp (-(π * (K.gluing.twists.areaTwist (K.gluing.areaCoord (secondComplexCoordinate y - j * K.gluing.depth).re) : ℂ) * Complex.I)) := by ring_nf
    rw [e3]
    calc _ = Complex.exp (realFourSpaceToComplexPair y).1 * Complex.exp (-(π * (K.gluing.twists.areaTwist (K.gluing.areaCoord (secondComplexCoordinate y - j * K.gluing.depth).re) : ℂ) * Complex.I)) *
          (((Real.exp (-(3 * K.gluing.depth + logNorm P + ga)) * Real.exp ga : ℝ) : ℂ) * (unitVector P)⁻¹) := by push_cast; ring
      _ = Complex.exp (realFourSpaceToComplexPair y).1 * Complex.exp (-(π * (K.gluing.twists.areaTwist (K.gluing.areaCoord (secondComplexCoordinate y - j * K.gluing.depth).re) : ℂ) * Complex.I)) *
          (K.gluing.expNegDepth : ℂ) ^ 3 * (((Real.exp (-logNorm P)) : ℂ) * (unitVector P)⁻¹) := by rw [eX]; push_cast; ring
      _ = _ := by rw [ofReal_exp_neg_logNorm_mul_inv]; ring
  · rfl

theorem tubeCoordHorizontalNeg_logConformalDepthMap (K : BubblingData) (j k : ℤ) (y : RealFourSpace)
    (hh : piecewiseDepth K.constants K.gluing (secondComplexCoordinate y) = horizontalNegDepth K.constants K.gluing (secondComplexCoordinate y - K.gluing.torusLattice j k)) :
    realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k (logConformalDepthMap K.constants K.gluing y)) = K.gluing.fromNormalized .horizontalNeg (faceOneThreeTubePoint K.gluing j k y) := by
  set z := secondComplexCoordinate y - K.gluing.torusLattice j k with hz
  set P := cutoffOneSubAtThreePoints (K.gluing.normalizedBaseCoord z)⁻¹ with hP
  set ga := rampedDepthCorrection K.constants.initialDepth .horizontalNeg (K.gluing.twistedBaseCoord z) with hga
  set b := K.gluing.twists.radialTwist (logNorm (K.gluing.normalizedBaseCoord z)) with hb
  have hX : logConformalFactor K.constants K.gluing y + y 0 = K.gluing.depth - logNorm P + ga := by
    simp only [logConformalFactor, hh, horizontalNegDepth]; ring
  have eX : Real.exp (-(K.gluing.depth - logNorm P + ga)) * Real.exp ga = K.gluing.expNegDepth * Real.exp (logNorm P) := by
    simp only [GluingData.expNegDepth, ← Real.exp_add]; congr 1; ring
  simp only [BubblingData.tubeCoordHorizontalNeg, realFourSpaceToComplexPair_complexPairToRealFourSpace, GluingData.fromNormalized, realFourSpaceToComplexPair_logConformalDepthMap_snd, realFourSpaceToComplexPair_logConformalDepthMap_fst K.constants K.gluing y _ hX, faceOneThreeTubePoint]
  ext
  · simp only
    rw [← hz, ← hP, ← hga, ← hb, Complex.exp_add, ← Complex.ofReal_exp]
    have ec : conj (Complex.exp ((b / 2 : ℝ) * Complex.I)) = Complex.exp (-(b / 2 : ℝ) * Complex.I) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
    calc _ = conj (Complex.exp (realFourSpaceToComplexPair y).1) * (((Real.exp (-(K.gluing.depth - logNorm P + ga)) * Real.exp ga : ℝ) : ℂ) * unitVector P) *
          conj (Complex.exp ((b / 2 : ℝ) * Complex.I)) := by
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; push_cast; ring
      _ = conj (Complex.exp (realFourSpaceToComplexPair y).1) * (K.gluing.expNegDepth : ℂ) * (((Real.exp (logNorm P) : ℝ) : ℂ) * unitVector P) *
          Complex.exp (-(b / 2 : ℝ) * Complex.I) := by rw [eX, ec]; push_cast; ring
      _ = _ := by rw [exp_logNorm_mul_unit]
  · simp only [GluingData.twistedBaseCoord]

theorem tubeLogWeight_sub_le_of_faceMultiplicity_eq_one (a a' : ℝ) (D : TubeFace) (p : ComplexTwoSpace) (hD : faceMultiplicity D = 1) :
    tubeLogWeight a D p - (|a| + |a'| + 1) / 2 ≤ tubeLogWeight a' D p := by
  have := abs_smoothRamp_sub_le a a' (endDepth D (if isVertical D then 2 else 1) p.2)
  rw [abs_le] at this
  simp only [tubeLogWeight, hD, rampedDepthCorrection, one_mul]
  linarith

theorem tubeLogWeight_horizontalDeck_eq_logConformalFactor (K : BubblingData) (j : ℤ) (y : RealFourSpace)
    (hh : piecewiseDepth K.constants K.gluing (secondComplexCoordinate y) = horizontalPosDepth K.constants K.gluing (Complex.exp (secondComplexCoordinate y - j * K.gluing.depth)))
    (hne : (K.gluing.fromNormalized .horizontalDeck (faceTwoThreeTubePoint K.gluing j y)).1 ≠ 0) :
    tubeLogWeight K.constants.initialDepth .horizontalDeck (K.gluing.fromNormalized .horizontalDeck (faceTwoThreeTubePoint K.gluing j y)) = logConformalFactor K.constants K.gluing y := by
  set w := Complex.exp (secondComplexCoordinate y - j * K.gluing.depth) with hw
  have hP : cutoffOneSubAtThreePoints w ≠ 0 := by intro h; apply hne; simp [GluingData.fromNormalized, faceTwoThreeTubePoint, ← hw, h]
  have hPn : 0 < ‖cutoffOneSubAtThreePoints w‖ := norm_pos_iff.mpr hP
  have e : logNorm (K.gluing.fromNormalized .horizontalDeck (faceTwoThreeTubePoint K.gluing j y)).1 = y 0 - 3 * K.gluing.depth - logNorm (cutoffOneSubAtThreePoints w) := by
    simp only [GluingData.fromNormalized, faceTwoThreeTubePoint, ← hw, logNorm, norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real,
      GluingData.expNegDepth, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.log_div (by positivity) hPn.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_pow, Real.log_exp]
    simp [realFourSpaceToComplexPair]; ring
  simp only [tubeLogWeight, faceMultiplicity, isVertical]; rw [e]
  simp only [logConformalFactor, hh, horizontalPosDepth, GluingData.fromNormalized, faceTwoThreeTubePoint, ← hw]
  norm_num; ring

theorem tubeLogWeight_horizontalNeg_eq_logConformalFactor (K : BubblingData) (j k : ℤ) (y : RealFourSpace)
    (hh : piecewiseDepth K.constants K.gluing (secondComplexCoordinate y) = horizontalNegDepth K.constants K.gluing (secondComplexCoordinate y - K.gluing.torusLattice j k))
    (hne : (K.gluing.fromNormalized .horizontalNeg (faceOneThreeTubePoint K.gluing j k y)).1 ≠ 0) :
    tubeLogWeight K.constants.initialDepth .horizontalNeg (K.gluing.fromNormalized .horizontalNeg (faceOneThreeTubePoint K.gluing j k y)) = logConformalFactor K.constants K.gluing y := by
  set z := secondComplexCoordinate y - K.gluing.torusLattice j k with hz
  have hP : cutoffOneSubAtThreePoints (K.gluing.normalizedBaseCoord z)⁻¹ ≠ 0 := by intro h; apply hne; simp [GluingData.fromNormalized, faceOneThreeTubePoint, ← hz, h]
  have hPn : 0 < ‖cutoffOneSubAtThreePoints (K.gluing.normalizedBaseCoord z)⁻¹‖ := norm_pos_iff.mpr hP
  have e : logNorm (K.gluing.fromNormalized .horizontalNeg (faceOneThreeTubePoint K.gluing j k y)).1 = y 0 - K.gluing.depth + logNorm (cutoffOneSubAtThreePoints (K.gluing.normalizedBaseCoord z)⁻¹) := by
    simp only [GluingData.fromNormalized, faceOneThreeTubePoint, ← hz, logNorm, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_conj,
      GluingData.expNegDepth, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hPn.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_exp]
    simp [realFourSpaceToComplexPair]; ring
  simp only [tubeLogWeight, faceMultiplicity, isVertical]; rw [e]
  simp only [logConformalFactor, hh, horizontalNegDepth, GluingData.fromNormalized, faceOneThreeTubePoint, ← hz, GluingData.twistedBaseCoord]
  norm_num; ring

end MonopoleEquations.LogConformalDepthChart
