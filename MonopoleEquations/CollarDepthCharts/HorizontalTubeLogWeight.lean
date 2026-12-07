import MonopoleEquations.CollarDepthCharts.LogNormDepthEstimates
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.DepthFunction
open MonopoleEquations.BubbleGluing

theorem logNorm_pow (a : ℂ) (n : ℕ) : logNorm (a ^ n) = n * logNorm a := by
  simp only [logNorm, norm_pow, Real.log_pow]

theorem logNorm_exp_neg_mul_I (r : ℝ) : logNorm (exp (-(r : ℂ) * I)) = 0 := by
  rw [logNorm_exp]; simp

theorem tubeLogWeight_fromNormalized_horizontalDeck (g : GluingData) (a : ℝ) (p : ComplexTwoSpace) (hP : (g.fromNormalized .horizontalDeck p).1 ≠ 0) :
    tubeLogWeight a .horizontalDeck (g.fromNormalized .horizontalDeck p) = 3 * g.depth + logNorm (cutoffOneSubAtThreePoints p.2) + rampedDepthCorrection a .horizontalDeck p.2 - logNorm p.1 := by
  simp only [GluingData.fromNormalized] at hP ⊢
  have h1 : p.1 ≠ 0 := by intro h; apply hP; simp [h]
  have h2 : ((g.expNegDepth : ℂ)) ≠ 0 := by simp [GluingData.expNegDepth, Complex.exp_ne_zero]
  have h3 : cutoffOneSubAtThreePoints p.2 ≠ 0 := by intro h; apply hP; simp [h]
  rw [tubeLogWeight, faceMultiplicity_eq_one_of_not_isVertical _ rfl, logNorm_div (mul_ne_zero h1 (pow_ne_zero _ h2)) h3, logNorm_mul h1 (pow_ne_zero _ h2),
    logNorm_pow, logNorm_expNegDepth]
  push_cast; ring

theorem tubeLogWeight_fromNormalized_horizontalNeg (g : GluingData) (a : ℝ) (p : ComplexTwoSpace) (hP : (g.fromNormalized .horizontalNeg p).1 ≠ 0) :
    tubeLogWeight a .horizontalNeg (g.fromNormalized .horizontalNeg p) = g.depth - logNorm (cutoffOneSubAtThreePoints p.2⁻¹) + rampedDepthCorrection a .horizontalNeg (g.fromNormalized .horizontalNeg p).2 - logNorm p.1 := by
  simp only [GluingData.fromNormalized] at hP ⊢
  have h1 : p.1 ≠ 0 := by intro h; apply hP; simp [h]
  have h2 : ((g.expNegDepth : ℂ)) ≠ 0 := by simp [GluingData.expNegDepth, Complex.exp_ne_zero]
  have h3 : cutoffOneSubAtThreePoints p.2⁻¹ ≠ 0 := by intro h; apply hP; simp [h]
  rw [tubeLogWeight, faceMultiplicity_eq_one_of_not_isVertical _ rfl, logNorm_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) (Complex.exp_ne_zero _),
    logNorm_mul (mul_ne_zero h1 h2) h3, logNorm_mul h1 h2, logNorm_expNegDepth, logNorm_exp_neg_mul_I]
  simp only [one_mul]
  ring

theorem mem_sheetRegion_of_tubeChart_mem_middleDomain (g : GluingData) (hadm : g.IsAdmissible) (hX : MemMiddleDomainIffTubeCoords) (hL : 0 < g.depth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck)
    (hM : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain) (z : ℂ) (j : ℤ) (hw : p.2 = exp (z - j * g.depth)) : z ∈ g.sheetRegion j := by
  obtain ⟨-, h⟩ := (hX g hadm .horizontalDeck p hp).mp hM
  have e0 := (h 0).1; have e1 := (h 1).1; have e2 := (h 2).1
  simp only [neighborLogRadius, GluingData.neighborOffset, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
  have a0 := neg_mul_lt_logNorm_of_neg_one_lt_scaledLogNorm_add g hL _ _ e0
  have a1 := logNorm_lt_mul_of_neg_one_lt_sub_scaledLogNorm g hL _ _ e1
  have a2 := neg_mul_lt_logNorm_of_neg_one_lt_scaledLogNorm_add g hL _ _ e2
  rw [hw, logNorm_exp] at a0 a1
  rw [hw] at a2
  have hre : (z - j * g.depth).re = z.re - j * g.depth := by simp
  rw [hre] at a0 a1
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> nlinarith
  · nlinarith
  · rw [← hw]; exact hp.2.1

theorem mem_latticeDiskRegion_of_tubeChart_mem_middleDomain (g : GluingData) (hadm : g.IsAdmissible) (hX : MemMiddleDomainIffTubeCoords) (hL : 0 < g.depth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg)
    (hM : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain) (z : ℂ) (j k : ℤ) (hz : z ∈ g.cuspComplement) (hn : ‖z - g.torusLattice j k‖ < 1)
    (hw : p.2 = g.normalizedBaseCoord (z - g.torusLattice j k)) : z ∈ g.latticeDiskRegion j k := by
  obtain ⟨-, h⟩ := (hX g hadm .horizontalNeg p hp).mp hM
  have e2 := (h 2).1
  simp only [neighborLogRadius, GluingData.neighborOffset, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e2
  have a2 := neg_mul_lt_logNorm_of_neg_one_lt_scaledLogNorm_add g hL _ _ e2
  refine ⟨hz, hn, ?_, ?_⟩
  · rw [← hw]; nlinarith
  · rw [← hw]; exact hp.2.1

theorem relativeNormalSize_horizontalDeck_lt_tubeRadius (c : ConstantChoice) (g : GluingData) (hs : 0 ≤ c.initialDepth) (y : ComplexTwoSpace) (w : ℂ)
    (hb : (c.initialDepth + 1) / 2 - (tubeRadialLength - g.params.neckLength) < horizontalPosDepth c g w - logNorm y.1) :
    relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck (y.1, w)) < tubeRadius g.params := by
  have hd : 0 < tubeRadius g.params := Real.exp_pos _
  simp only [relativeNormalSize, GluingData.fromNormalized]
  by_cases hP : y.1 * (g.expNegDepth : ℂ) ^ 3 / cutoffOneSubAtThreePoints w = 0
  · rw [hP]; simpa using hd
  have h1 : y.1 ≠ 0 := by intro h; apply hP; simp [h]
  have h2 : ((g.expNegDepth : ℂ)) ≠ 0 := by simp [GluingData.expNegDepth, Complex.exp_ne_zero]
  have h3 : cutoffOneSubAtThreePoints w ≠ 0 := by intro h; apply hP; simp [h]
  have hpos : 0 < ‖y.1 * (g.expNegDepth : ℂ) ^ 3 / cutoffOneSubAtThreePoints w‖ * max 1 ‖w‖ :=
    mul_pos (norm_pos_iff.mpr hP) (lt_of_lt_of_le one_pos (le_max_left _ _))
  rw [← Real.log_lt_log_iff hpos hd, Real.log_mul (norm_ne_zero_iff.mpr hP) (by positivity), log_max_one_norm_eq_max_logNorm]
  change logNorm _ + _ < Real.log (Real.exp _)
  rw [Real.log_exp, logNorm_div (mul_ne_zero h1 (pow_ne_zero _ h2)) h3, logNorm_mul h1 (pow_ne_zero _ h2),
    logNorm_pow, logNorm_expNegDepth]
  have := neg_smoothRamp_two_mul_div_two_add_max_le c.initialDepth hs (logNorm w)
  simp only [horizontalPosDepth, rampedDepthCorrection_eq_of_not_isVertical c.initialDepth .horizontalDeck rfl] at hb
  push_cast at hb ⊢
  linarith

theorem relativeNormalSize_horizontalNeg_lt_tubeRadius (c : ConstantChoice) (g : GluingData) (hs : 0 ≤ c.initialDepth) (y : ComplexTwoSpace) (z : ℂ)
    (hb : (c.initialDepth + 1) / 2 - (tubeRadialLength - g.params.neckLength) < horizontalNegDepth c g z - logNorm y.1) :
    relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg (y.1, g.normalizedBaseCoord z)) < tubeRadius g.params := by
  have hd : 0 < tubeRadius g.params := Real.exp_pos _
  have hw3 : logNorm (g.twistedBaseCoord z) = logNorm (g.normalizedBaseCoord z) := by simp [GluingData.twistedBaseCoord, logNorm, Complex.norm_exp]
  simp only [horizontalNegDepth, rampedDepthCorrection_eq_of_not_isVertical c.initialDepth .horizontalNeg rfl, hw3] at hb
  set w := g.normalizedBaseCoord z
  simp only [relativeNormalSize, GluingData.fromNormalized]
  set P1 := y.1 * (g.expNegDepth : ℂ) * cutoffOneSubAtThreePoints w⁻¹ * exp (-((g.twists.radialTwist (logNorm w) / 2 : ℝ) : ℂ) * I)
  have hn2 : ‖w * exp (-((g.twists.radialTwist (logNorm w) : ℝ) : ℂ) * I)‖ = ‖w‖ := by simp [Complex.norm_exp]
  rw [hn2]
  by_cases hP : P1 = 0
  · rw [hP]; simpa using hd
  have h1 : y.1 ≠ 0 := by intro h; apply hP; simp [P1, h]
  have h2 : ((g.expNegDepth : ℂ)) ≠ 0 := by simp [GluingData.expNegDepth, Complex.exp_ne_zero]
  have h3 : cutoffOneSubAtThreePoints w⁻¹ ≠ 0 := by intro h; apply hP; simp [P1, h]
  have hpos : 0 < ‖P1‖ * max 1 ‖w‖ :=
    mul_pos (norm_pos_iff.mpr hP) (lt_of_lt_of_le one_pos (le_max_left _ _))
  rw [← Real.log_lt_log_iff hpos hd, Real.log_mul (norm_ne_zero_iff.mpr hP) (by positivity), log_max_one_norm_eq_max_logNorm]
  change logNorm P1 + _ < Real.log (Real.exp _)
  rw [Real.log_exp, logNorm_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) (Complex.exp_ne_zero _),
    logNorm_mul (mul_ne_zero h1 h2) h3, logNorm_mul h1 h2, logNorm_expNegDepth, logNorm_exp_neg_mul_I]
  have := neg_smoothRamp_two_mul_div_two_add_max_le c.initialDepth hs (logNorm w)
  linarith

end MonopoleEquations.DepthFunction
