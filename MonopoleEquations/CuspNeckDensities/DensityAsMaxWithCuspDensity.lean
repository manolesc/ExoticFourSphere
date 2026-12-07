import MonopoleEquations.CuspNeckDensities.CuspDensityInCoordinates
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity

variable {P : LengthIndependentData}

lemma neckPeriod_six_eq (B : ℝ) : P.neckPeriod 6 B = P.halfBaseModulus + B := by
  simp [LengthIndependentData.neckPeriod, smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 4)]

lemma periodicCosecantProfile_eq_twoLogCosecantProfile (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {Y : ℂ} (hY : |Y.re| < P.halfBaseModulus + P.bumpRadius + P.sliceParam + 4) :
    smoothStep (6 - 3) * periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod 6 B) ((Y + ((B / 2 : ℝ) : ℂ)).re - P.neckPeriod 6 B / 2) =
      twoLogCosecantProfile (P.collarLength B)⁻¹ (P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam) := by
  obtain ⟨hb, hP0p, hP0, hR, hss, hl⟩ := parameter_bounds_of_baseBound_le h hB
  obtain ⟨C, -, hK⟩ := h.periodicCosecantProfileProperties P.smoothing h.standardHypotheses.isAdmissible.isSmoothAbs
  obtain ⟨-, hK2⟩ := hK P.sliceParam hss
  rw [smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 3), one_mul, neckPeriod_six_eq]
  have e : (Y + ((B / 2 : ℝ) : ℂ)).re - (P.halfBaseModulus + B) / 2 = Y.re - P.halfBaseModulus / 2 := by simp; ring
  rw [e]
  have habs : |Y.re - P.halfBaseModulus / 2| ≤ (P.halfBaseModulus + B) / 2 := by
    rw [abs_lt] at hY
    rw [abs_le]
    constructor <;> linarith
  have h4 : 4 < P.halfBaseModulus + B := by linarith
  rw [(hK2 (P.halfBaseModulus + B) h4).2.2.1 (Y.re - P.halfBaseModulus / 2) (by linarith [abs_le.1 habs]) (by linarith [abs_le.1 habs]),
    if_pos habs]
  rfl

lemma latticeNeckDensity_eq_modelPotential (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {Y : ℂ} (hY : |Y.re| < P.halfBaseModulus + P.bumpRadius + P.sliceParam + 4) :
    P.latticeNeckDensity 6 B (Y + ((B / 2 : ℝ) : ℂ)) = modelPotential P (P.collarLength B)⁻¹ Y := by
  unfold LengthIndependentData.latticeNeckDensity modelPotential
  rw [latticeBumpSum_eq_latticeSumInCoord h hB hY, periodicCosecantProfile_eq_twoLogCosecantProfile h hB hY]

lemma density_eq_maxWithCuspDensity (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {x : ℂ} (hY : P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4)
    (t : ℝ) : P.density t 6 B x = maxWithCuspDensity P (((P.collarLength B)⁻¹, t), P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) := by
  obtain ⟨hb, hP0p, hP0, hR, hss, hl⟩ := parameter_bounds_of_baseBound_le h hB
  have hYa := abs_of_mem_thickStrip_four hY hP0p
  have hX : P.deformedCoordinateAtBaseModulus 6 B x = (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) + ((B / 2 : ℝ) : ℂ) := by
    rw [← complexCoordinate_six_eq_of_mem_thickStrip h hB hY]; ring
  have hg := latticeNeckDensity_eq_modelPotential h hB hYa
  rw [← hX] at hg
  unfold LengthIndependentData.density LengthIndependentData.cuspMaxDensity maxWithCuspDensity
  rw [smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 1), sub_self, zero_mul, zero_add, one_mul, hg, ← cuspDepth_eq_cuspDepthInCoord h hB hY,
    smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 2), sub_self, twistedCoordinate_zero h]
  split_ifs with hb
  · have hbs : 0 < P.cuspDepthThreshold := by unfold LengthIndependentData.cuspDepthThreshold; have := constants_bounds h; linarith
    have hne : P.cuspDepthOfData x ≠ 0 := by linarith
    unfold cuspDensityOver
    rw [pointOverCoord_complexCoordinate_of_baseBound_le h hB hY (Or.inl (Or.inr hne))]
  · rfl

end MonopoleEquations.CuspDensityMaxSubsolution
