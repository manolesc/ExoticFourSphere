import MonopoleEquations.CuspNeckDensities.ComplexCoordinateBijective
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity

def pointOverCoord (P : LengthIndependentData) (Y : ℂ) : ℂ := Function.invFun (P.complexCoordinate 6 P.baseBound) (Y + ((P.baseBound / 2 : ℝ) : ℂ))
def thickOffPunctures (P : LengthIndependentData) : Set ℂ := {Y | Y ∈ P.thickStrip 4 ∧ pointOverCoord P Y ∈ offPunctures P.baseModulus}
def cuspDepthInCoord (P : LengthIndependentData) (Y : ℂ) : ℝ := P.cuspDepthOfData (pointOverCoord P Y)
def latticeSumInCoord (P : LengthIndependentData) (Y : ℂ) : ℝ := latticeBumpSum P.transition P.bumpRadius (P.firstPeriod 6 P.baseBound) (P.secondPeriod 6 P.baseBound) (P.polePosition 6 P.baseBound) (Y + ((P.baseBound / 2 : ℝ) : ℂ))
def modelPotential (P : LengthIndependentData) (τ' : ℝ) (Y : ℂ) : ℝ := latticeSumInCoord P Y + twoLogCosecantProfile τ' (P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam) + P.massConst
def cuspDensityOver (P : LengthIndependentData) (t : ℝ) (Y : ℂ) : ℝ := cuspDensity P.constants P.baseModulus t (latticeReduce P.baseModulus (pointOverCoord P Y))
def maxWithCuspDensity (P : LengthIndependentData) (q : (ℝ × ℝ) × ℂ) : ℝ :=
  if P.cuspDepthThreshold < cuspDepthInCoord P q.2 then regularizedMax P.cutoff (cuspDensityOver P q.1.2 q.2) (modelPotential P q.1.1 q.2) else modelPotential P q.1.1 q.2
def parameterDomain (P : LengthIndependentData) : Set ((ℝ × ℝ) × ℂ) := {q | |q.1.1| < 2 / P.collarLength P.baseBound ∧ |q.1.2| < 2 * scaleOfModulus P.constants P.baseModulus ∧
  q.2 ∈ thickOffPunctures P ∧ |q.1.2| * (P.constants.lengthOffset + cuspDepthInCoord P q.2) < 1}

variable {P : LengthIndependentData}

lemma complexCoordinate_six_pointOverCoord (h : EndRegionHypotheses P) (Y : ℂ) : P.complexCoordinate 6 P.baseBound (pointOverCoord P Y) = Y + ((P.baseBound / 2 : ℝ) : ℂ) :=
  Function.invFun_eq ((complexCoordinate_six_bijective h (by linarith)).2 _)

lemma pointOverCoord_complexCoordinate_baseBound (h : EndRegionHypotheses P) (x : ℂ) : pointOverCoord P (P.complexCoordinate 6 P.baseBound x - ((P.baseBound / 2 : ℝ) : ℂ)) = x := by
  apply (complexCoordinate_six_bijective h (show P.baseBound - 1 < P.baseBound by linarith)).1
  rw [complexCoordinate_six_pointOverCoord h]; ring

lemma pointOverCoord_complexCoordinate_of_baseBound_le (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {x : ℂ} (hY : P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4)
    (hc : (x ∉ offPunctures P.baseModulus ∨ P.cuspDepthOfData x ≠ 0) ∨
      (pointOverCoord P (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) ∉ offPunctures P.baseModulus ∨ P.cuspDepthOfData (pointOverCoord P (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))) ≠ 0)) :
    pointOverCoord P (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) = x := by
  rcases hc with hc | hc
  · rw [← complexCoordinate_six_sub_half_indep_of_cusp h hc hB (show P.baseBound - 1 < P.baseBound by linarith) hY, pointOverCoord_complexCoordinate_baseBound h]
  · set x' := pointOverCoord P (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))
    have h1 : P.complexCoordinate 6 P.baseBound x' - ((P.baseBound / 2 : ℝ) : ℂ) = P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) := by
      rw [complexCoordinate_six_pointOverCoord h]; ring
    have h2 := complexCoordinate_six_sub_half_indep_of_cusp h hc le_rfl (show P.baseBound - 1 < B by linarith) (by rw [h1]; exact hY)
    rw [h1] at h2
    exact (complexCoordinate_six_bijective h (show P.baseBound - 1 < B by linarith)).1 (sub_left_inj.1 h2)

lemma mem_offPunctures_iff_pointOverCoord_mem (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {x : ℂ} (hY : P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4) :
    x ∈ offPunctures P.baseModulus ↔ pointOverCoord P (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) ∈ offPunctures P.baseModulus := by
  constructor
  · intro hx
    by_contra hn
    have := pointOverCoord_complexCoordinate_of_baseBound_le h hB hY (Or.inr (Or.inl hn))
    rw [this] at hn; exact hn hx
  · intro hx
    by_contra hn
    have := pointOverCoord_complexCoordinate_of_baseBound_le h hB hY (Or.inl (Or.inl hn))
    rw [this] at hx; exact hn hx

lemma cuspDepth_eq_cuspDepthInCoord (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {x : ℂ} (hY : P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4) :
    P.cuspDepthOfData x = cuspDepthInCoord P (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) := by
  unfold cuspDepthInCoord
  by_cases h1 : P.cuspDepthOfData x = 0
  · by_cases h2 : P.cuspDepthOfData (pointOverCoord P (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))) = 0
    · rw [h1, h2]
    · rw [pointOverCoord_complexCoordinate_of_baseBound_le h hB hY (Or.inr (Or.inr h2))]
  · rw [pointOverCoord_complexCoordinate_of_baseBound_le h hB hY (Or.inl (Or.inr h1))]

lemma logPoleBump_eq_zero_of_le_abs_re {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R ≤ |z.re|) :
    logPoleBump ψ R z = 0 := by
  unfold logPoleBump
  apply hψ.eq_zero_of_nonpos
  have h1 : R ≤ ‖z‖ := hz.trans (abs_re_le_norm z)
  have := Real.log_le_log hR h1
  linarith

lemma le_abs_sub_int_mul_of_ne_zero {a b c : ℝ} (n : ℤ) (hn : n ≠ 0) (hb : 0 ≤ b) (hc : |a| + c ≤ b) : c ≤ |a - n * b| := by
  rcases lt_or_gt_of_ne hn with h1 | h1
  · have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
    have := neg_abs_le a
    rw [le_abs]; left; nlinarith
  · have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have := le_abs_self a
    rw [le_abs]; right; nlinarith

lemma parameter_bounds_of_baseBound_le (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) : 10 * (P.halfBaseModulus + P.bumpRadius + P.sliceParam + 10) ≤ B ∧ 0 ≤ P.halfBaseModulus ∧
    P.halfBaseModulus = P.baseModulus / 2 ∧ P.bumpRadius = P.baseModulus + 10 ∧ 1 ≤ P.sliceParam ∧ 2300 ≤ P.baseModulus := by
  have := h.hundred_mul_sum_le_baseBound; have := baseModulus_ge h; have := (constants_bounds h).2.2.2.2
  have hP0 : P.halfBaseModulus = P.baseModulus / 2 := rfl
  have hR : P.bumpRadius = P.baseModulus + 10 := rfl
  have hX : 0 ≤ P.halfBaseModulus + P.bumpRadius + P.sliceParam + 10 := by rw [hP0, hR]; linarith
  refine ⟨by linarith, by rw [hP0]; linarith, hP0, hR, by assumption, by assumption⟩

lemma latticeBumpSum_eq_latticeSumInCoord (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {Y : ℂ} (hY : |Y.re| < P.halfBaseModulus + P.bumpRadius + P.sliceParam + 4) :
    latticeBumpSum P.transition P.bumpRadius (P.firstPeriod 6 B) (P.secondPeriod 6 B) (P.polePosition 6 B) (Y + ((B / 2 : ℝ) : ℂ)) = latticeSumInCoord P Y := by
  obtain ⟨hb, hP0p, hP0, hR, hss, hl⟩ := parameter_bounds_of_baseBound_le h hB
  obtain ⟨hb0, -, -, -, -, -⟩ := parameter_bounds_of_baseBound_le h le_rfl
  obtain ⟨hs0, -, hs01⟩ := basePuncture_bounds h
  have hψ := h.standardHypotheses.isAdmissible.isSmoothConvexRamp
  have hRp : 0 < P.bumpRadius := by rw [hR]; linarith
  have e4 : smoothStep (6 - 4 : ℝ) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have e2 : smoothStep (6 - 2 : ℝ) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  unfold latticeSumInCoord latticeBumpSum
  congr 1; funext m
  set n : ℤ := 2 * m.1 + m.2
  have T1 : ∀ B', Y + ((B' / 2 : ℝ) : ℂ) - P.polePosition 6 B' - latticePoint (P.firstPeriod 6 B') (P.secondPeriod 6 B') m =
      (Y - P.basePuncture - m.1 * P.baseModulus - m.2 * (P.baseModulus / 2 + 2 * π * I)) - ((n * B' : ℝ) : ℂ) := by
    intro B'; simp only [LengthIndependentData.polePosition, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, latticePoint, e4, e2, n]; push_cast; ring
  have T2 : ∀ B', Y + ((B' / 2 : ℝ) : ℂ) + P.polePosition 6 B' - latticePoint (P.firstPeriod 6 B') (P.secondPeriod 6 B') m =
      (Y + P.basePuncture - m.1 * P.baseModulus - m.2 * (P.baseModulus / 2 + 2 * π * I)) - (((n - 1 : ℤ) : ℝ) * B' : ℝ) := by
    intro B'; simp only [LengthIndependentData.polePosition, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, latticePoint, e4, e2, n]; push_cast; ring
  have R1 : ∀ B', ((Y - P.basePuncture - m.1 * P.baseModulus - m.2 * (P.baseModulus / 2 + 2 * π * I)) - ((n * B' : ℝ) : ℂ)).re =
      (Y.re - P.basePuncture) - n * (P.baseModulus / 2 + B') := by
    intro B'; simp [n]; ring
  have R2 : ∀ B', ((Y + P.basePuncture - m.1 * P.baseModulus - m.2 * (P.baseModulus / 2 + 2 * π * I)) -
      (((n - 1 : ℤ) : ℝ) * B' : ℝ)).re = (Y.re + P.basePuncture - P.baseModulus / 2) - ((n - 1 : ℤ) : ℝ) * (P.baseModulus / 2 + B') := by
    intro B'; simp [n]; ring
  have hya : |Y.re - P.basePuncture| ≤ |Y.re| + P.basePuncture := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le Y.re, le_abs_self Y.re]
  have hyb : |Y.re + P.basePuncture - P.baseModulus / 2| ≤ |Y.re| + P.basePuncture + P.baseModulus / 2 := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le Y.re, le_abs_self Y.re]
  have t1 : logPoleBump P.transition P.bumpRadius (Y + ((B / 2 : ℝ) : ℂ) - P.polePosition 6 B - latticePoint (P.firstPeriod 6 B) (P.secondPeriod 6 B) m) =
      logPoleBump P.transition P.bumpRadius (Y + ((P.baseBound / 2 : ℝ) : ℂ) - P.polePosition 6 P.baseBound - latticePoint (P.firstPeriod 6 P.baseBound) (P.secondPeriod 6 P.baseBound) m) := by
    rw [T1, T1]
    by_cases hn : n = 0
    · simp [hn]
    · rw [logPoleBump_eq_zero_of_le_abs_re hψ hRp, logPoleBump_eq_zero_of_le_abs_re hψ hRp] <;> rw [R1]
      · exact le_abs_sub_int_mul_of_ne_zero n hn (by linarith) (by linarith)
      · exact le_abs_sub_int_mul_of_ne_zero n hn (by linarith) (by linarith)
  have t2 : logPoleBump P.transition P.bumpRadius (Y + ((B / 2 : ℝ) : ℂ) + P.polePosition 6 B - latticePoint (P.firstPeriod 6 B) (P.secondPeriod 6 B) m) =
      logPoleBump P.transition P.bumpRadius (Y + ((P.baseBound / 2 : ℝ) : ℂ) + P.polePosition 6 P.baseBound - latticePoint (P.firstPeriod 6 P.baseBound) (P.secondPeriod 6 P.baseBound) m) := by
    rw [T2, T2]
    by_cases hn : n - 1 = 0
    · simp [hn]
    · rw [logPoleBump_eq_zero_of_le_abs_re hψ hRp, logPoleBump_eq_zero_of_le_abs_re hψ hRp] <;> rw [R2]
      · exact le_abs_sub_int_mul_of_ne_zero (n - 1) hn (by linarith) (by linarith)
      · exact le_abs_sub_int_mul_of_ne_zero (n - 1) hn (by linarith) (by linarith)
  rw [t1, t2]

end MonopoleEquations.CuspDensityMaxSubsolution
