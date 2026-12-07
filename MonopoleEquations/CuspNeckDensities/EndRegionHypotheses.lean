import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
import MonopoleEquations.CuspNeckDensities.EndDepthSumConjugation
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity

def regularizedProfileBound : ℝ := sSup ((fun y => |regularizedLogSincProfile y|) '' Icc (-1 / 2 : ℝ) (1 / 2))

def terminalDepthLevelSet (c : ConstantChoice) (l0 : ℝ) : Set ℂ :=
  {x | x ∈ offPunctures l0 ∧ |x.re| ≤ l0 / 2 ∧ |x.im| ≤ π ∧ cuspDepth c l0 x = c.terminalDepth + 10}

def harmonicPartBound (c : ConstantChoice) (l0 : ℝ) : ℝ := sSup ((fun x => logNorm (deriv (twistCoordOfLog l0) x / twistCoordOfLog l0 x)) '' terminalDepthLevelSet c l0)

def twoLogCosecantArgBound (P : LengthIndependentData) : ℝ := 2 * P.halfBaseModulus + P.bumpRadius + 2 * P.sliceParam + 10

structure EndRegionHypotheses (P : LengthIndependentData) : Prop where
  standardHypotheses : P.StandardHypotheses
  punctureEstimatesHold : PunctureEstimatesHold
  latticeBumpSumProperties : LatticeBumpSumProperties
  twoLogCosecantProfileProperties : TwoLogCosecantProfileProperties
  profileProperties : ProfileFunctionProperties
  arctanhProperties : TwoArtanhHalfProperties
  regularizedMaxSecondDerivSumGeMin : RegularizedMaxSecondDerivSumGeMin
  traceSecondDerivRules : TraceSecondDerivRules
  periodicCosecantProfileProperties : PeriodicCosecantProfileProperties
  hundred_mul_sum_le_baseBound : 100 * (P.halfBaseModulus + P.bumpRadius + P.sliceParam + 10) ≤ P.baseBound
  periodicCollarStretch_eq_of_abs_le : ∀ B, P.baseBound - 1 < B → ∀ u, |u| ≤ P.basePuncture / 4 →
    periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u = (P.halfBaseModulus + B + 2 * P.sliceParam) / π * TubeModelGeometry.arctanSinh (48 * u / P.basePuncture)
  periodicCollarStretch_neg : ∀ B, P.baseBound - 1 < B → ∀ u, periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (-u) = -periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u
  periodicCollarStretch_add_period : ∀ B, P.baseBound - 1 < B → ∀ u,
    periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (u + P.halfBaseModulus) = periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u + (P.halfBaseModulus + B)
  quasiPeriodicStep_eq_one : ∀ u, P.basePuncture / 48 ≤ u → u ≤ P.halfBaseModulus - P.basePuncture / 48 → quasiPeriodicStep P.basePuncture P.halfBaseModulus u = 1
  bound_le_massConst : 2 * regularizedProfileBound + 2 * harmonicPartBound P.constants P.baseModulus + 2 * Real.log (twoLogCosecantArgBound P) + 2 ≤ P.massConst
  exists_pos_le_traceSecondDeriv_bump_on_annulus : ∃ c0 : ℝ, 0 < c0 ∧ (∀ z : ℂ, P.baseModulus / 8 ≤ ‖z‖ → ‖z‖ ≤ P.baseModulus / 2 + 8 → c0 ≤ traceSecondDeriv (logPoleBump P.transition P.bumpRadius) z) ∧
    ∃ C, (∀ x, deriv (deriv P.smoothing) x ≤ C) ∧ 2 * C / P.sliceParam < c0

variable {P : LengthIndependentData}

lemma smoothStep_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le hx

lemma constants_bounds (h : EndRegionHypotheses P) : 20 ≤ P.constants.initialDepth ∧ 1 ≤ P.constants.lengthOffset ∧ P.constants.initialDepth + 2 ≤ P.constants.terminalDepth ∧
    100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus ∧ 1 ≤ P.sliceParam :=
  ⟨h.standardHypotheses.isAdmissible.twenty_le_initialDepth, h.standardHypotheses.isAdmissible.one_le_lengthOffset, h.standardHypotheses.isAdmissible.initialDepth_add_two_le_terminalDepth, h.standardHypotheses.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le, h.standardHypotheses.isAdmissible.one_le_neckShift⟩

lemma baseModulus_ge (h : EndRegionHypotheses P) : 2300 ≤ P.baseModulus := by
  obtain ⟨h1, h2, h3, h4, -⟩ := constants_bounds h; linarith

lemma rampedModulus_six (h : EndRegionHypotheses P) : P.rampedModulus 6 = P.baseModulus := (h.standardHypotheses.coordinateFamilySpec.contDiff_rampedModulus.2 6).2.1 (by norm_num)

lemma exp_neg_two_mul_baseModulus_le (h : EndRegionHypotheses P) : Real.exp (-(2 * P.baseModulus)) ≤ 1 / 4000 := by
  have h1 := Real.add_one_le_exp (2 * P.baseModulus)
  have h2 : Real.exp (-(2 * P.baseModulus)) * Real.exp (2 * P.baseModulus) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-(2 * P.baseModulus))
  have := baseModulus_ge h
  nlinarith

lemma basePuncture_bounds (h : EndRegionHypotheses P) : 0 < P.basePuncture ∧ P.basePuncture ≤ Real.exp (-(2 * P.baseModulus)) ∧ P.basePuncture ≤ 1 / 4000 := by
  have hp := (h.punctureEstimatesHold P.baseModulus (by linarith [baseModulus_ge h])).puncturePos_bounds
  have he := Real.exp_pos (-(2 * P.baseModulus))
  refine ⟨by unfold LengthIndependentData.basePuncture; linarith [hp.1], hp.2, le_trans hp.2 (exp_neg_two_mul_baseModulus_le h)⟩

lemma abs_of_mem_thickStrip_four {Y : ℂ} (hY : Y ∈ P.thickStrip 4) (hl : 0 ≤ P.halfBaseModulus) :
    |Y.re| < P.halfBaseModulus + P.bumpRadius + P.sliceParam + 4 := by
  obtain ⟨h1, h2⟩ := hY
  rw [abs_lt]; constructor <;> linarith

lemma deformedCoordinateAtBaseModulus_six (B : ℝ) (x : ℂ) : P.deformedCoordinateAtBaseModulus 6 B x =
    (periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (P.shearedCoordinate P.baseModulus 1 x).re : ℂ) + (P.shearedCoordinate P.baseModulus 1 x).im * I := by
  simp only [LengthIndependentData.deformedCoordinateAtBaseModulus, LengthIndependentData.collarStretch, Function.comp, smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 4),
    smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 2)]

lemma complexCoordinate_six (h : EndRegionHypotheses P) (B : ℝ) (x : ℂ) : P.complexCoordinate 6 B x = P.deformedCoordinateAtBaseModulus 6 B x +
    ((4 * π / 3 * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus (P.shearedCoordinate P.baseModulus 1 x).re) : ℝ) : ℂ) * I := by
  simp only [LengthIndependentData.complexCoordinate, LengthIndependentData.deformedCoordinate, LengthIndependentData.deformedCoordinateAtBaseModulus, LengthIndependentData.rotationAngle, rampedModulus_six h, smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 5),
    smoothStep_eq_one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 - 2), mul_one]

lemma re_complexCoordinate_six (h : EndRegionHypotheses P) (B : ℝ) (x : ℂ) :
    (P.complexCoordinate 6 B x).re = periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (P.shearedCoordinate P.baseModulus 1 x).re := by
  rw [complexCoordinate_six h, deformedCoordinateAtBaseModulus_six]; simp

theorem abs_arctan_le_abs (y : ℝ) : |Real.arctan y| ≤ |y| := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := by
    intro y hy
    have h1 := Real.le_tan (Real.arctan_nonneg.2 hy) (Real.arctan_lt_pi_div_two y)
    rwa [Real.tan_arctan] at h1
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (Real.arctan_nonneg.2 hy)]; exact key y hy
  · rw [abs_of_neg hy, abs_of_neg (Real.arctan_lt_zero.2 hy)]
    have := key (-y) (by linarith)
    rw [Real.arctan_neg] at this; linarith

theorem arctanSinh_one_le : TubeModelGeometry.arctanSinh 1 ≤ 1.36 := by
  unfold TubeModelGeometry.arctanSinh
  have h0 : Real.sinh 1 ≤ 1.36 := by
    rw [Real.sinh_eq]
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_pos (-1)
    linarith
  have := abs_arctan_le_abs (Real.sinh 1)
  have h3 : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.2 zero_le_one
  rw [abs_of_nonneg h3] at this
  linarith [le_abs_self (Real.arctan (Real.sinh 1))]

lemma periodicCollarStretch_basePuncture_le (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) :
    periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (P.basePuncture / 48) ≤ B / 2 - (P.bumpRadius + P.sliceParam + 4) := by
  obtain ⟨hs0, -, -⟩ := basePuncture_bounds h
  rw [h.periodicCollarStretch_eq_of_abs_le B (by linarith) _ (by rw [abs_of_pos (by positivity)]; linarith)]
  have e : 48 * (P.basePuncture / 48) / P.basePuncture = 1 := by field_simp
  rw [e]
  have hss := (constants_bounds h).2.2.2.2
  have hl := baseModulus_ge h
  have hbig := h.hundred_mul_sum_le_baseBound
  have hP0 : P.halfBaseModulus = P.baseModulus / 2 := rfl
  have hR : P.bumpRadius = P.baseModulus + 10 := rfl
  have hpos : 0 ≤ (P.halfBaseModulus + B + 2 * P.sliceParam) / π := by
    apply div_nonneg _ Real.pi_pos.le; rw [hP0]; linarith
  have h1 := mul_le_mul_of_nonneg_left arctanSinh_one_le hpos
  have h2 : (P.halfBaseModulus + B + 2 * P.sliceParam) / π * 1.36 ≤ (P.halfBaseModulus + B + 2 * P.sliceParam) * 0.44 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    have := Real.pi_gt_d2
    have : 0 ≤ P.halfBaseModulus + B + 2 * P.sliceParam := by rw [hP0]; linarith
    nlinarith
  have hbig' : 100 * (P.baseModulus / 2 + (P.baseModulus + 10) + P.sliceParam + 10) ≤ P.baseBound := hbig
  rw [hP0] at h1 h2
  rw [hR, hP0]
  linarith

lemma le_periodicCollarStretch_halfBaseModulus_sub (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) :
    B / 2 + P.halfBaseModulus + P.bumpRadius + P.sliceParam + 4 ≤ periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (P.halfBaseModulus - P.basePuncture / 48) := by
  have e : P.halfBaseModulus - P.basePuncture / 48 = -(P.basePuncture / 48) + P.halfBaseModulus := by ring
  rw [e, h.periodicCollarStretch_add_period B (by linarith), h.periodicCollarStretch_neg B (by linarith)]
  have := periodicCollarStretch_basePuncture_le h hB
  linarith

lemma bounds_of_periodicCollarStretch_mem_strip (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {u : ℝ}
    (h1 : -(P.bumpRadius + P.sliceParam + 4) < periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u - B / 2)
    (h2 : periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u - B / 2 < P.halfBaseModulus + P.bumpRadius + P.sliceParam + 4) :
    P.basePuncture / 48 ≤ u ∧ u ≤ P.halfBaseModulus - P.basePuncture / 48 := by
  have hm : StrictMono (periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B) :=
    strictMono_of_deriv_pos fun u => h.standardHypotheses.isAdmissible.isSmoothDiffeoFamily_collarStretch.2 1 B zero_le_one le_rfl (by linarith) u
  constructor
  · by_contra hc; push Not at hc
    have := hm hc; have := periodicCollarStretch_basePuncture_le h hB; linarith
  · by_contra hc; push Not at hc
    have := hm hc; have := le_periodicCollarStretch_halfBaseModulus_sub h hB; linarith

lemma complexCoordinate_six_eq_of_mem_thickStrip (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound ≤ B) {x : ℂ}
    (hY : P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4) : P.complexCoordinate 6 B x = P.deformedCoordinateAtBaseModulus 6 B x := by
  obtain ⟨h1, h2⟩ := hY
  simp only [sub_re, ofReal_re] at h1 h2
  rw [re_complexCoordinate_six h] at h1 h2
  obtain ⟨u1, u2⟩ := bounds_of_periodicCollarStretch_mem_strip h hB h1 h2
  rw [complexCoordinate_six h, h.quasiPeriodicStep_eq_one _ u1 u2]; simp

end MonopoleEquations.CuspDensityMaxSubsolution
