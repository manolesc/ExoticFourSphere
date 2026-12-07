import MonopoleEquations.CuspNeckDensities.LogSincAndLineNeckRescale
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


theorem selfInteractionTerm_add_farInteractionTerm_add_log_eq [Fact ProfileFunctionProperties] {A l' ν Y r lam : ℝ} (hA : 0 < A) (hl' : 0 < l') (h0 : 0 ≤ ν) (h1 : ν ≤ 2 * l') (hY : 0 < Y)
    (hr : 0 < r) (hlam : lam = ν ∨ lam = 2 * l' - ν) :
    selfInteractionTerm A (2 * l' + 2 * A)⁻¹ lam + farInteractionTerm A (2 * l' + 2 * A)⁻¹ lam + 2 * Real.log (r * Y) =
      -2 * Real.log (A / Y + ν / Y) + 2 * Real.log (A * r) - 2 * logSincPi ((2 * l' + 2 * A)⁻¹ * (A + ν)) +
        2 * logSincPi ((2 * l' + 2 * A)⁻¹ * A) := by
  have hT : 0 < 2 * l' + 2 * A := by positivity
  set t := (2 * l' + 2 * A)⁻¹ with ht
  have t0 : 0 < t := inv_pos.mpr hT
  have tT : t * (2 * l' + 2 * A) = 1 := inv_mul_cancel₀ hT.ne'
  have a1 : t * A < 1 := by nlinarith
  have a2 : t * (A + ν) < 1 := by nlinarith
  rw [← log_sin_difference_rescale_eq hA t0 h0 a2 hY hr]
  rcases hlam with rfl | rfl
  · rw [selfInteractionTerm_add_farInteractionTerm hA t0 a1 (by linarith) a2]
  · rw [selfInteractionTerm_add_farInteractionTerm hA t0 a1 (by linarith) (by nlinarith)]
    have : π * (t * (A + (2 * l' - ν))) = π - π * (t * (A + ν)) := by
      have : t * (A + (2 * l' - ν)) = 1 - t * (A + ν) := by linarith
      rw [this]; ring
    rw [this, Real.sin_pi_sub]

variable {P : LengthIndependentData}
namespace NeckChartParameters
variable (i : NeckChartParameters P)
def decayFactor (q : ℝ × ℂ) : ℝ := Real.exp (-(q.1 - i.centreTime))
def rescaledLevel (q : ℝ × ℂ) : ℝ := P.constants.lengthOffset / i.radius + i.neckCoordinate q / i.radius
def invDenominator (q : ℝ × ℂ) : ℝ := (2 * i.decayFactor q + 2 * (P.constants.lengthOffset / i.modulus))⁻¹
def sincArgument (q : ℝ × ℂ) : ℝ := i.rescaledLevel q * (i.radius / i.modulus) * i.invDenominator q
def sincArgumentBase (q : ℝ × ℂ) : ℝ := P.constants.lengthOffset / i.modulus * i.invDenominator q
def neckPotential (q : ℝ × ℂ) : ℝ := -2 * Real.log (i.rescaledLevel q) + 2 * Real.log (P.constants.lengthOffset * neckRadiusRatio P) - 2 * logSincPi (i.sincArgument q) + 2 * logSincPi (i.sincArgumentBase q)
end NeckChartParameters

theorem NeckChartParameters.sincArgument_eq (hS : P.StandardHypotheses) (i : NeckChartParameters P) (q : ℝ × ℂ) :
    i.sincArgument q = (2 * modulusOfTime i.modulus i.centreTime q.1 + 2 * P.constants.lengthOffset)⁻¹ * (P.constants.lengthOffset + i.neckCoordinate q) ∧
    i.sincArgumentBase q = (2 * modulusOfTime i.modulus i.centreTime q.1 + 2 * P.constants.lengthOffset)⁻¹ * P.constants.lengthOffset := by
  obtain ⟨a, b, -⟩ := i.modulus_pos_radius_pos hS
  have hA : 0 < P.constants.lengthOffset := by linarith [(constant_bounds hS).2.2.2.1]
  have e : (2 * modulusOfTime i.modulus i.centreTime q.1 + 2 * P.constants.lengthOffset)⁻¹ = i.invDenominator q / i.modulus := by
    have p : 0 < Real.exp (-(q.1 - i.centreTime)) := Real.exp_pos _
    simp only [NeckChartParameters.invDenominator, NeckChartParameters.decayFactor, modulusOfTime]
    field_simp
  rw [e]
  simp only [NeckChartParameters.sincArgument, NeckChartParameters.sincArgumentBase, NeckChartParameters.rescaledLevel]
  constructor <;> field_simp

theorem NeckChartParameters.bounds_at_basePoint [Fact NeckRescalingFamilyProperties] (hS : P.StandardHypotheses) {c : ℝ} (c0 : 0 < c)
    (hc : ∀ A A' x, 0 < A → A ≤ 3 * A' → A' ≤ 3 * A → 0 < x → x < A →
      c ≤ deriv (lineNeckRescale P.profile P.profileInv A A') x ∧ (x ≤ 5 / 6 * A → c * x ≤ lineNeckRescale P.profile P.profileInv A A' x)) (i : NeckChartParameters P) :
    c / 2 ≤ i.rescaledLevel (i.time, i.discPoint) ∧ i.sincArgument (i.time, i.discPoint) ∈ Icc 0 (1 - c / 14) ∧ i.sincArgumentBase (i.time, i.discPoint) ∈ Icc 0 (1 - c / 14) ∧
      c / 2 * i.radius ≤ i.neckCoordinate (i.time, i.discPoint) := by
  obtain ⟨a, b, -⟩ := i.modulus_pos_radius_pos hS
  obtain ⟨e, f⟩ := i.baseRadialFactor_bounds hS
  obtain ⟨g1, g2⟩ := modulusOfTime_bounds a i.abs_time_sub_centreTime_le_one
  have k := constant_bounds hS
  have hA : 0 < P.constants.lengthOffset := by linarith
  have hAl : 2 * P.constants.lengthOffset ≤ i.modulus := by have := hS.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := i.three_baseModulus_le_modulus; linarith
  have hYl := i.radius_le_modulus
  set l' := modulusOfTime i.modulus i.centreTime i.time with hl'
  have x0 : 0 < i.radius * i.baseRadialFactor := by positivity
  have x1 : i.radius * i.baseRadialFactor ≤ 129 / 128 * i.modulus := by nlinarith
  have n1 : c * (i.radius * i.baseRadialFactor) ≤ i.neckCoordinate (i.time, i.discPoint) :=
    (hc (2 * i.modulus) (2 * l') (i.radius * i.baseRadialFactor) (by linarith) (by linarith) (by linarith) x0 (by linarith)).2 (by linarith)
  have n2 : c * (127 / 128 * i.modulus) ≤ 2 * l' - i.neckCoordinate (i.time, i.discPoint) := by
    have s := lineNeckRescale_sub_left hS.isAdmissible.isNeckCoordinate (show 0 < 2 * i.modulus by linarith) (show 0 < 2 * l' by linarith) (i.radius * i.baseRadialFactor)
    have m1 := (lineNeckRescale_strictMono hS.isAdmissible.isNeckCoordinate (show 0 < 2 * i.modulus by linarith) (show 0 < 2 * l' by linarith)).monotone
      (show 127 / 128 * i.modulus ≤ 2 * i.modulus - i.radius * i.baseRadialFactor by linarith)
    have m2 := (hc (2 * i.modulus) (2 * l') (127 / 128 * i.modulus) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)).2 (by linarith)
    have : i.neckCoordinate (i.time, i.discPoint) = lineNeckRescale P.profile P.profileInv (2 * i.modulus) (2 * l') (i.radius * i.baseRadialFactor) := rfl
    linarith
  have n3 : c / 2 * i.radius ≤ i.neckCoordinate (i.time, i.discPoint) := by
    have cy : 0 < c * i.radius := by positivity
    nlinarith
  have hT : 0 < 2 * l' + 2 * P.constants.lengthOffset := by linarith
  obtain ⟨z1, z2⟩ := i.sincArgument_eq hS (i.time, i.discPoint)
  have cl : 0 < c * i.modulus := by positivity
  refine ⟨?_, ?_, ?_, n3⟩
  · simp only [NeckChartParameters.rescaledLevel]
    have : c / 2 ≤ i.neckCoordinate (i.time, i.discPoint) / i.radius := by rw [le_div_iff₀ b]; exact n3
    have : 0 ≤ P.constants.lengthOffset / i.radius := by positivity
    linarith
  · rw [z1, inv_mul_eq_div]
    constructor
    · apply div_nonneg _ hT.le; nlinarith
    · rw [div_le_iff₀ hT]; nlinarith
  · rw [z2, inv_mul_eq_div]
    constructor
    · positivity
    · rw [div_le_iff₀ hT]; nlinarith

end MonopoleEquations.LongNeckCharts
