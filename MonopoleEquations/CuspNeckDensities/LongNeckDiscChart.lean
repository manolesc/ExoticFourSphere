import MonopoleEquations.CuspNeckDensities.LongNeckSurfacePoint
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


def neckRadiusRatio (P : LengthIndependentData) : ℝ := 1 / (4 * P.thickRadius)

structure IsNeckCentre (P : LengthIndependentData) (l : ℝ) (ζ : ℂ) (X ε : ℝ) : Prop where
  three_mul_baseModulus_le : 3 * P.baseModulus ≤ l
  coord_ne_zero : ζ ≠ 0
  depth_eq_neg_logNorm : X = -logNorm ζ
  thickRadius_le_depth : P.thickRadius ≤ X
  depth_le_two_mul_sub_thickRadius : X ≤ 2 * l - P.thickRadius
  radius_eq : ε = neckRadiusRatio P * min X (2 * l - X)

def neckDiscChart (P : LengthIndependentData) (l ε : ℝ) (ζ ξ : ℂ) : ℂ := surfacePoint P l (ζ * exp (ε * ξ))

def holomorphicCoordAtModulus (P : LengthIndependentData) (l l' X ε : ℝ) (y : ℂ) : ℂ :=
  (((lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X - lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') (X - ε * y.re)) / ε : ℝ) : ℂ) + y.im * I

def densityOfHolomorphicCoord (P : LengthIndependentData) (l l' X ε : ℝ) (w : ℂ) : ℝ :=
  selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l') (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X - ε * w.re) +
    farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l') (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X - ε * w.re) + 2 * Real.log ε
def densityAtModulus (P : LengthIndependentData) (l l' X ε : ℝ) (y : ℂ) : ℝ := densityOfHolomorphicCoord P l l' X ε (holomorphicCoordAtModulus P l l' X ε y)
def modulusOfTime (l τ₀ σ : ℝ) : ℝ := l * Real.exp (-(σ - τ₀))
def holomorphicCoordFamily (P : LengthIndependentData) (l X ε τ₀ : ℝ) (q : ℝ × ℂ) : ℂ := holomorphicCoordAtModulus P l (modulusOfTime l τ₀ q.1) X ε q.2
def densityFamily (P : LengthIndependentData) (l X ε τ₀ : ℝ) (q : ℝ × ℂ) : ℝ := densityAtModulus P l (modulusOfTime l τ₀ q.1) X ε q.2
def angleShear (ε : ℝ) (y : ℂ) : ℝ := -(ε * y.im)
def twoArtanhHalfChart (ζ' : ℂ) (ε : ℝ) (w : ℂ) : ℂ := twoArtanhHalf (ζ' * exp (ε * w))

variable {P : LengthIndependentData} {l l' X ε : ℝ} {ζ : ℂ}

theorem le_thickRadius (hS : P.StandardHypotheses) : 32 ≤ P.thickRadius := by
  have := constant_bounds hS; unfold LengthIndependentData.thickRadius; linarith
theorem neckRadiusRatio_bounds (hS : P.StandardHypotheses) : 0 < neckRadiusRatio P ∧ neckRadiusRatio P ≤ 1 / 128 ∧ neckRadiusRatio P * P.thickRadius = 1 / 4 := by
  have a := le_thickRadius hS
  have p : 0 < P.thickRadius := by linarith
  refine ⟨by unfold neckRadiusRatio; positivity, ?_, by unfold neckRadiusRatio; field_simp⟩
  unfold neckRadiusRatio
  apply one_div_le_one_div_of_le (by norm_num); linarith

theorem IsNeckCentre.radius_bounds (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) : 1 / 4 ≤ ε ∧ ε ≤ neckRadiusRatio P * X ∧ ε ≤ neckRadiusRatio P * (2 * l - X) ∧ ε ≤ l / 128 := by
  obtain ⟨r0, r1, r2⟩ := neckRadiusRatio_bounds hS
  have h1 : P.thickRadius ≤ min X (2 * l - X) := le_min c.thickRadius_le_depth (by linarith [c.depth_le_two_mul_sub_thickRadius])
  have h2 := min_le_left X (2 * l - X)
  have h3 := min_le_right X (2 * l - X)
  have a := le_thickRadius hS
  rw [c.radius_eq]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have : min X (2 * l - X) ≤ l := by linarith
  nlinarith

theorem IsNeckCentre.depth_sub_radius_mul_bounds (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) {u : ℝ} (hu : |u| ≤ 1) :
    P.constants.terminalDepth + 9 ≤ X - ε * u ∧ X - ε * u ≤ 2 * l - (P.constants.terminalDepth + 9) := by
  obtain ⟨r0, r1, r2⟩ := neckRadiusRatio_bounds hS
  obtain ⟨e0, e1, e2, -⟩ := c.radius_bounds hS
  have a := le_thickRadius hS
  have ha : P.thickRadius = P.constants.terminalDepth + 10 := rfl
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have k1 : ε * u ≤ ε := by nlinarith
  have k2 : -ε ≤ ε * u := by nlinarith
  have k3 : (1 - neckRadiusRatio P) * P.thickRadius ≤ (1 - neckRadiusRatio P) * X := mul_le_mul_of_nonneg_left c.thickRadius_le_depth (by linarith)
  have k4 : (1 - neckRadiusRatio P) * P.thickRadius ≤ (1 - neckRadiusRatio P) * (2 * l - X) :=
    mul_le_mul_of_nonneg_left (by linarith [c.depth_le_two_mul_sub_thickRadius]) (by linarith)
  constructor <;> nlinarith

theorem abs_re_le_one_and_abs_im_lt_one_of_mem_ball {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) : |y.re| ≤ 1 ∧ |y.im| < 1 := by
  rw [mem_ball_zero_iff] at hy
  exact ⟨(Complex.abs_re_le_norm y).trans hy.le, (Complex.abs_im_le_norm y).trans_lt hy⟩

theorem IsNeckCentre.neg_logNorm_mul_exp_eq (c : IsNeckCentre P l ζ X ε) (y : ℂ) : -logNorm (ζ * exp (ε * y)) = X - ε * y.re := by
  rw [logNorm_mul_exp c.coord_ne_zero, c.depth_eq_neg_logNorm]; simp; ring

theorem IsNeckCentre.isNeckPoint_mul_exp_of_mem_ball (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    IsNeckPoint P l (ζ * exp (ε * y)) := by
  refine ⟨mul_ne_zero c.coord_ne_zero (Complex.exp_ne_zero _), ?_⟩
  rw [c.neg_logNorm_mul_exp_eq]; exact c.depth_sub_radius_mul_bounds hS (abs_re_le_one_and_abs_im_lt_one_of_mem_ball hy).1

theorem IsNeckCentre.baseModulus_le (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) : P.baseModulus ≤ l := by
  have := constant_bounds hS; linarith [c.three_mul_baseModulus_le]

theorem lineNeckRescale_sub_re_holomorphicCoordAtModulus (he : ε ≠ 0) (y : ℂ) : lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X - ε * (holomorphicCoordAtModulus P l l' X ε y).re =
    lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') (X - ε * y.re) := by
  simp only [holomorphicCoordAtModulus, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  field_simp; ring

theorem radialNeckRescale_mul_exp (c : IsNeckCentre P l ζ X ε) (he : ε ≠ 0) (y : ℂ) : radialNeckMap P.profile P.profileInv l l' (ζ * exp (ε * y)) =
    radialNeckMap P.profile P.profileInv l l' ζ * exp (ε * holomorphicCoordAtModulus P l l' X ε y) := by
  simp only [radialNeckMap]
  rw [c.neg_logNorm_mul_exp_eq, ← c.depth_eq_neg_logNorm, Complex.ofReal_exp, Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  have hy : y = (y.re : ℂ) + y.im * I := (Complex.re_add_im y).symm
  have he' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  simp only [holomorphicCoordAtModulus]
  push_cast
  conv_lhs => rw [hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
  field_simp
  ring

end MonopoleEquations.LongNeckCharts
