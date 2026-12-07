import MonopoleEquations.ThinTubeGluing.SechWarpedFrame
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric Complex
open scoped Real
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

lemma quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ]
lemma star_quaternionExpJ (α : ℝ) : star (quaternionExpJ α) = quaternionExpJ (-α) := by
  ext <;> simp [quaternionExpJ, Real.sin_neg, Real.cos_neg]
lemma quaternionExpJ_mul (a b : ℝ) : quaternionExpJ a * quaternionExpJ b = quaternionExpJ (a + b) := by
  ext <;> simp [quaternionExpJ, Real.cos_add, Real.sin_add] <;> ring
lemma norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := by
  have h1 : Quaternion.normSq (quaternionExpJ α) = 1 := by
    rw [Quaternion.normSq_def']; simp [quaternionExpJ]
  rw [Quaternion.normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg (quaternionExpJ α)]
lemma contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have e : quaternionExpJ = fun b => Real.cos b • (1 : ℍ) + Real.sin b • quaternionMk 0 0 1 0 := by
    funext b; ext <;> simp [quaternionExpJ]
  rw [e]; exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma star_rotationLift_one (α : ℝ) : star (rotationLift α (1 : GaugeAmbientAlgebra 2 2)) = (quaternionExpJ (α / 2), quaternionExpJ (-(α / 2)), 1) := by
  simp only [rotationLift, Prod.star_def, star_quaternionExpJ, star_one]; congr 2; ring_nf

lemma leftRightMulCLM_quaternionExpJ (θ : ℝ) (v : RealFourSpace) : leftRightMulCLM (quaternionExpJ (-(θ / 4))) (quaternionExpJ (θ / 4)) v =
    WithLp.toLp 2 ![Real.cos (θ / 2) * v 0 + Real.sin (θ / 2) * v 2, v 1,
      -Real.sin (θ / 2) * v 0 + Real.cos (θ / 2) * v 2, v 3] := by
  have hc : Real.cos (θ / 2) = Real.cos (θ / 4) ^ 2 - Real.sin (θ / 4) ^ 2 := by
    rw [show θ / 2 = 2 * (θ / 4) by ring, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (θ / 4)]
  have hs : Real.sin (θ / 2) = 2 * Real.sin (θ / 4) * Real.cos (θ / 4) := by
    rw [show θ / 2 = 2 * (θ / 4) by ring, Real.sin_two_mul]
  have h1 := Real.sin_sq_add_cos_sq (θ / 4)
  ext m; fin_cases m <;>
    simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, quaternionExpJ, Fin.sum_univ_four, Real.sin_neg, Real.cos_neg, hc, hs] <;>
    first | ring1 | linear_combination (-(v 1)) * h1 | linear_combination (-(v 3)) * h1 |
      linear_combination (-(v 1) - v 3) * h1 | linear_combination (-(v 0) - v 2) * h1 |
      linear_combination (-(v 0)) * h1 | linear_combination (-(v 2)) * h1 |
      linear_combination (v 1) * h1 | linear_combination (v 3) * h1 | linear_combination (v 1 + v 3) * h1

def complexProjection : RealFourSpace →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).smulRight (1 : ℂ) +
  (EuclideanSpace.proj (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ).smulRight I

lemma complexProjection_apply (y : RealFourSpace) : complexProjection y = ⟨y 0, y 2⟩ := by apply Complex.ext <;> simp [complexProjection]

lemma norm_complexProjection_le (y : RealFourSpace) : ‖complexProjection y‖ ≤ ‖y‖ := by
  rw [complexProjection_apply, Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp [Fin.sum_univ_four]; nlinarith [sq_nonneg (y 1), sq_nonneg (y 3)]

def baseCylinderPoint (x₀ : RealFourSpace) : ℂ := threeHalvesPow (planeComplexCoord x₀)
def baseArg (x₀ : RealFourSpace) : ℝ := arg (planeComplexCoord x₀)
def baseCoshRe (x₀ : RealFourSpace) : ℝ := Real.cosh (baseCylinderPoint x₀).re
def baseCoshIm (x₀ : RealFourSpace) : ℝ := Real.cosh (baseCylinderPoint x₀).im
def translatedCylinderPoint (x₀ y : RealFourSpace) : ℂ := baseCylinderPoint x₀ + complexProjection y
def pulledChart (x₀ y : RealFourSpace) : RealFourSpace := ofCoords (twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)) (x₀ 1 + y 1 / baseCoshRe x₀) (x₀ 3 + y 3 / baseCoshIm x₀)
def chartBranchArg (x₀ y : RealFourSpace) : ℝ := branchArg (baseArg x₀) (translatedCylinderPoint x₀ y)
def spinFrameChange (x₀ y : RealFourSpace) : SpinGaugeMonoid 2 2 := star (rotationLift (chartBranchArg x₀ y / 2) 1)
def complexCoordFrame (x₀ : RealFourSpace) : Frame := warpedFrame (baseCylinderPoint x₀).re (baseCylinderPoint x₀).im

variable {x₀ : RealFourSpace} {y : RealFourSpace}

lemma threeHalvesRadius_eq_norm (x : RealFourSpace) : threeHalvesRadius x = ‖threeHalvesPow (planeComplexCoord x)‖ := rfl
lemma threeHalvesPow_zero : threeHalvesPow 0 = 0 := by
  rw [threeHalvesPow, Complex.zero_cpow (by norm_num)]
lemma complexCoord_ne_zero_of_three_le (hx : 3 ≤ threeHalvesRadius x₀) : planeComplexCoord x₀ ≠ 0 := by
  intro h; rw [threeHalvesRadius_eq_norm, h, threeHalvesPow_zero, norm_zero] at hx; linarith
lemma complexCoord_ofCoords (u : ℂ) (δ μ : ℝ) : planeComplexCoord (ofCoords u δ μ) = u := by apply Complex.ext <;> simp [planeComplexCoord, ofCoords]
lemma ofCoords_apply_one (u : ℂ) (δ μ : ℝ) : ofCoords u δ μ 1 = δ := by simp [ofCoords]
lemma ofCoords_apply_three (u : ℂ) (δ μ : ℝ) : ofCoords u δ μ 3 = μ := by simp [ofCoords]
lemma ofCoords_complexCoord (x : RealFourSpace) : ofCoords (planeComplexCoord x) (x 1) (x 3) = x := by ext i; fin_cases i <;> simp [planeComplexCoord, ofCoords]

lemma translatedCylinderPoint_re (y : RealFourSpace) : (translatedCylinderPoint x₀ y).re = (baseCylinderPoint x₀).re + y 0 := by simp [translatedCylinderPoint, complexProjection_apply]
lemma translatedCylinderPoint_im (y : RealFourSpace) : (translatedCylinderPoint x₀ y).im = (baseCylinderPoint x₀).im + y 2 := by simp [translatedCylinderPoint, complexProjection_apply]

lemma translatedCylinderPoint_mem_branchHalfPlane (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) : translatedCylinderPoint x₀ y ∈ branchHalfPlane (baseArg x₀) :=
  mem_branchHalfPlane_of_norm_sub_lt_one (complexCoord_ne_zero_of_three_le hx) (by rw [← threeHalvesRadius_eq_norm]; linarith)
    (by rw [show translatedCylinderPoint x₀ y - threeHalvesPow (planeComplexCoord x₀) = complexProjection y by simp [translatedCylinderPoint, baseCylinderPoint]]
        exact (norm_complexProjection_le y).trans_lt (mem_ball_zero_iff.1 hy))

lemma baseArg_mem_Ioc (x₀ : RealFourSpace) : baseArg x₀ ∈ Ioc (-π) π := ⟨neg_pi_lt_arg _, arg_le_pi _⟩

lemma norm_translatedCylinderPoint_mem_Ioo (hy : y ∈ ball (0 : RealFourSpace) 1) : threeHalvesRadius x₀ - 1 < ‖translatedCylinderPoint x₀ y‖ ∧ ‖translatedCylinderPoint x₀ y‖ < threeHalvesRadius x₀ + 1 := by
  have h1 : ‖complexProjection y‖ < 1 := (norm_complexProjection_le y).trans_lt (mem_ball_zero_iff.1 hy)
  have h2 := norm_add_le (baseCylinderPoint x₀) (complexProjection y)
  have h3 := norm_sub_norm_le (baseCylinderPoint x₀) (-(complexProjection y))
  rw [norm_neg, sub_neg_eq_add] at h3
  rw [threeHalvesRadius_eq_norm]; simp only [translatedCylinderPoint, baseCylinderPoint] at *
  constructor <;> linarith

lemma threeHalvesPow_pulledChart_eq_or_eq_neg (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) :
    threeHalvesPow (planeComplexCoord (pulledChart x₀ y)) = translatedCylinderPoint x₀ y ∨ threeHalvesPow (planeComplexCoord (pulledChart x₀ y)) = -translatedCylinderPoint x₀ y := by
  rw [pulledChart, complexCoord_ofCoords]
  rcases arg_twoThirdsPowBranch_cases (baseArg_mem_Ioc x₀) (translatedCylinderPoint_mem_branchHalfPlane hx hy) with h | h | h
  · exact Or.inl h.2
  · exact Or.inr h.2
  · exact Or.inr h.2

lemma threeHalvesRadius_pulledChart (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) : threeHalvesRadius (pulledChart x₀ y) = ‖translatedCylinderPoint x₀ y‖ := by
  rw [threeHalvesRadius_eq_norm]; rcases threeHalvesPow_pulledChart_eq_or_eq_neg hx hy with h | h <;> rw [h]; rw [norm_neg]

lemma pulledChart_zero (hx : 3 ≤ threeHalvesRadius x₀) : pulledChart x₀ 0 = x₀ := by
  have h0 : translatedCylinderPoint x₀ 0 = baseCylinderPoint x₀ := by simp [translatedCylinderPoint]
  rw [pulledChart, h0]
  have : twoThirdsPowBranch (baseArg x₀) (baseCylinderPoint x₀) = planeComplexCoord x₀ := twoThirdsPowBranch_arg_threeHalvesPow (complexCoord_ne_zero_of_three_le hx)
  rw [this]; simp [ofCoords_complexCoord]

lemma pulledChart_inj (hx : 3 ≤ threeHalvesRadius x₀) {y y' : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) (hy' : y' ∈ ball (0 : RealFourSpace) 1)
    (e : pulledChart x₀ y = pulledChart x₀ y') : y = y' := by
  have hp : 0 < baseCoshRe x₀ := Real.cosh_pos _
  have hq : 0 < baseCoshIm x₀ := Real.cosh_pos _
  have e1 := congrArg planeComplexCoord e
  rw [pulledChart, pulledChart, complexCoord_ofCoords, complexCoord_ofCoords] at e1
  have e2 := eq_of_twoThirdsPowBranch_eq (translatedCylinderPoint_mem_branchHalfPlane hx hy) (translatedCylinderPoint_mem_branchHalfPlane hx hy') e1
  have e3 := congrArg (fun x : RealFourSpace => x 1) e
  have e4 := congrArg (fun x : RealFourSpace => x 3) e
  simp only [pulledChart, ofCoords_apply_one, ofCoords_apply_three] at e3 e4
  have r := congrArg Complex.re e2
  have i := congrArg Complex.im e2
  rw [translatedCylinderPoint_re, translatedCylinderPoint_re] at r; rw [translatedCylinderPoint_im, translatedCylinderPoint_im] at i
  have e3' : y 1 = y' 1 := by field_simp at e3; linarith
  have e4' : y 3 = y' 3 := by field_simp at e4; linarith
  ext j; fin_cases j
  · simpa using (by linarith : y 0 = y' 0)
  · simpa using e3'
  · simpa using (by linarith : y 2 = y' 2)
  · simpa using e4'

lemma radialCutoff_eq_zero_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : radialCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma firstFiberWarp_eq_cosh_of_one_le_norm {u : ℂ} (h : 1 ≤ ‖threeHalvesPow u‖) : branchedCoverMetric.firstFiberWarp u = Real.cosh (threeHalvesPow u).re := by
  simp [branchedCoverMetric, warpedMetric, radialCutoff_eq_zero_of_one_le_norm h]
lemma secondFiberWarp_eq_cosh_of_one_le_norm {u : ℂ} (h : 1 ≤ ‖threeHalvesPow u‖) : branchedCoverMetric.secondFiberWarp u = Real.cosh (threeHalvesPow u).im := by
  simp [branchedCoverMetric, warpedMetric, radialCutoff_eq_zero_of_one_le_norm h]
lemma logConformalFactor_eq_of_one_le_norm {u : ℂ} (hu : u ≠ 0) (h : 1 ≤ ‖threeHalvesPow u‖) : branchedCoverMetric.logConformalFactor u = Real.log (3 / 2) + Real.log ‖u‖ / 2 := by
  simp [branchedCoverMetric, hu, radialCutoff_eq_zero_of_one_le_norm h]

lemma firstFiberWarp_pulledChart (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) :
    branchedCoverMetric.firstFiberWarp (planeComplexCoord (pulledChart x₀ y)) = Real.cosh ((baseCylinderPoint x₀).re + y 0) := by
  have h1 : 1 ≤ ‖threeHalvesPow (planeComplexCoord (pulledChart x₀ y))‖ := by
    rw [← threeHalvesRadius_eq_norm, threeHalvesRadius_pulledChart hx hy]; linarith [(norm_translatedCylinderPoint_mem_Ioo (x₀ := x₀) hy).1]
  rw [firstFiberWarp_eq_cosh_of_one_le_norm h1]
  rcases threeHalvesPow_pulledChart_eq_or_eq_neg hx hy with h | h <;> rw [h]
  · rw [translatedCylinderPoint_re]
  · rw [Complex.neg_re, Real.cosh_neg, translatedCylinderPoint_re]

lemma secondFiberWarp_pulledChart (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) :
    branchedCoverMetric.secondFiberWarp (planeComplexCoord (pulledChart x₀ y)) = Real.cosh ((baseCylinderPoint x₀).im + y 2) := by
  have h1 : 1 ≤ ‖threeHalvesPow (planeComplexCoord (pulledChart x₀ y))‖ := by
    rw [← threeHalvesRadius_eq_norm, threeHalvesRadius_pulledChart hx hy]; linarith [(norm_translatedCylinderPoint_mem_Ioo (x₀ := x₀) hy).1]
  rw [secondFiberWarp_eq_cosh_of_one_le_norm h1]
  rcases threeHalvesPow_pulledChart_eq_or_eq_neg hx hy with h | h <;> rw [h]
  · rw [translatedCylinderPoint_im]
  · rw [Complex.neg_im, Real.cosh_neg, translatedCylinderPoint_im]

lemma exp_neg_logConformalFactor_pulledChart (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) :
    Real.exp (-branchedCoverMetric.logConformalFactor (planeComplexCoord (pulledChart x₀ y))) = 2 / 3 * Real.exp (-(1 / 3) * Real.log ‖translatedCylinderPoint x₀ y‖) := by
  have h1 : 1 ≤ ‖threeHalvesPow (planeComplexCoord (pulledChart x₀ y))‖ := by
    rw [← threeHalvesRadius_eq_norm, threeHalvesRadius_pulledChart hx hy]; linarith [(norm_translatedCylinderPoint_mem_Ioo (x₀ := x₀) hy).1]
  have hz := ne_zero_of_mem_branchHalfPlane (translatedCylinderPoint_mem_branchHalfPlane hx hy)
  have hu : planeComplexCoord (pulledChart x₀ y) = twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y) := by rw [pulledChart, complexCoord_ofCoords]
  rw [logConformalFactor_eq_of_one_le_norm (by rw [hu]; exact twoThirdsPowBranch_ne_zero _ _) h1, hu, norm_twoThirdsPowBranch _ hz,
    Real.log_rpow (norm_pos_iff.2 hz), neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]
  congr 1
  · norm_num
  · congr 1; ring

lemma branchDeriv_eq_polar (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) :
    2 / 3 * Complex.exp (-(1 / 3) * branchLog (baseArg x₀) (translatedCylinderPoint x₀ y)) =
      ((Real.exp (-branchedCoverMetric.logConformalFactor (planeComplexCoord (pulledChart x₀ y))) : ℝ) : ℂ) * Complex.exp ((((-(chartBranchArg x₀ y / 2)) : ℝ) : ℂ) * I) := by
  rw [exp_neg_third_mul_branchLog, exp_neg_logConformalFactor_pulledChart hx hy, chartBranchArg]; push_cast; ring
end BranchedChartPullback
end MonopoleEquations
