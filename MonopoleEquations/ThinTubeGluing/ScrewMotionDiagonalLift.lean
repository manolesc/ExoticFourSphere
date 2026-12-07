import MonopoleEquations.ThinTubeGluing.TubeChartPullback
import MonopoleEquations.APrioriEstimates.ChartLiftOverlap
import MonopoleEquations.ConnectionsAndCurvature.TransitionComposition
import MonopoleEquations.ConnectionsAndCurvature.TransitionFieldEquations
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

def screwMotionDiagonalLift (m : ℤ) : SpinGaugeMonoid 2 2 := diagonalGaugeElement (quaternionExpJ (-(m : ℝ) * thirdTurnAngle / 2)) (quaternionExpJ ((m : ℝ) * thirdTurnAngle / 2))

theorem quaternionExpJ_mul_quaternionExpJ (a b : ℝ) : quaternionExpJ a * quaternionExpJ b = quaternionExpJ (a + b) := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> simp [quaternionExpJ, quaternionMk, Real.cos_add, Real.sin_add] <;> ring

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ, quaternionMk]

theorem star_quaternionExpJ (a : ℝ) : star (quaternionExpJ a) = quaternionExpJ (-a) := by
  ext <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> simp [quaternionExpJ, quaternionMk, Real.cos_neg, Real.sin_neg]

theorem norm_quaternionExpJ (a : ℝ) : ‖quaternionExpJ a‖ = 1 := by
  have h : ‖quaternionExpJ a‖ * ‖quaternionExpJ a‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]
    rw [Quaternion.normSq_def']; simp [quaternionExpJ, quaternionMk, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (quaternionExpJ a)]

theorem screwMotionDiagonalLift_mul (m m' : ℤ) : screwMotionDiagonalLift m * screwMotionDiagonalLift m' = screwMotionDiagonalLift (m + m') := by
  simp only [screwMotionDiagonalLift, diagonalGaugeElement_mul, quaternionExpJ_mul_quaternionExpJ]; congr 2 <;> push_cast <;> ring_nf

theorem screwMotionDiagonalLift_zero : screwMotionDiagonalLift 0 = 1 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl)) <;> simp [screwMotionDiagonalLift, diagonalGaugeElement, quaternionExpJ_zero]
  fin_cases i <;> simp [quaternionExpJ_zero]

theorem screwMotionDiagonalLift_mem_unitary (m : ℤ) : screwMotionDiagonalLift m ∈ unitary (SpinGaugeMonoid 2 2) := diagonalGaugeElement_mem_unitary (norm_quaternionExpJ _) (norm_quaternionExpJ _)

theorem screwMotionLift_eq : screwMotionLift = ((![quaternionExpJ (-(thirdTurnAngle / 2)), quaternionExpJ (-(thirdTurnAngle / 2))] : Fin 2 → ℍ), (1 : Fin 2 → ℂ)) := by
  have key : quaternionExpJ (Real.pi * 6⁻¹) * star (imaginaryUnits 1) = quaternionExpJ (-(thirdTurnAngle / 2)) := by
    have : star (imaginaryUnits 1) = quaternionExpJ (-(Real.pi / 2)) := by
      ext <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> simp [imaginaryUnits, quaternionExpJ, quaternionMk, Real.cos_neg, Real.sin_neg]
    rw [this, quaternionExpJ_mul_quaternionExpJ]; congr 1; simp only [thirdTurnAngle]; ring
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [screwMotionLift, typeIsotropy, torusExp, baseType, imaginaryUnitGauge, key]
  · fin_cases i <;> simp [screwMotionLift, typeIsotropy, torusExp, baseType, imaginaryUnitGauge]

theorem rotationLift_screwMotionLift : rotationLift thirdTurnAngle screwMotionLift = screwMotionDiagonalLift 1 := by
  rw [screwMotionLift_eq]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl))
  · simp [rotationLift, screwMotionDiagonalLift, diagonalGaugeElement]
  · simp [rotationLift, screwMotionDiagonalLift, diagonalGaugeElement]
  · fin_cases i <;> simp [rotationLift, screwMotionDiagonalLift, diagonalGaugeElement, neg_div]

end MonopoleEquations.CoveringPushforward
