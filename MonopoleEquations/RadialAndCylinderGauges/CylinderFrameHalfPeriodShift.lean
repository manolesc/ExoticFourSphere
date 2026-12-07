import MonopoleEquations.RadialAndCylinderGauges.PeriodicCompLog
import MonopoleEquations.RadialAndCylinderGauges.RotationLiftActionKernel
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace CylinderFramePeriodicity
open PlanarFieldEquations

theorem exp_add_piMulI (w : ℂ) : Complex.exp (w + piMulI) = -Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem im_add_piMulI (w : ℂ) : (w + piMulI).im = w.im + Real.pi := by simp [piMulI]

theorem cylinderMetric_add_piMulI (τ : ℝ) (w : ℂ) : (cylinderMetric τ).logConformalFactor (w + piMulI) = (cylinderMetric τ).logConformalFactor w ∧ (cylinderMetric τ).firstFiberWarp (w + piMulI) = (cylinderMetric τ).firstFiberWarp w ∧
    (cylinderMetric τ).secondFiberWarp (w + piMulI) = (cylinderMetric τ).secondFiberWarp w := by
  simp only [cylinderMetric, exp_add_piMulI]
  refine ⟨?_, ?_, ?_⟩ <;> simp [warpedMetric, radialCutoff, piMulI]

theorem ofCylinderFrame_toCylinderFrame (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ puncturedPlane) : ofCylinderFrame (toCylinderFrame c) z = c z := by
  have hz' : z ≠ 0 := hz
  simp only [ofCylinderFrame, toCylinderFrame, fieldPullback, Complex.log_im, Complex.exp_log hz']
  exact fieldSymmetryAction_rotationLift_neg_cancel _ _

theorem spinorPlaneFrame_toCylinderFrame (c : ℂ → FieldSpace) (w : ℂ) : spinorPlaneFrame (toCylinderFrame c) w = spinorField c (Complex.exp w) := by
  simp only [spinorPlaneFrame, spinorField, toCylinderFrame, fieldPullback, SymmetryGroupAction.fieldSymmetryAction_snd, SymmetryGroupAction.positiveAction_apply, rotationLift, SymmetryGroupAction.bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one,
    ContinuousLinearMap.one_apply]
  rw [← ContinuousLinearMap.mul_apply, ← SymmetryGroupAction.bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, SymmetryGroupAction.quaternionExpJ_mul]
  rw [show w.im / 2 + -w.im / 2 = 0 by ring, quaternionExpJ_zero, SymmetryGroupAction.bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, ContinuousLinearMap.one_apply]

theorem norm_fiberPotential_toCylinderFrame (c : ℂ → FieldSpace) (w : ℂ) : ‖toCylinderFrame c w‖ = ‖c (Complex.exp w)‖ ∧
    firstFiberPotential (toCylinderFrame c) w = firstFiberPotential c (Complex.exp w) ∧ secondFiberPotential (toCylinderFrame c) w = secondFiberPotential c (Complex.exp w) := by
  obtain ⟨-, -, h1, h3⟩ := SymmetryGroupAction.fieldSymmetryAction_rotationLift w.im 1 (c (Complex.exp w))
  refine ⟨SymmetryGroupAction.norm_fieldSymmetryAction (SymmetryGroupAction.rotationLift_mem_unitary _ (one_mem _)) _, ?_, ?_⟩
  · simp only [firstFiberPotential, toCylinderFrame, fieldPullback, h1, InfinitesimalGaugeAlgebra.adjointAction_one, ContinuousLinearMap.one_apply]
  · simp only [secondFiberPotential, toCylinderFrame, fieldPullback, h3, InfinitesimalGaugeAlgebra.adjointAction_one, ContinuousLinearMap.one_apply]

theorem potential_toCylinderFrame (τ : ℝ) (c : ℂ → FieldSpace) (w : ℂ) :
    potentialRe (cylinderMetric τ) (toCylinderFrame c) w = (Complex.exp w).re • potentialRe (warpedMetric τ) c (Complex.exp w) +
        (Complex.exp w).im • potentialIm (warpedMetric τ) c (Complex.exp w) ∧
      potentialIm (cylinderMetric τ) (toCylinderFrame c) w = -(Complex.exp w).im • potentialRe (warpedMetric τ) c (Complex.exp w) +
        (Complex.exp w).re • potentialIm (warpedMetric τ) c (Complex.exp w) := by
  obtain ⟨h0, h2, -, -⟩ := SymmetryGroupAction.fieldSymmetryAction_rotationLift w.im 1 (c (Complex.exp w))
  simp only [potentialRe, potentialIm, toCylinderFrame, fieldPullback, h0, h2, InfinitesimalGaugeAlgebra.adjointAction_one, ContinuousLinearMap.one_apply, cylinderMetric, Complex.exp_re,
    Complex.exp_im, Real.exp_add]
  constructor <;> module

end CylinderFramePeriodicity
end MonopoleEquations
