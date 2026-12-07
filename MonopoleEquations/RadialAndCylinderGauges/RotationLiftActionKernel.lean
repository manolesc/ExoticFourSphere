import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.RadialAndCylinderGauges.SymmetryActionSmoothness
import MonopoleEquations.RadialAndCylinderGauges.ComplexCoordFiberwiseExtension
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace CylinderFramePeriodicity
open PlanarFieldEquations

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by
  ext <;> simp [quaternionExpJ, quaternionMk]

theorem rotationLift_zero (h : GaugeAmbientAlgebra 2 2) : rotationLift 0 h = ((1 : ℍ), (1 : ℍ), h) := by
  simp [rotationLift, quaternionExpJ_zero]

theorem fieldSymmetryAction_rotationLift_rotationLift (a b : ℝ) (h h' : GaugeAmbientAlgebra 2 2) (u : FieldSpace) :
    fieldSymmetryAction (rotationLift a h) (fieldSymmetryAction (rotationLift b h') u) = fieldSymmetryAction (rotationLift (a + b) (h * h')) u := by
  rw [SymmetryGroupAction.rotationLift_add_mul, SymmetryGroupAction.fieldSymmetryAction_mul]

theorem fieldSymmetryAction_rotationLift_zero_one (u : FieldSpace) : fieldSymmetryAction (rotationLift 0 1) u = u := by
  rw [rotationLift_zero]; exact SymmetryGroupAction.fieldSymmetryAction_one u

theorem fieldSymmetryAction_rotationLift_neg_cancel (a : ℝ) (u : FieldSpace) : fieldSymmetryAction (rotationLift (-a) 1) (fieldSymmetryAction (rotationLift a 1) u) = u := by
  rw [fieldSymmetryAction_rotationLift_rotationLift, neg_add_cancel, one_mul, fieldSymmetryAction_rotationLift_zero_one]

theorem fieldSymmetryAction_rotationLift_cancel_neg (a : ℝ) (u : FieldSpace) : fieldSymmetryAction (rotationLift a 1) (fieldSymmetryAction (rotationLift (-a) 1) u) = u := by
  rw [fieldSymmetryAction_rotationLift_rotationLift, add_neg_cancel, one_mul, fieldSymmetryAction_rotationLift_zero_one]

theorem gaugeAction_const (m : WarpedMetric) (a : GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) :
    planarGaugeAction m (fun _ => a) c z = fieldSymmetryAction (rotationLift 0 a) (c z) := by
  refine SymmetryGroupAction.fieldSpace_ext ?_ ?_
  · have hr := SymmetryGroupAction.fieldSymmetryAction_rotationLift 0 a (c z)
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, zero_add, neg_zero] at hr
    ext i
    fin_cases i
    all_goals simp [planarGaugeAction, gaugeTransform, Frame.directionalDeriv, liftedPotential, FieldPullbackCovariance.complexCoord_complexEmbedding, hr]
  · rw [SymmetryGroupAction.fieldSymmetryAction_snd, rotationLift_zero, SymmetryGroupAction.positiveAction_apply]
    simp [planarGaugeAction, SymmetryGroupAction.bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem star_imaginaryUnitGauge_mul_self : star imaginaryUnitGauge * imaginaryUnitGauge = 1 := SymmetryGroupAction.imaginaryUnitGauge_mem_unitary.1
theorem imaginaryUnitGauge_mul_star_self : imaginaryUnitGauge * star imaginaryUnitGauge = 1 := SymmetryGroupAction.imaginaryUnitGauge_mem_unitary.2

section
variable [Fact ActionKernelProperties]

theorem fieldSymmetryAction_rotationLift_zero_of_mem {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ actionKernel) (u : FieldSpace) : fieldSymmetryAction (rotationLift 0 γ) u = u := by
  rw [rotationLift_zero]; exact ((Fact.out : ActionKernelProperties).2.2.1 γ hγ).2.2.2.2.1 u
theorem gaugeAction_mul_left_of_mem_actionKernel {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ actionKernel) (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) :
    planarGaugeAction m (fun x => γ * g x) c z = planarGaugeAction m g c z :=
  ((Fact.out : ActionKernelProperties).2.2.1 γ hγ).2.2.2.2.2.2.2.2 m g c z
theorem mul_comm_of_mem_actionKernel {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ actionKernel) (g : GaugeAmbientAlgebra 2 2) : γ * g = g * γ :=
  ((Fact.out : ActionKernelProperties).2.2.1 γ hγ).1 g
theorem imaginaryUnitGauge_sq_mul_centralInvolution_mem : imaginaryUnitGauge * imaginaryUnitGauge * centralInvolution ∈ actionKernel := (Fact.out : ActionKernelProperties).2.2.2.2.2.2.2.2.2.2.2.1
theorem centralInvolution_mul_comm (g : GaugeAmbientAlgebra 2 2) : centralInvolution * g = g * centralInvolution := (Fact.out : ActionKernelProperties).2.2.2.2.1 g
theorem centralInvolution_mul_self : centralInvolution * centralInvolution = 1 := (Fact.out : ActionKernelProperties).2.2.2.2.2.1
theorem imaginaryUnitGauge_sq_mul_comm (g : GaugeAmbientAlgebra 2 2) : imaginaryUnitGauge * imaginaryUnitGauge * g = g * (imaginaryUnitGauge * imaginaryUnitGauge) := (Fact.out : ActionKernelProperties).2.2.2.2.2.2.2.2.2.2.2.2.1 g

theorem fieldSymmetryAction_rotationLift_eq_of_mul_mem {γ h h' : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ actionKernel) (e : γ * h = h') (a : ℝ) (u : FieldSpace) :
    fieldSymmetryAction (rotationLift a h) u = fieldSymmetryAction (rotationLift a h') u := by
  rw [← e, show fieldSymmetryAction (rotationLift a (γ * h)) u = fieldSymmetryAction (rotationLift (0 + a) (γ * h)) u by rw [zero_add], ← fieldSymmetryAction_rotationLift_rotationLift, fieldSymmetryAction_rotationLift_zero_of_mem hγ]

theorem fieldSymmetryAction_rotationLift_add_two_pi (a : ℝ) (h : GaugeAmbientAlgebra 2 2) (u : FieldSpace) :
    fieldSymmetryAction (rotationLift (a + 2 * Real.pi) h) u = fieldSymmetryAction (rotationLift a (centralInvolution * h)) u := by
  have hR : rotationLift (2 * Real.pi) 1 = (-1, -1, 1) := (Fact.out : ActionKernelProperties).2.2.2.2.2.2.2.2.2.2.1
  have hX : ∀ v, fieldSymmetryAction (-1, -1, 1) v = fieldSymmetryAction (1, 1, centralInvolution) v := (Fact.out : ActionKernelProperties).2.2.2.2.2.2.2.2.1
  calc fieldSymmetryAction (rotationLift (a + 2 * Real.pi) h) u = fieldSymmetryAction (rotationLift (2 * Real.pi) 1) (fieldSymmetryAction (rotationLift a h) u) := by
        rw [fieldSymmetryAction_rotationLift_rotationLift, add_comm, one_mul]
    _ = fieldSymmetryAction (rotationLift 0 centralInvolution) (fieldSymmetryAction (rotationLift a h) u) := by rw [hR, hX, rotationLift_zero]
    _ = _ := by rw [fieldSymmetryAction_rotationLift_rotationLift, zero_add]

theorem fieldSymmetryAction_rotationLift_sub_two_pi (a : ℝ) (h : GaugeAmbientAlgebra 2 2) (u : FieldSpace) :
    fieldSymmetryAction (rotationLift (a - 2 * Real.pi) h) u = fieldSymmetryAction (rotationLift a (centralInvolution * h)) u := by
  have := fieldSymmetryAction_rotationLift_add_two_pi (a - 2 * Real.pi) (centralInvolution * h) u
  rw [sub_add_cancel, ← mul_assoc, centralInvolution_mul_self, one_mul] at this
  exact this.symm

end

end CylinderFramePeriodicity
end MonopoleEquations
