import MonopoleEquations.RadialAndCylinderGauges.CylinderFrameHalfPeriodShift
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace CylinderFramePeriodicity
open PlanarFieldEquations

section
variable [Fact ActionKernelProperties]

theorem imaginaryUnitGauge_sq_centralInvolution_mul_star_sq : imaginaryUnitGauge * imaginaryUnitGauge * centralInvolution * (star imaginaryUnitGauge * star imaginaryUnitGauge) = centralInvolution := by
  rw [(centralInvolution_mul_comm (imaginaryUnitGauge * imaginaryUnitGauge)).symm, mul_assoc, mul_assoc imaginaryUnitGauge imaginaryUnitGauge, ← mul_assoc imaginaryUnitGauge (star imaginaryUnitGauge), imaginaryUnitGauge_mul_star_self,
    one_mul, imaginaryUnitGauge_mul_star_self, mul_one]

theorem imaginaryUnitGauge_sq_centralInvolution_mul_star : imaginaryUnitGauge * imaginaryUnitGauge * centralInvolution * star imaginaryUnitGauge = centralInvolution * imaginaryUnitGauge := by
  rw [(centralInvolution_mul_comm (imaginaryUnitGauge * imaginaryUnitGauge)).symm, mul_assoc, mul_assoc imaginaryUnitGauge imaginaryUnitGauge, imaginaryUnitGauge_mul_star_self, mul_one]

theorem imaginaryUnitGauge_sq_centralInvolution_mul_involution_star : imaginaryUnitGauge * imaginaryUnitGauge * centralInvolution * (centralInvolution * star imaginaryUnitGauge) = imaginaryUnitGauge := by
  rw [mul_assoc (imaginaryUnitGauge * imaginaryUnitGauge), ← mul_assoc centralInvolution, centralInvolution_mul_self, one_mul, mul_assoc, imaginaryUnitGauge_mul_star_self, mul_one]

theorem isGaugePeriodic_toCylinderFrame (c : ℂ → FieldSpace) (hc : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) : IsGaugePeriodic (star imaginaryUnitGauge) (toCylinderFrame c) := by
  intro w
  have hw : Complex.exp w ∈ puncturedPlane := Complex.exp_ne_zero w
  simp only [toCylinderFrame, fieldPullback, exp_add_piMulI]
  rw [hc _ hw, SymmetryGroupAction.negationLift_eq_rotationLift, fieldSymmetryAction_rotationLift_rotationLift, ← rotationLift_zero, fieldSymmetryAction_rotationLift_rotationLift, im_add_piMulI,
    show (0 : ℝ) + (w.im + Real.pi) = (w.im + -Real.pi) + 2 * Real.pi by ring, fieldSymmetryAction_rotationLift_add_two_pi]
  exact (fieldSymmetryAction_rotationLift_eq_of_mul_mem imaginaryUnitGauge_sq_mul_centralInvolution_mem (by rw [mul_one, one_mul, imaginaryUnitGauge_sq_centralInvolution_mul_involution_star]) _ _).symm

def fieldInFixedFrame (f : ℂ → FieldSpace) (w : ℂ) : FieldSpace := fieldSymmetryAction (rotationLift (-w.im) 1) (f w)

theorem fieldInFixedFrame_add_two_pi_mul_I {f : ℂ → FieldSpace} (hf : IsGaugePeriodic (star imaginaryUnitGauge) f) (w : ℂ) :
    fieldInFixedFrame f (w + 2 * Real.pi * Complex.I) = fieldInFixedFrame f w := by
  have e : w + 2 * Real.pi * Complex.I = w + piMulI + piMulI := by simp only [piMulI]; ring
  simp only [fieldInFixedFrame]
  rw [hf w, hf (w + piMulI), ← rotationLift_zero, fieldSymmetryAction_rotationLift_rotationLift, fieldSymmetryAction_rotationLift_rotationLift, e, im_add_piMulI, im_add_piMulI,
    show -(w.im + Real.pi + Real.pi) = -w.im - 2 * Real.pi by ring, fieldSymmetryAction_rotationLift_sub_two_pi]
  rw [show -w.im + 0 + 0 = -w.im by ring]
  exact (fieldSymmetryAction_rotationLift_eq_of_mul_mem imaginaryUnitGauge_sq_mul_centralInvolution_mem (by rw [one_mul, mul_one, imaginaryUnitGauge_sq_centralInvolution_mul_star_sq]) _ _).symm

theorem contDiff_fieldInFixedFrame {f : ℂ → FieldSpace} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fieldInFixedFrame f) := by
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have hK : ContDiff ℝ ∞ fun w : ℂ => rotationLift (-w.im) 1 := by
    simp only [rotationLift]
    exact (FieldPullbackCovariance.contDiff_quaternionExpJ.comp ((him.neg.neg).div_const 2)).prodMk
      ((FieldPullbackCovariance.contDiff_quaternionExpJ.comp (him.neg.div_const 2)).prodMk contDiff_const)
  exact (SymmetryGroupAction.contDiff_fieldSymmetryAction.comp hK).clm_apply hf

theorem ofCylinderFrame_eq_fieldInFixedFrame_log (f : ℂ → FieldSpace) (z : ℂ) : ofCylinderFrame f z = fieldInFixedFrame f (Complex.log z) := by
  simp only [ofCylinderFrame, fieldInFixedFrame, Complex.log_im]

theorem fieldInFixedFrame_eq_negationLift_add_piMulI {f : ℂ → FieldSpace} (hf : IsGaugePeriodic (star imaginaryUnitGauge) f) (x : ℂ) : fieldInFixedFrame f x = fieldSymmetryAction negationLift (fieldInFixedFrame f (x + piMulI)) := by
  simp only [fieldInFixedFrame]
  rw [hf x, ← rotationLift_zero, fieldSymmetryAction_rotationLift_rotationLift, SymmetryGroupAction.negationLift_eq_rotationLift, fieldSymmetryAction_rotationLift_rotationLift, im_add_piMulI,
    show -Real.pi + -(x.im + Real.pi) = -x.im - 2 * Real.pi by ring, fieldSymmetryAction_rotationLift_sub_two_pi, add_zero]
  exact fieldSymmetryAction_rotationLift_eq_of_mul_mem imaginaryUnitGauge_sq_mul_centralInvolution_mem (by rw [mul_one, one_mul, imaginaryUnitGauge_sq_centralInvolution_mul_star]) _ _

theorem ofCylinderFrame_of_isGaugePeriodic (f : ℂ → FieldSpace) (hs : ContDiff ℝ ∞ f) (hf : IsGaugePeriodic (star imaginaryUnitGauge) f) :
    ContDiffOn ℝ ∞ (ofCylinderFrame f) puncturedPlane ∧ toCylinderFrame (ofCylinderFrame f) = f ∧ ∀ z ∈ puncturedPlane, ofCylinderFrame f z = fieldSymmetryAction negationLift (ofCylinderFrame f (-z)) := by
  have hp := fieldInFixedFrame_add_two_pi_mul_I hf
  refine ⟨?_, ?_, ?_⟩
  · have h2 : ContDiffOn ℝ ∞ (fun z => fieldInFixedFrame f (Complex.log z)) puncturedPlane := contDiffOn_comp_log_of_periodic hp (contDiff_fieldInFixedFrame hs)
    exact h2.congr fun z _ => ofCylinderFrame_eq_fieldInFixedFrame_log f z
  · funext w
    show fieldSymmetryAction (rotationLift w.im 1) (ofCylinderFrame f (Complex.exp w)) = f w
    rw [ofCylinderFrame_eq_fieldInFixedFrame_log, apply_log_exp_of_periodic hp]
    exact fieldSymmetryAction_rotationLift_cancel_neg w.im (f w)
  · intro z hz
    rw [ofCylinderFrame_eq_fieldInFixedFrame_log, ofCylinderFrame_eq_fieldInFixedFrame_log, apply_log_neg_of_periodic hp hz]
    exact fieldInFixedFrame_eq_negationLift_add_piMulI hf _

theorem isSmoothUnitaryGauge_comp_log_of_periodic (G : ℂ → GaugeAmbientAlgebra 2 2) (hG : IsSmoothUnitaryGauge Set.univ G) (hn : ∀ w, G w * imaginaryUnitGauge = imaginaryUnitGauge * G (w + piMulI)) :
    IsSmoothUnitaryGauge puncturedPlane (fun z => G (Complex.log z)) ∧ IsNegationEquivariant (fun z => G (Complex.log z)) ∧
      ∀ w, G (Complex.log (Complex.exp w)) = G w := by
  have hsh : ∀ w, G (w + piMulI) = star imaginaryUnitGauge * G w * imaginaryUnitGauge := fun w => by
    rw [mul_assoc, hn, ← mul_assoc, star_imaginaryUnitGauge_mul_self, one_mul]
  have hp : ∀ w, G (w + 2 * Real.pi * Complex.I) = G w := fun w => by
    have e : w + 2 * Real.pi * Complex.I = w + piMulI + piMulI := by simp only [piMulI]; ring
    rw [e, hsh, hsh]
    simp only [mul_assoc]
    rw [← imaginaryUnitGauge_sq_mul_comm (G w)]
    simp only [← mul_assoc]
    rw [mul_assoc (star imaginaryUnitGauge) (star imaginaryUnitGauge) imaginaryUnitGauge, star_imaginaryUnitGauge_mul_self, mul_one, star_imaginaryUnitGauge_mul_self, one_mul]
  refine ⟨⟨contDiffOn_comp_log_of_periodic hp (contDiffOn_univ.1 hG.contDiffOn), fun z _ => hG.mem_unitary _ (Set.mem_univ _)⟩, ?_,
    apply_log_exp_of_periodic hp⟩
  intro z hz
  simp only
  rw [apply_log_neg_of_periodic hp hz]
  exact hn _

end

end CylinderFramePeriodicity
end MonopoleEquations
