import MonopoleEquations.QuasiCharts.AngularFormDerivativeBounds
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
open AngularFormPrimitive

theorem argumentFormProperties : ArgumentFormProperties where
  contDiff := ⟨cutoffArgSubStep_contDiff, argStep_contDiff⟩
  correction_neg := cutoffArgSubStep_neg
  correction_eq_zero_of_norm_le_two := fun _ h => cutoffArgSubStep_eq_zero_of_norm_le_two h
  angleStep_values := fun n => ⟨argStep_eq_zero_of_one_le, argStep_eq_pi_of_le_neg_one, argStep_neg n⟩
  form_contDiffOn := argOneForm_contDiffOn
  form_comp_reflection := argOneForm_negPlaneInvolution
  form_comp_shift := argOneForm_angleShift
  form_apply_single_eq_zero := argOneForm_apply_single_odd_eq_zero
  fderiv_arg_sub_correction_eq_form := isSmoothNear_and_fderiv_arg_sub_eq_argOneForm
  form_eq_fderiv_step_of_three_lt_norm := argOneForm_eq_fderiv_argStep_of_three_lt_norm
  exists_bound_iteratedFDeriv_argOneForm := exists_bound_norm_iteratedFDeriv_argOneForm

instance instFactArgumentFacts : Fact ArgumentFormProperties := ⟨argumentFormProperties⟩

end TubeModelGeometry
end MonopoleEquations
