import MonopoleEquations.RadialAndCylinderGauges.EquivariantConjugation
import MonopoleEquations.RadialAndCylinderGauges.SymmetryActionSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations SymmetryGroupAction

theorem frameChangeActionProperties_holds : FrameChangeActionProperties :=
  ⟨fun k k' hk _ => ⟨fun v => fieldSymmetryAction_mul k k' v, fun y => equationSymmetryAction_mul k k' y, fun e => conjugate_mul k k' e,
      fun v => norm_fieldSymmetryAction hk v, fun y => norm_equationSymmetryAction hk y, fun e v => eval_conjugate hk e v,
      fun _ he => isEquivariant_conjugate_and_eq_of_isEquivariant hk he, fun _ _ y => equationWeightedNormSq_equationSymmetryAction hk _ y, fun t₀ t' v => doubletFirstDefect_positiveAction hk t₀ t' v⟩,
    fieldSymmetryAction_one, equationSymmetryAction_one, conjugate_one, fun α _ hh => rotationLift_mem_unitary α hh, fun α β h h' => rotationLift_add_mul α β h h', negationLift_eq_rotationLift,
    reflectionLift_mem_unitary, imaginaryUnitGauge_mem_unitary, torusExp_mem_unitary, torusExp_add, torusExp_commute_imaginaryUnitGauge, hasDerivAt_torusExp,
    fieldSymmetryAction_negationLift_negationLift, equationSymmetryAction_negationLift_negationLift, fieldSymmetryAction_reflectionLift_reflectionLift, fieldSymmetryAction_reflectionLift_negationLift_comm, positiveAction_negationLift_basePointSpinor, positiveAction_reflectionLift_basePointSpinor, adjointAction_imaginaryUnitGauge_diagonalBasisSum, adjointAction_imaginaryUnitGauge_torusVector,
    adjointAction_reflectionLift_torusVector, adjointAction_reflectionLift_diagonalBasisSum, fieldSymmetryAction_rotationLift, fieldSymmetryAction_reflectionLift, exists_continuousLinearMap_eval, contDiff_eval, contDiff_conjugate, contDiff_fieldSymmetryAction, contDiff_equationSymmetryAction⟩

instance instFactFrameChangeActionProperties : Fact FrameChangeActionProperties := ⟨frameChangeActionProperties_holds⟩

end MonopoleEquations
