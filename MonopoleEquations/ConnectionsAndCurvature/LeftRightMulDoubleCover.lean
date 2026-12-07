import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.ConnectionsAndCurvature.OrientationPreservingIsometryQuaternionMul

noncomputable section
namespace MonopoleEquations

open LeftRightQuaternionMul in
theorem leftRightMulIsDoubleCover : LeftRightMulIsDoubleCover :=
  ⟨leftRightMulCLM_mul, leftRightMulCLM_one_one, fun _ _ hp hq => ⟨norm_leftRightMulCLM_apply hp hq, det_leftRightMulCLM hp hq, eq_one_or_eq_neg_one_of_leftRightMulCLM_eq_one hp hq⟩,
    exists_eq_leftRightMulCLM_of_isometry_det_pos⟩

instance instFactLeftRightMulIsDoubleCover : Fact LeftRightMulIsDoubleCover := ⟨leftRightMulIsDoubleCover⟩

end MonopoleEquations
