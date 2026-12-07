import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.ConnectionsAndCurvature.ParallelSelfDualProjections
import MonopoleEquations.ConnectionsAndCurvature.QuaternionLeftRightMultiplication
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open SelfDualFormAlgebra

theorem twoFormDecomposition_holds : TwoFormDecomposition where
  eq_selfDual_add_antiSelfDual_of_skew := fun F hF => ⟨eq_selfDualInclusion_add_antiSelfDualInclusion F hF, norm_sq_eq_selfDualPart_add_antiSelfDualPart F hF, antisymmetrize_eq_two_smul_of_skew F hF⟩
  parts_of_inclusions := fun w => ⟨selfDualPart_selfDualInclusion w, antiSelfDualPart_antiSelfDualInclusion w, selfDualPart_antiSelfDualInclusion w, antiSelfDualPart_selfDualInclusion w, norm_selfDualInclusion w,
    norm_antiSelfDualInclusion w, fun i j => selfDualInclusion_swap w i j, fun i j => antiSelfDualInclusion_swap w i j⟩
  inclusions_projections_isParallel := fun e U Γ => ⟨isParallel_selfDualInclusion e U Γ, isParallel_antiSelfDualInclusion e U Γ, isParallel_selfDualPart_comp_antisymmetrize e U Γ, isParallel_antiSelfDualPart_comp_antisymmetrize e U Γ⟩
  connectionCoeff_eq_quaternionCoords := connectionCoeff_eq_quaternionCoords
  cotangentTensorMap_inclusion_eq := fun κ hp hq w => ⟨cotangentTensorMap_selfDualInclusion _ _ κ hq w, cotangentTensorMap_antiSelfDualInclusion _ _ κ hp w⟩

instance instFactTwoFormDecomposition : Fact TwoFormDecomposition := ⟨twoFormDecomposition_holds⟩

end MonopoleEquations
