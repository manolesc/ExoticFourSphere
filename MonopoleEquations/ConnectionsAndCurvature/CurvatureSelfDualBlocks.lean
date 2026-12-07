import MonopoleEquations.ConnectionsAndCurvature.CurvatureTensorAlgebraicSymmetries
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CurvatureTensorSymmetry

theorem curvatureSelfDualBlock_symm [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (x : RealFourSpace)
    (hx : x ∈ U) (a b : Fin 3) : e.curvatureSelfDualBlock x a b = e.curvatureSelfDualBlock x b a := by
  have hp := curvatureTensor_pair_symm he x hx
  fin_cases a <;> fin_cases b <;>
    simp [Frame.curvatureSelfDualBlock, selfDualComponents, Frame.curvatureAsTensor, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply] <;> linarith [hp 0 1 0 1, hp 0 1 2 3, hp 0 1 0 2, hp 0 1 3 1, hp 0 1 0 3, hp 0 1 1 2, hp 2 3 0 1, hp 2 3 2 3, hp 2 3 0 2, hp 2 3 3 1, hp 2 3 0 3, hp 2 3 1 2, hp 0 2 0 1, hp 0 2 2 3, hp 0 2 0 2, hp 0 2 3 1, hp 0 2 0 3, hp 0 2 1 2, hp 3 1 0 1, hp 3 1 2 3, hp 3 1 0 2, hp 3 1 3 1, hp 3 1 0 3, hp 3 1 1 2, hp 0 3 0 1, hp 0 3 2 3, hp 0 3 0 2, hp 0 3 3 1, hp 0 3 0 3, hp 0 3 1 2, hp 1 2 0 1, hp 1 2 2 3, hp 1 2 0 2, hp 1 2 3 1, hp 1 2 0 3, hp 1 2 1 2]

theorem curvatureAntiSelfDualBlock_symm [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (x : RealFourSpace)
    (hx : x ∈ U) (a b : Fin 3) : e.curvatureAntiSelfDualBlock x a b = e.curvatureAntiSelfDualBlock x b a := by
  have hp := curvatureTensor_pair_symm he x hx
  fin_cases a <;> fin_cases b <;>
    simp [Frame.curvatureAntiSelfDualBlock, antiSelfDualComponents, Frame.curvatureAsTensor, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply] <;> linarith [hp 0 1 0 1, hp 0 1 2 3, hp 0 1 0 2, hp 0 1 3 1, hp 0 1 0 3, hp 0 1 1 2, hp 2 3 0 1, hp 2 3 2 3, hp 2 3 0 2, hp 2 3 3 1, hp 2 3 0 3, hp 2 3 1 2, hp 0 2 0 1, hp 0 2 2 3, hp 0 2 0 2, hp 0 2 3 1, hp 0 2 0 3, hp 0 2 1 2, hp 3 1 0 1, hp 3 1 2 3, hp 3 1 0 2, hp 3 1 3 1, hp 3 1 0 3, hp 3 1 1 2, hp 0 3 0 1, hp 0 3 2 3, hp 0 3 0 2, hp 0 3 3 1, hp 0 3 0 3, hp 0 3 1 2, hp 1 2 0 1, hp 1 2 2 3, hp 1 2 0 2, hp 1 2 3 1, hp 1 2 0 3, hp 1 2 1 2]

theorem sum_curvatureSelfDualBlock_diag [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (x : RealFourSpace)
    (hx : x ∈ U) : ∑ a, e.curvatureSelfDualBlock x a a = -e.scalarCurvature x / 2 := by
  have hp := curvatureTensor_pair_symm he x hx
  have h12 := curvatureTensor_antisymm_left e x
  have h34 := curvatureTensor_antisymm_right he x hx
  have hb := curvatureTensor_cyclic_sum_eq_zero he x hx 0 1 2 3
  simp [Frame.curvatureSelfDualBlock, selfDualComponents, Frame.curvatureAsTensor, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply, Fin.sum_univ_three, Frame.scalarCurvature,
    Frame.contractedCurvature, Fin.sum_univ_four]
  linarith [hp 0 1 0 1, hp 0 1 2 3, hp 0 1 0 2, hp 0 1 3 1, hp 0 1 0 3, hp 0 1 1 2, hp 2 3 0 1, hp 2 3 2 3, hp 2 3 0 2, hp 2 3 3 1, hp 2 3 0 3, hp 2 3 1 2, hp 0 2 0 1, hp 0 2 2 3, hp 0 2 0 2, hp 0 2 3 1, hp 0 2 0 3, hp 0 2 1 2, hp 3 1 0 1, hp 3 1 2 3, hp 3 1 0 2, hp 3 1 3 1, hp 3 1 0 3, hp 3 1 1 2, hp 0 3 0 1, hp 0 3 2 3, hp 0 3 0 2, hp 0 3 3 1, hp 0 3 0 3, hp 0 3 1 2, hp 1 2 0 1, hp 1 2 2 3, hp 1 2 0 2, hp 1 2 3 1, hp 1 2 0 3, hp 1 2 1 2, h12 0 0 0 0, h34 0 0 0 0, h12 0 0 0 0, h12 0 1 1 0, h34 0 1 1 0, h12 0 1 0 1, h12 0 2 2 0, h34 0 2 2 0, h12 0 2 0 2, h12 0 3 3 0, h34 0 3 3 0, h12 0 3 0 3, h12 1 0 0 1, h34 1 0 0 1, h12 1 0 1 0, h12 1 1 1 1, h34 1 1 1 1, h12 1 1 1 1, h12 1 2 2 1, h34 1 2 2 1, h12 1 2 1 2, h12 1 3 3 1, h34 1 3 3 1, h12 1 3 1 3, h12 2 0 0 2, h34 2 0 0 2, h12 2 0 2 0, h12 2 1 1 2, h34 2 1 1 2, h12 2 1 2 1, h12 2 2 2 2, h34 2 2 2 2, h12 2 2 2 2, h12 2 3 3 2, h34 2 3 3 2, h12 2 3 2 3, h12 3 0 0 3, h34 3 0 0 3, h12 3 0 3 0, h12 3 1 1 3, h34 3 1 1 3, h12 3 1 3 1, h12 3 2 2 3, h34 3 2 2 3, h12 3 2 3 2, h12 3 3 3 3, h34 3 3 3 3, h12 3 3 3 3, h12 0 1 0 1, h34 0 1 0 1, h12 0 1 2 3, h34 0 1 2 3, h12 0 1 0 2, h34 0 1 0 2, h12 0 1 3 1, h34 0 1 3 1, h12 0 1 0 3, h34 0 1 0 3, h12 0 1 1 2, h34 0 1 1 2, h12 2 3 0 1, h34 2 3 0 1, h12 2 3 2 3, h34 2 3 2 3, h12 2 3 0 2, h34 2 3 0 2, h12 2 3 3 1, h34 2 3 3 1, h12 2 3 0 3, h34 2 3 0 3, h12 2 3 1 2, h34 2 3 1 2, h12 0 2 0 1, h34 0 2 0 1, h12 0 2 2 3, h34 0 2 2 3, h12 0 2 0 2, h34 0 2 0 2, h12 0 2 3 1, h34 0 2 3 1, h12 0 2 0 3, h34 0 2 0 3, h12 0 2 1 2, h34 0 2 1 2, h12 3 1 0 1, h34 3 1 0 1, h12 3 1 2 3, h34 3 1 2 3, h12 3 1 0 2, h34 3 1 0 2, h12 3 1 3 1, h34 3 1 3 1, h12 3 1 0 3, h34 3 1 0 3, h12 3 1 1 2, h34 3 1 1 2, h12 0 3 0 1, h34 0 3 0 1, h12 0 3 2 3, h34 0 3 2 3, h12 0 3 0 2, h34 0 3 0 2, h12 0 3 3 1, h34 0 3 3 1, h12 0 3 0 3, h34 0 3 0 3, h12 0 3 1 2, h34 0 3 1 2, h12 1 2 0 1, h34 1 2 0 1, h12 1 2 2 3, h34 1 2 2 3, h12 1 2 0 2, h34 1 2 0 2, h12 1 2 3 1, h34 1 2 3 1, h12 1 2 0 3, h34 1 2 0 3, h12 1 2 1 2, h34 1 2 1 2, hp 1 2 0 3, h12 2 0 1 3, h34 0 2 1 3]

theorem sum_curvatureAntiSelfDualBlock_diag [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (x : RealFourSpace)
    (hx : x ∈ U) : ∑ a, e.curvatureAntiSelfDualBlock x a a = -e.scalarCurvature x / 2 := by
  have hp := curvatureTensor_pair_symm he x hx
  have h12 := curvatureTensor_antisymm_left e x
  have h34 := curvatureTensor_antisymm_right he x hx
  have hb := curvatureTensor_cyclic_sum_eq_zero he x hx 0 1 2 3
  simp [Frame.curvatureAntiSelfDualBlock, antiSelfDualComponents, Frame.curvatureAsTensor, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply, Fin.sum_univ_three, Frame.scalarCurvature,
    Frame.contractedCurvature, Fin.sum_univ_four]
  linarith [hp 0 1 0 1, hp 0 1 2 3, hp 0 1 0 2, hp 0 1 3 1, hp 0 1 0 3, hp 0 1 1 2, hp 2 3 0 1, hp 2 3 2 3, hp 2 3 0 2, hp 2 3 3 1, hp 2 3 0 3, hp 2 3 1 2, hp 0 2 0 1, hp 0 2 2 3, hp 0 2 0 2, hp 0 2 3 1, hp 0 2 0 3, hp 0 2 1 2, hp 3 1 0 1, hp 3 1 2 3, hp 3 1 0 2, hp 3 1 3 1, hp 3 1 0 3, hp 3 1 1 2, hp 0 3 0 1, hp 0 3 2 3, hp 0 3 0 2, hp 0 3 3 1, hp 0 3 0 3, hp 0 3 1 2, hp 1 2 0 1, hp 1 2 2 3, hp 1 2 0 2, hp 1 2 3 1, hp 1 2 0 3, hp 1 2 1 2, h12 0 0 0 0, h34 0 0 0 0, h12 0 0 0 0, h12 0 1 1 0, h34 0 1 1 0, h12 0 1 0 1, h12 0 2 2 0, h34 0 2 2 0, h12 0 2 0 2, h12 0 3 3 0, h34 0 3 3 0, h12 0 3 0 3, h12 1 0 0 1, h34 1 0 0 1, h12 1 0 1 0, h12 1 1 1 1, h34 1 1 1 1, h12 1 1 1 1, h12 1 2 2 1, h34 1 2 2 1, h12 1 2 1 2, h12 1 3 3 1, h34 1 3 3 1, h12 1 3 1 3, h12 2 0 0 2, h34 2 0 0 2, h12 2 0 2 0, h12 2 1 1 2, h34 2 1 1 2, h12 2 1 2 1, h12 2 2 2 2, h34 2 2 2 2, h12 2 2 2 2, h12 2 3 3 2, h34 2 3 3 2, h12 2 3 2 3, h12 3 0 0 3, h34 3 0 0 3, h12 3 0 3 0, h12 3 1 1 3, h34 3 1 1 3, h12 3 1 3 1, h12 3 2 2 3, h34 3 2 2 3, h12 3 2 3 2, h12 3 3 3 3, h34 3 3 3 3, h12 3 3 3 3, h12 0 1 0 1, h34 0 1 0 1, h12 0 1 2 3, h34 0 1 2 3, h12 0 1 0 2, h34 0 1 0 2, h12 0 1 3 1, h34 0 1 3 1, h12 0 1 0 3, h34 0 1 0 3, h12 0 1 1 2, h34 0 1 1 2, h12 2 3 0 1, h34 2 3 0 1, h12 2 3 2 3, h34 2 3 2 3, h12 2 3 0 2, h34 2 3 0 2, h12 2 3 3 1, h34 2 3 3 1, h12 2 3 0 3, h34 2 3 0 3, h12 2 3 1 2, h34 2 3 1 2, h12 0 2 0 1, h34 0 2 0 1, h12 0 2 2 3, h34 0 2 2 3, h12 0 2 0 2, h34 0 2 0 2, h12 0 2 3 1, h34 0 2 3 1, h12 0 2 0 3, h34 0 2 0 3, h12 0 2 1 2, h34 0 2 1 2, h12 3 1 0 1, h34 3 1 0 1, h12 3 1 2 3, h34 3 1 2 3, h12 3 1 0 2, h34 3 1 0 2, h12 3 1 3 1, h34 3 1 3 1, h12 3 1 0 3, h34 3 1 0 3, h12 3 1 1 2, h34 3 1 1 2, h12 0 3 0 1, h34 0 3 0 1, h12 0 3 2 3, h34 0 3 2 3, h12 0 3 0 2, h34 0 3 0 2, h12 0 3 3 1, h34 0 3 3 1, h12 0 3 0 3, h34 0 3 0 3, h12 0 3 1 2, h34 0 3 1 2, h12 1 2 0 1, h34 1 2 0 1, h12 1 2 2 3, h34 1 2 2 3, h12 1 2 0 2, h34 1 2 0 2, h12 1 2 3 1, h34 1 2 3 1, h12 1 2 0 3, h34 1 2 0 3, h12 1 2 1 2, h34 1 2 1 2, hp 1 2 0 3, h12 2 0 1 3, h34 0 2 1 3]

end CurvatureTensorSymmetry
end MonopoleEquations
