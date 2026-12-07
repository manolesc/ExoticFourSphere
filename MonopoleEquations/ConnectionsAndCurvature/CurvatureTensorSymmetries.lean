import MonopoleEquations.ConnectionsAndCurvature.CurvatureSelfDualBlocks
noncomputable section
namespace MonopoleEquations

theorem curvatureTensorSymmetries_holds [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] : CurvatureTensorSymmetries where
  curvatureTensor_antisymm_first_pair := CurvatureTensorSymmetry.curvatureTensor_antisymm_left
  curvatureTensor_antisymm_last_pair := fun he x hx => CurvatureTensorSymmetry.curvatureTensor_antisymm_right he x hx
  curvatureTensor_cyclic_sum_eq_zero := fun he x hx => CurvatureTensorSymmetry.curvatureTensor_cyclic_sum_eq_zero he x hx
  curvatureTensor_pair_symm := fun he x hx => CurvatureTensorSymmetry.curvatureTensor_pair_symm he x hx
  contractedCurvature_symm := fun he x hx => CurvatureTensorSymmetry.contractedCurvature_symm he x hx
  curvatureSelfDualBlock_symm := fun he x hx => CurvatureTensorSymmetry.curvatureSelfDualBlock_symm he x hx
  curvatureAntiSelfDualBlock_symm := fun he x hx => CurvatureTensorSymmetry.curvatureAntiSelfDualBlock_symm he x hx
  sum_curvatureSelfDualBlock_diag := fun he x hx => CurvatureTensorSymmetry.sum_curvatureSelfDualBlock_diag he x hx
  trace_curvatureAntiSelfDualBlock := fun he x hx => CurvatureTensorSymmetry.sum_curvatureAntiSelfDualBlock_diag he x hx

instance instFactCurvatureTensorSymmetries [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] : Fact CurvatureTensorSymmetries :=
  ⟨curvatureTensorSymmetries_holds⟩

end MonopoleEquations
