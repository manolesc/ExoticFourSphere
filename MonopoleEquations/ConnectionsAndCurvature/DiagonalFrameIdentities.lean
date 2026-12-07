import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrameBasic
import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrameConnectionCoefficients
import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrameFlatness
import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrameTransitions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open DiagonalFrame

theorem diagonalFrameIdentities_valid [Fact LeftRightMulIsDoubleCover] : DiagonalFrameIdentities :=
  ⟨diagonalFrame_isSmoothOn, directionalDeriv_diagonalFrame, volumeDensity_diagonalFrame, fun hd hn i j k => ⟨structureCoeff_diagonalFrame hd hn i j k, connectionCoeff_diagonalFrame hd hn i j k⟩, diagonalFrame_flat_of_isOpen, isTransition_comp_leftRightMulCLM, isTransition_comp_affine⟩

instance instFactDiagonalFrameIdentities [Fact LeftRightMulIsDoubleCover] : Fact DiagonalFrameIdentities := ⟨diagonalFrameIdentities_valid⟩

end MonopoleEquations
