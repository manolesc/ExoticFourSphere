import MonopoleEquations.ConnectionsAndCurvature.ComplexFrameIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
noncomputable section
namespace MonopoleEquations

namespace ComplexStructureQuaternionAction

theorem complexStructure_eq_leftRightMulCLM (v : RealFourSpace) : complexStructure v = leftRightMulCLM (imaginaryUnits 0) 1 v := rfl

end ComplexStructureQuaternionAction
end MonopoleEquations
