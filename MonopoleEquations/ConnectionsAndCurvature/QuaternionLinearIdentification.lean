import MonopoleEquations.ConnectionsAndCurvature.QuaternionLeftCancellation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace QuaternionLinearIdentification
open QuaternionStarNorm

def toQuaternionCLM : RealFourSpace →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := toQuaternion
    map_add' := fun y z => by ext <;> rfl
    map_smul' := fun c y => by ext <;> rfl }

theorem toQuaternionCLM_apply (y : RealFourSpace) : toQuaternionCLM y = toQuaternion y := rfl

theorem stereographicSphere_apply (y : RealFourSpace) :
    Frame.stereographicSphere y = ((1 + ‖y‖ ^ 2) / 2) • ContinuousLinearMap.id ℝ RealFourSpace := rfl

end QuaternionLinearIdentification
end MonopoleEquations
