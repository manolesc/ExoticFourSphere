import MonopoleEquations.ConnectionsAndCurvature.ConformalChangeAndConstantCurvature
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace QuaternionMultiplicationMaps

theorem ofQuaternion_apply (p : ℍ) (k : Fin 4) : ofQuaternion p k = quaternionCoords p k := rfl
theorem toQuaternion_add (y z : RealFourSpace) : toQuaternion (y + z) = toQuaternion y + toQuaternion z := by ext <;> simp [toQuaternion]
theorem toQuaternion_smul (c : ℝ) (y : RealFourSpace) : toQuaternion (c • y) = c • toQuaternion y := by ext <;> simp [toQuaternion]
theorem ofQuaternion_add (p q : ℍ) : ofQuaternion (p + q) = ofQuaternion p + ofQuaternion q := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
theorem ofQuaternion_smul (c : ℝ) (p : ℍ) : ofQuaternion (c • p) = c • ofQuaternion p := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]

def toQuaternionCLM : RealFourSpace →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := toQuaternion, map_add' := toQuaternion_add, map_smul' := toQuaternion_smul }
theorem toQuaternionCLM_apply (y : RealFourSpace) : toQuaternionCLM y = toQuaternion y := rfl
theorem toQuaternion_sum (f : Fin 4 → RealFourSpace) : toQuaternion (∑ k, f k) = ∑ k, toQuaternion (f k) := by
  simp only [← toQuaternionCLM_apply, map_sum]

def quaternionRightMul (a : ℍ) : RealFourSpace →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := fun y => ofQuaternion (toQuaternion y * a)
    map_add' := fun y z => by simp [toQuaternion_add, add_mul, ofQuaternion_add]
    map_smul' := fun c y => by simp [toQuaternion_smul, ofQuaternion_smul] }
def quaternionLeftMul (a : ℍ) : RealFourSpace →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := fun y => ofQuaternion (a * toQuaternion y)
    map_add' := fun y z => by simp [toQuaternion_add, mul_add, ofQuaternion_add]
    map_smul' := fun c y => by simp [toQuaternion_smul, ofQuaternion_smul] }
theorem quaternionRightMul_apply (a : ℍ) (y : RealFourSpace) : quaternionRightMul a y = ofQuaternion (toQuaternion y * a) := rfl
theorem quaternionLeftMul_apply (a : ℍ) (y : RealFourSpace) : quaternionLeftMul a y = ofQuaternion (a * toQuaternion y) := rfl

end QuaternionMultiplicationMaps
end MonopoleEquations
