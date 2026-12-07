import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrames
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PolarCoordinateFrame

def polarFrameDiag (a : ℝ) (f G : ℝ → ℝ) : Fin 4 → RealFourSpace → ℝ :=
  ![fun _ => a⁻¹, fun y => (f (y 1))⁻¹, fun _ => 1, fun y => (G (y 2))⁻¹]

theorem polarCoordFrame_eq_diagonalFrame (a : ℝ) (f G : ℝ → ℝ) : polarCoordFrame a f G = diagonalFrame (polarFrameDiag a f G) := rfl

end PolarCoordinateFrame
end MonopoleEquations
