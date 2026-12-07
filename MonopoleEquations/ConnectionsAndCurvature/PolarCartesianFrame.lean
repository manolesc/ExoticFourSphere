import MonopoleEquations.ConnectionsAndCurvature.PolarFrameDiagonal
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PolarCoordinateFrame

def normSqSecondComplexCoord (y : RealFourSpace) : ℝ := y 2 ^ 2 + y 3 ^ 2

def oneSubInvDiv (g : ℝ → ℝ) (t : ℝ) : ℝ := (1 - (g t)⁻¹) / t

theorem cartesianCoordFrame_eq (a : ℝ) (f g : ℝ → ℝ) : cartesianCoordFrame a f g = fun y => piLpCLM ![a⁻¹ • piLpProj ℝ 0,
    (f (y 1))⁻¹ • piLpProj ℝ 1,
    (g (normSqSecondComplexCoord y))⁻¹ • piLpProj ℝ 2 + (oneSubInvDiv g (normSqSecondComplexCoord y) * y 2) • (y 2 • piLpProj ℝ 2 + y 3 • piLpProj ℝ 3),
    (g (normSqSecondComplexCoord y))⁻¹ • piLpProj ℝ 3 + (oneSubInvDiv g (normSqSecondComplexCoord y) * y 3) • (y 2 • piLpProj ℝ 2 + y 3 • piLpProj ℝ 3)] := rfl

end PolarCoordinateFrame
end MonopoleEquations
