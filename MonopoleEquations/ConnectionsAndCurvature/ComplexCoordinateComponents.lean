import MonopoleEquations.ConnectionsAndCurvature.ComplexFrameBasics
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordsComponents

theorem complexCoords_zero (y : RealFourSpace) : realFourSpaceComplexCoords y 0 = ⟨y 0, y 1⟩ := rfl
theorem complexCoords_one (y : RealFourSpace) : realFourSpaceComplexCoords y 1 = ⟨y 2, y 3⟩ := rfl

end ComplexCoordsComponents
end MonopoleEquations
