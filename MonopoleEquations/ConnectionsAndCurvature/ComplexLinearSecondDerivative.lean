import MonopoleEquations.ConnectionsAndCurvature.ComplexFrameIdentities
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordinateSecondDeriv

def complexLinearSecondDeriv (B : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) : RealFourSpace →L[ℝ] RealFourSpace :=
  piLpCLM fun j => (1 / 2 : ℝ) • (B.flip (EuclideanSpace.single j 1) +
    B.flip (complexStructure (EuclideanSpace.single j 1)) ∘L leftRightMulCLM (imaginaryUnits 0) 1)

theorem complexLinearPartSecondDeriv_eq_complexLinearSecondDeriv (u : RealFourSpace → ℝ) (x : RealFourSpace) : complexLinearPartSecondDeriv u x = complexLinearSecondDeriv (fderiv ℝ (fderiv ℝ u) x) := rfl

theorem complexLinearSecondDeriv_apply (B : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) (j : Fin 4) :
    complexLinearSecondDeriv B v j = (1 / 2 : ℝ) * (B v (EuclideanSpace.single j 1) +
      B (complexStructure v) (complexStructure (EuclideanSpace.single j 1))) := rfl

end ComplexCoordinateSecondDeriv
end MonopoleEquations
