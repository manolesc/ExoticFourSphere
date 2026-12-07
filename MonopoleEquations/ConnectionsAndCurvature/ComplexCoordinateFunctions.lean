import MonopoleEquations.ConnectionsAndCurvature.ComplexLinearSecondDerivative
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordinateSecondDeriv

def complexCoordinate (a b : Fin 4) : RealFourSpace →L[ℝ] ℂ :=
  Complex.ofRealCLM ∘L piLpProj ℝ a + Complex.I • (Complex.ofRealCLM ∘L piLpProj ℝ b)

theorem complexCoordinate_apply (a b : Fin 4) (y : RealFourSpace) : complexCoordinate a b y = (y a : ℂ) + Complex.I * (y b : ℂ) := by
  simp [complexCoordinate]

theorem complexCoords_zero_eq_complexCoordinate (y : RealFourSpace) : realFourSpaceComplexCoords y 0 = complexCoordinate 0 1 y := by
  rw [complexCoordinate_apply]; apply Complex.ext <;> simp [realFourSpaceComplexCoords]

theorem complexCoords_one_eq_complexCoordinate (y : RealFourSpace) : realFourSpaceComplexCoords y 1 = complexCoordinate 2 3 y := by
  rw [complexCoordinate_apply]; apply Complex.ext <;> simp [realFourSpaceComplexCoords]

theorem complexCoordinate_zero_one_leftRightMulCLM [Fact ComplexFrameIdentities] (y : RealFourSpace) : complexCoordinate 0 1 (leftRightMulCLM (imaginaryUnits 0) 1 y) = Complex.I * complexCoordinate 0 1 y := by
  rw [← complexCoords_zero_eq_complexCoordinate, ← complexCoords_zero_eq_complexCoordinate]; exact (Fact.out : ComplexFrameIdentities).algebraic_identities.2.2.2.2.2.2.1 y 0

theorem complexCoordinate_two_three_leftRightMulCLM [Fact ComplexFrameIdentities] (y : RealFourSpace) : complexCoordinate 2 3 (leftRightMulCLM (imaginaryUnits 0) 1 y) = Complex.I * complexCoordinate 2 3 y := by
  rw [← complexCoords_one_eq_complexCoordinate, ← complexCoords_one_eq_complexCoordinate]; exact (Fact.out : ComplexFrameIdentities).algebraic_identities.2.2.2.2.2.2.1 y 1

def columnComplexCoord (a : Fin 4) (z : RealFourSpace →L[ℝ] ℂ) : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] ℂ :=
  z ∘L ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single a 1)

theorem columnComplexCoord_apply (a : Fin 4) (z : RealFourSpace →L[ℝ] ℂ) (L : RealFourSpace →L[ℝ] RealFourSpace) :
    columnComplexCoord a z L = z (L (EuclideanSpace.single a 1)) := rfl

end ComplexCoordinateSecondDeriv
end MonopoleEquations
