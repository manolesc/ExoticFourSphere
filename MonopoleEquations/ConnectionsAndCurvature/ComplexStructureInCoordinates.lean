import MonopoleEquations.ConnectionsAndCurvature.ComplexCoordinateFunctions
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordinateSecondDeriv

theorem complexStructure_apply_coords [Fact ComplexFrameIdentities] (y : RealFourSpace) :
    (complexStructure y) 0 = -y 1 ∧ (complexStructure y) 1 = y 0 ∧ (complexStructure y) 2 = -y 3 ∧ (complexStructure y) 3 = y 2 := by
  have h0 : complexCoordinate 0 1 (complexStructure y) = Complex.I * complexCoordinate 0 1 y := complexCoordinate_zero_one_leftRightMulCLM y
  have h1 : complexCoordinate 2 3 (complexStructure y) = Complex.I * complexCoordinate 2 3 y := complexCoordinate_two_three_leftRightMulCLM y
  rw [complexCoordinate_apply, complexCoordinate_apply] at h0 h1
  simp [Complex.ext_iff] at h0 h1
  exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩

@[simp] theorem complexStructure_apply_zero [Fact ComplexFrameIdentities] (y : RealFourSpace) : (complexStructure y) 0 = -y 1 := (complexStructure_apply_coords y).1
@[simp] theorem complexStructure_apply_one [Fact ComplexFrameIdentities] (y : RealFourSpace) : (complexStructure y) 1 = y 0 := (complexStructure_apply_coords y).2.1
@[simp] theorem complexStructure_apply_two [Fact ComplexFrameIdentities] (y : RealFourSpace) : (complexStructure y) 2 = -y 3 := (complexStructure_apply_coords y).2.2.1
@[simp] theorem complexStructure_apply_three [Fact ComplexFrameIdentities] (y : RealFourSpace) : (complexStructure y) 3 = y 2 := (complexStructure_apply_coords y).2.2.2

def alternatingSignDiag : RealFourSpace →L[ℝ] RealFourSpace :=
  piLpCLM (![piLpProj ℝ 0, -piLpProj ℝ 1, piLpProj ℝ 2, -piLpProj ℝ 3] : Fin 4 → (RealFourSpace →L[ℝ] ℝ))
@[simp] theorem alternatingSignDiag_apply_zero (y : RealFourSpace) : alternatingSignDiag y 0 = y 0 := rfl
@[simp] theorem alternatingSignDiag_apply_one (y : RealFourSpace) : alternatingSignDiag y 1 = -y 1 := rfl
@[simp] theorem alternatingSignDiag_apply_two (y : RealFourSpace) : alternatingSignDiag y 2 = y 2 := rfl
@[simp] theorem alternatingSignDiag_apply_three (y : RealFourSpace) : alternatingSignDiag y 3 = -y 3 := rfl

end ComplexCoordinateSecondDeriv
end MonopoleEquations
