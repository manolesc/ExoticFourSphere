import MonopoleEquations.ConnectionsAndCurvature.WedgeProductComplexForms
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace WedgeStarContraction

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem wedgeOneForm_apply (v : RealFourSpace) (α : CotangentTensor W) (i j : Fin 4) :
    wedgeOneForm v α i j = v i • α j - v j • α i := rfl

end

section

abbrev twoTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) : CotangentTensor (CotangentTensor ℝ) →L[ℝ] CotangentTensor (CotangentTensor ℝ) := pullbackTensorMap O (pullbackTensorMap O (1 : ℝ →L[ℝ] ℝ))

def standardSymplecticFormCoeffs : SelfDualTensor ℝ := WithLp.toLp 2 ![2, 0, 0]

end

section

def innerContraction (α : RealFourSpace) (S : CotangentTensor (CotangentTensor ℝ)) : RealFourSpace := WithLp.toLp 2 fun i => ⟪α, S i⟫

theorem innerContraction_apply (α : RealFourSpace) (S : CotangentTensor (CotangentTensor ℝ)) (i : Fin 4) : innerContraction α S i = ⟪α, S i⟫ := by
  have _h : ∀ O : RealFourSpace →L[ℝ] RealFourSpace, twoTensorMap O = pullbackTensorMap O (pullbackTensorMap O (1 : ℝ →L[ℝ] ℝ)) := fun O => by
    rw [twoTensorMap]
  rfl

end

end WedgeStarContraction
end MonopoleEquations
