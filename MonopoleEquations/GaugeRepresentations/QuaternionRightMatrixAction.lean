import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionVectorMatrixAction

theorem rightMatrixAction_apply {ι : Type} [Fintype ι] (M : ι → ι → ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) :
    QuaternionInnerProductSpace.rightMatrixAction M v i = ∑ j, v j * M i j := rfl

end QuaternionVectorMatrixAction
end MonopoleEquations
