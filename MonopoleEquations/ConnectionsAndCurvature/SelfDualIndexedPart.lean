import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrames
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualIndexedPart
open MonopoleEquations

theorem selfDualPartWithIndex_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (m : Fin 4)
    (F : CotangentTensor (CotangentTensor W)) (a : Fin 3) : selfDualPartWithIndex m F a = ∑ j, selfDualFormCoeff a m j • F m j := rfl

end MonopoleEquations.SelfDualIndexedPart
