import MonopoleEquations.GaugeRepresentations.ComplexCoordinateMatrices
import MonopoleEquations.GaugeRepresentations.QuaternionVectorComponents
import MonopoleEquations.GaugeRepresentations.MomentMapFormula

open scoped Quaternion RealInnerProductSpace ContDiff
open Metric
noncomputable section
namespace MonopoleEquations
namespace BijectiveContinuousLinearEquiv

def continuousLinearEquivOfBijective (f : RealFourComplexThree →L[ℝ] MatrixThreeProdReal) (hf : Function.Bijective f) : RealFourComplexThree ≃L[ℝ] MatrixThreeProdReal :=
  (LinearEquiv.ofBijective (f : RealFourComplexThree →ₗ[ℝ] MatrixThreeProdReal) hf).toContinuousLinearEquiv

theorem continuousLinearEquivOfBijective_apply (f : RealFourComplexThree →L[ℝ] MatrixThreeProdReal) (hf : Function.Bijective f) (x : RealFourComplexThree) :
    continuousLinearEquivOfBijective f hf x = f x := rfl

end BijectiveContinuousLinearEquiv
end MonopoleEquations
