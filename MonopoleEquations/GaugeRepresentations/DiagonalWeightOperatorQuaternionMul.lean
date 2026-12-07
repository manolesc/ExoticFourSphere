import MonopoleEquations.GaugeRepresentations.DiagonalWeightOperator
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace DiagonalWeightOperator

theorem quaternionMul_bifundamentalTrifundamentalRep_apply (p : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4)) (i : BifundamentalIndex ⊕ Fin 4) : bifundamentalTrifundamentalRep.quaternionMul p v i = p * v i := rfl

end DiagonalWeightOperator
end MonopoleEquations
