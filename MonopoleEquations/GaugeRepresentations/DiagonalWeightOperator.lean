import MonopoleEquations.GaugeRepresentations.ComplexCoordinateMatrices
import MonopoleEquations.GaugeRepresentations.InfinitesimalActionIdentities
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace DiagonalWeightOperator

def diagonalWeightDirection : InfinitesimalGaugeAlgebra 3 1 := InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (2, 0))

theorem bifundamentalWeightOperator_apply (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4)) (i : BifundamentalIndex ⊕ Fin 4) : bifundamentalWeightOperator v i = imaginaryUnits 0 * bifundamentalTrifundamentalRep.infinitesimalAction diagonalWeightDirection v i := rfl

end DiagonalWeightOperator
end MonopoleEquations
