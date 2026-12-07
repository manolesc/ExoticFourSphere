import MonopoleEquations.GaugeRepresentations.UnitChargeBlocks
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.FactorConjugationLift
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace PhaseRotationLinearMaps

theorem quaternionVectorOfCoords_inl (a : Fin 4 → ℝ) (ρ : Fin 3 → ℂ) (b : Fin 2) (k : Fin 3) :
    quaternionVectorOfCoords a ρ (.inl (b, k)) = (if b = 0 then (ρ k).re else (ρ k).im) • imaginaryUnits k := rfl

theorem quaternionVectorOfCoords_inr (a : Fin 4 → ℝ) (ρ : Fin 3 → ℂ) (n : Fin 4) : quaternionVectorOfCoords a ρ (.inr n) = a n • quaternionBasis n := rfl

end PhaseRotationLinearMaps
end MonopoleEquations
