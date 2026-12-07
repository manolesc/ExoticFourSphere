import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments

open Matrix
noncomputable section
namespace MonopoleEquations
namespace CoordinatePairSwap

def swap (p : TwoByThreeComplexData) : TwoByThreeComplexData := (p.2.1, p.1, p.2.2.2, p.2.2.1)

theorem swap_swap (p : TwoByThreeComplexData) : swap (swap p) = p := rfl

end CoordinatePairSwap
end MonopoleEquations
