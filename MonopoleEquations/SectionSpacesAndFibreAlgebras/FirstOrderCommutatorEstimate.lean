import MonopoleEquations.SectionSpacesAndFibreAlgebras.CommutatorBoundZerothLevel
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
open FirstOrderMollifierCommutator

theorem firstOrderCommutatorEstimate_holds [Fact MollifierConvolutionEstimates] [Fact DerivCommutatorL2Estimate] : FirstOrderCommutatorEstimate := by
  intro W _ _ _ W' _ _ _ ρ K k a b hρ hK ha has hb hbs
  have hgood : ∀ k, CommutatorBoundAtLevel W W' ρ K k := fun k => by
    induction k with
    | zero => exact commutatorBoundAtLevel_zero hρ hK
    | succ k ih => exact commutatorBoundAtLevel_succ hρ hK ih
  obtain ⟨C, -, hC⟩ := hgood k a b ha has hb hbs
  exact ⟨C, fun n f hf hs => hC n f hf hs⟩

instance instFactFirstOrderCommutatorEstimate [Fact MollifierConvolutionEstimates] [Fact DerivCommutatorL2Estimate] :
    Fact FirstOrderCommutatorEstimate := ⟨firstOrderCommutatorEstimate_holds⟩
end MonopoleEquations
