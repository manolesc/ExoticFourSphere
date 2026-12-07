import MonopoleEquations.BubblingCompactness.ChiralSecondOrderResidualWeight
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations

theorem basicFieldWeights_holds [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact RepresentationBracketIdentities] : BasicFieldWeights := by
  intro r s V _ _ P τ hP
  have hL : P.BracketIdentities := (Fact.out : RepresentationBracketIdentities) r s V P hP
  exact ⟨SpinorFieldWeight.hasWeight_structureCoeff P τ, SpinorFieldWeight.hasWeight_fieldStrength P τ, SpinorFieldWeight.hasWeight_spinor P τ, SpinorFieldWeight.hasWeight_selfDualFieldStrength P τ hL,
    SpinorFieldWeight.curvature_eq_fieldStrength P hL, SpinorFieldWeight.hasWeight_sumCovariantDerivSq P τ hP hL Fact.out⟩

instance instFactFieldWeightEstimate
    [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact RepresentationBracketIdentities] : Fact BasicFieldWeights := ⟨basicFieldWeights_holds⟩

end MonopoleEquations
