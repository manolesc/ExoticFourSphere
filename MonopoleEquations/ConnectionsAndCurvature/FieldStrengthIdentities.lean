import MonopoleEquations.ConnectionsAndCurvature.DivergenceCurvatureIdentities
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations

theorem fieldStrengthIdentities [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact ParallelMapProperties] [Fact TwoFormDecomposition] :
    FieldStrengthIdentities where
  covariantDeriv_fieldStrength_cyclic := fun he hA _ hx i j k => SelfDualFieldStrengthDivergence.cyclic_covariantDeriv_fieldStrength_eq_zero he hA hx i j k
  divergence_fieldStrength_eq := fun he hA _ hx => SelfDualFieldStrengthDivergence.divergence_selfDualFieldStrength_eq Fact.out Fact.out he hA hx
  fieldStrength_add := fun hA ha i j => SelfDualFieldStrengthDivergence.fieldStrength_add hA ha i j
  divergence_divergence_eq_curvature := fun he hΓ hB hBs _ hx =>
    SelfDualFieldStrengthDivergence.divergence_divergence_eq_sum_curvature Fact.out Fact.out Fact.out Fact.out he hΓ hB hBs hx
  lap_twoForm_eq_curvature_of_closed := fun he hΓ hB hBs hbi _ hx j k =>
    SelfDualFieldStrengthDivergence.divCovariantDeriv_eq_antisymmetrize_add_curvature Fact.out Fact.out Fact.out he hΓ hB hBs hbi hx j k

instance instFactFieldStrengthIdentities
    [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact ParallelMapProperties] [Fact TwoFormDecomposition] :
    Fact FieldStrengthIdentities := ⟨fieldStrengthIdentities⟩

end MonopoleEquations
