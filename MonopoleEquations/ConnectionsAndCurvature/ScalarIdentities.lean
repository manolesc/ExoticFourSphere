import MonopoleEquations.ConnectionsAndCurvature.SecondCovariantDerivativeTrace
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations

theorem scalarIdentities [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact ParallelMapProperties] :
    ScalarIdentities where
  divergence_inner := fun hΓ _ hx hu hw => CovariantDerivativeCalculus.divergence_inner hΓ hx hu hw
  divergence_smul := fun hφ hw => CovariantDerivativeCalculus.divergence_smul hφ hw
  divCovariantDeriv_inner := fun he hΓ hu hv _ hx => CovariantDerivativeCalculus.divCovariantDeriv_inner he hΓ hu hv hx
  traceSecondCovariantDeriv_normSq := fun he hΓ hu _ hx => CovariantDerivativeCalculus.divCovariantDeriv_norm_sq he hΓ hu hx
  norm_covariantDeriv_normSq_le := fun hΓ _ hx hu => CovariantDerivativeCalculus.norm_covariantDeriv_normSq_le hΓ hx hu
  traceSecondCovariantDeriv_comp := fun he hf _ hx hF => CovariantDerivativeCalculus.divCovariantDeriv_comp he hf hx hF
  traceSecondCovariantDeriv_eq_divergence := fun he hΓ hu _ hx k => CovariantDerivativeCalculus.divCovariantDeriv_covariantDeriv_apply he hΓ hu hx k

instance instFactScalarIdentities
    [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact ParallelMapProperties] : Fact ScalarIdentities :=
  ⟨scalarIdentities⟩

end MonopoleEquations
