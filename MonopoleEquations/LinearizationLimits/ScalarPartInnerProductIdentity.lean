import MonopoleEquations.LinearizationLimits.DeformationScalarPartCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace DeformationScalarPartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem l2Inner_inclusion_eq_of_infinitesimalGaugeAction_eq_zero [Fact DeformationOperatorGaugePartSurjective] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary)
    {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) {c : Configuration 𝒜 r s V} (hc : M₀.IsSmoothConfiguration c) (vAd : B₀.adjointCocycle.IsOrthogonalCocycle)
    {ξ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)} (hξ : B₀.adjointCocycle.IsSmoothSection ξ)
    (hinf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction (M₀.frame a) (c.potential a) (c.matterField a) (ξ a) x = 0)
    {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hσ : B₀.adjointCocycle.IsSmoothSection (gaugeAlgebraComponent σ)) {w : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hw : B₀.configCocycle.IsSmoothSection w) :
    M₀.l2Inner (fun a x => (orthogonalSumMk 0 (orthogonalSumMk (ξ a x) 0) : DeformationDomainFiber r s V)) σ =
      M₀.l2Inner ξ (fun a x => gaugeAlgebraComponent σ a x - deformationScalarPart M₀ c w a x) := by
  have e0 : M₀.l2Inner (fun a x => (orthogonalSumMk 0 (orthogonalSumMk (ξ a x) 0) : DeformationDomainFiber r s V)) σ = M₀.l2Inner ξ (gaugeAlgebraComponent σ) := by
    simp only [CompatibleMetric.l2Inner, inner_orthogonalSumMk_gaugeAlgebra]
    rfl
  have hd := isSmoothSection_deformationScalarPart hP M₀ hc hw
  have hy : B₀.adjointCocycle.IsSmoothSection (fun a x => gaugeAlgebraComponent σ a x - deformationScalarPart M₀ c w a x) := (smoothSectionCalculus_self M₀.frameGeometry _).isSmoothSection_sub hσ hd
  have h1 := ((smoothSectionCalculus_self M₀.frameGeometry _).isSmooth_inner vAd hξ hy).1
  have h2 := ((smoothSectionCalculus_self M₀.frameGeometry _).isSmooth_inner vAd hξ hd).1
  have e1 : M₀.l2Inner ξ (gaugeAlgebraComponent σ) = M₀.l2Inner ξ (fun a x => gaugeAlgebraComponent σ a x - deformationScalarPart M₀ c w a x) + M₀.l2Inner ξ (deformationScalarPart M₀ c w) := by
    simp only [CompatibleMetric.l2Inner]
    rw [← (frameMetric_integralProperties M₀.frameGeometry).integral_add h1 h2]
    congr 1
    funext a x
    rw [← inner_add_right, sub_add_cancel]
  have e2 : M₀.l2Inner ξ (deformationScalarPart M₀ c w) = 0 := by
    have := ((@Fact.out DeformationOperatorGaugePartSurjective _) r s V _ P 𝒜 B₀ M₀ hP c hc).2 ξ w hξ hw
    refine this.trans ?_
    rw [neg_eq_zero, CompatibleMetric.l2Inner, (frameMetric_integralProperties M₀.frameGeometry).integral_congr (g := fun _ _ => 0) fun a x hx => ?_, geometryIntegral_zero]
    simp [hinf a x hx]
  rw [e0, e1, e2, add_zero]

end DeformationScalarPartLimit
end MonopoleEquations
