import MonopoleEquations.RadialAndCylinderGauges.ReflectionGaugeEquivalence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedConfigurationReflection

theorem regularSolutionListReflectionInvariant_holds [Fact FrameChangeActionProperties] [Fact ReflectionCovariance] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] : RegularSolutionListReflectionInvariant := by
  intro τ hτ t₀ t' y R₁ e m c _ h
  have hsm : ∀ i, ContDiffOn ℝ ∞ (c i) puncturedPlane := fun i => contDiffOn_of_weightedConfiguration hτ (h.boundedWeightedSolution i).1.weightedConfiguration
  refine ⟨fun i => boundedWeightedSolution_reflectConfiguration hτ (h.boundedWeightedSolution i), fun i => hasTrivialWeightedKernel_reflectConfiguration hτ (hsm i) (h.regular i), ?_, ?_⟩
  · intro i j hij
    apply h.eq_of_weightedGaugeEquivalent i j
    have := weightedGaugeEquivalent_reflectConfiguration hτ (contDiffOn_reflectConfiguration (hsm i)) hij
    rwa [negLastTwoCoords_negLastTwoCoords, reflectConfiguration_reflectConfiguration, reflectConfiguration_reflectConfiguration] at this
  · intro c' hc'
    have h2 := boundedWeightedSolution_reflectConfiguration hτ hc'
    rw [negLastTwoCoords_negLastTwoCoords, reflectPolynomialMap_reflectPolynomialMap] at h2
    obtain ⟨i, hi⟩ := h.exists_weightedGaugeEquivalent _ h2
    refine ⟨i, ?_⟩
    have := weightedGaugeEquivalent_reflectConfiguration hτ (hsm i) hi
    rwa [reflectConfiguration_reflectConfiguration] at this

instance instFactTauSymmetry
    [Fact FrameChangeActionProperties] [Fact ReflectionCovariance] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] : Fact RegularSolutionListReflectionInvariant := ⟨regularSolutionListReflectionInvariant_holds⟩

end MonopoleEquations
