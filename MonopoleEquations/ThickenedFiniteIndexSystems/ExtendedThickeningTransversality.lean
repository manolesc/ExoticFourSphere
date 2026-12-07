import MonopoleEquations.ThickenedFiniteIndexSystems.AugmentedLinearizationSurjectivity

noncomputable section
namespace MonopoleEquations

theorem extendedThickeningZerosTransverse_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ThickeningCompletionSmoothValues] [Fact ThickeningCompletionFiniteIndexProperties] [Fact CompletedPerturbationIsAdmissible]
    [Fact SmoothExtensionClosedUnderOperations] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGlobalAxioms] [Fact IndexCalculus] [Fact IndexStability]
    [Fact ApproximableIsClosedIdeal] : ExtendedThickeningZerosTransverse := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 h𝒮 k hk J G _ 𝒢 val hR q σ κ hok SW SP _ _ _ _ N Θ hΘ
    O₀ O₁ ε r T hT ix t u ξ
  exact ⟨AugmentedLinearizationSurjectivity.fieldEquation_augment_eq_zero_iff_isExtendedZero h𝒮 hk hR hok hΘ hT t u ξ,
    fun _ htr => AugmentedLinearizationSurjectivity.fderiv_fieldEquation_augment_surjective h𝒮 hk hR hok hΘ hT t u ξ htr⟩

instance instFactThickeningCompletionPerturbedValues
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ThickeningCompletionSmoothValues] [Fact ThickeningCompletionFiniteIndexProperties] [Fact CompletedPerturbationIsAdmissible] [Fact SmoothExtensionClosedUnderOperations]
    [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGlobalAxioms] [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] :
    Fact ExtendedThickeningZerosTransverse :=
  ⟨extendedThickeningZerosTransverse_holds⟩

end MonopoleEquations
