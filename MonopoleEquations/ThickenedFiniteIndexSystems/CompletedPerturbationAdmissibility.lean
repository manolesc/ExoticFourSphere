import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedLevelRegularityAtZero
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open CompletedScaleRegularity

theorem completedPerturbationIsAdmissible [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact SmoothExtensionClosedUnderOperations] [Fact ApproximableIsClosedIdeal]
    [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionLocalSlice] [Fact EllipticRegularityBootstrap] : CompletedPerturbationIsAdmissible := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR q σ κ hok
  have heσ : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, σ t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (σ t u) :=
    fun t g hg u => (hok.perturbation_equivariant_constraint_invariant t g hg u).1
  obtain ⟨hκ1, hκ2⟩ := contDiff_smoothExtensionInto_and_action_invariant 𝒮 hV hk hR κ hok.constraint_extendsSmoothly (fun t g hg u => (hok.perturbation_equivariant_constraint_invariant t g hg u).2)
  exact ⟨isEquivariantPerturbation_completedPerturbation 𝒮 hV hk hR σ hok.perturbation_extendsSmoothly heσ, hκ1, hκ2, fieldEquation_add_completedPerturbation_toCompletedLevel 𝒮 hV hk hR σ hok.perturbation_extendsSmoothly,
    fun t x hx h0 => exists_action_eq_toCompletedLevel_of_zero 𝒮 hV hk hR σ hok.perturbation_extendsSmoothly heσ t x hx h0⟩

instance instFactCompletedPerturbationIsAdmissible
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact SmoothExtensionClosedUnderOperations] [Fact ApproximableIsClosedIdeal]
    [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionLocalSlice] [Fact EllipticRegularityBootstrap] : Fact CompletedPerturbationIsAdmissible := ⟨completedPerturbationIsAdmissible⟩
end MonopoleEquations
