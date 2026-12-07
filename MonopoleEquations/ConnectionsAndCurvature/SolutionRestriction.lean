import MonopoleEquations.ConnectionsAndCurvature.SolutionIffRestriction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
open FactorRestriction

theorem solutionsRestrictToSubrepresentation_of_existsConnection [Fact ExistsConnection] : SolutionsRestrictToSubrepresentation := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P s' V' _ _ _ P' σ ι ρ hP hP' h B B' M M' hres he
  refine ⟨fun A hA => ⟨isConnection_restrict M M' hres he hA, fun f => topologicalCharge_restrict h M M' he hA f⟩,
    fun A' hA' => ?_, fun Φ' hΦ => isSmoothSection_inclusion h hres hΦ,
    fun c hc => isSmoothConfiguration_restrict hP hP' h M M' hres he hc, fun g hg => isGaugeTransformation_restrict hres hg,
    fun g' hg' => ⟨extendByOne σ g', isGaugeTransformation_extendByOne h hres hg', fun a x => restrict_extendByOne h.injective_factorIndex g' a x,
      fun a x c hc => extendByOne_apply_of_not_mem_range g' a x hc⟩,
    fun t η c hc hfix => isSolution_iff_restrict hP hP' h M M' hres he t η c hc hfix⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A, M.IsConnection A := @Fact.out ExistsConnection _ X _ _ _ _ _ r s V _ _ _ P 𝒜 B M hP
  exact ⟨_, (isConnection_mergeAlong_and_restrict h M M' hres he hA' hA₀).1, (isConnection_mergeAlong_and_restrict h M M' hres he hA' hA₀).2⟩

instance instFactRestrictedSolutionExists [Fact ExistsConnection] : Fact SolutionsRestrictToSubrepresentation := ⟨solutionsRestrictToSubrepresentation_of_existsConnection⟩

end MonopoleEquations
