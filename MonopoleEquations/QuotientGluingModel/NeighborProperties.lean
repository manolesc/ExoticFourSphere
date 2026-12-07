import MonopoleEquations.QuotientGluingModel.TubeDomainMembership
open FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.NeighborTubeCompatibility

theorem neighborPropertiesHold [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact BasicCutoffProperties] : NeighborPropertiesHold := by
  intro g hg
  have E : StandingAssumptions g := ⟨(Fact.out : ParameterBoundsHold) g hg, (Fact.out : NormalizationPropertiesHold) g hg, hg.1, Fact.out⟩
  exact ⟨mem_normalizedTubeDomain_of_bounds E, exists_tubeChart_neighbor_eq_of_neighborOffset_lt E, fun D D' hne p hp p' hp' he => isNeighborCompatible_of_normalizedTubeChart_eq E D D' hne p hp p' hp' he,
    fun D D' D'' u => eq_or_eq_or_eq_of_mem_tube_of_tubeOverlapsAtCorners hg.1.tubeOverlapsAtCorners D D' D'' u⟩

instance instFactNeighborPropertiesHold [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact BasicCutoffProperties] :
    Fact NeighborPropertiesHold := ⟨neighborPropertiesHold⟩

end MonopoleEquations.BubbleGluing
