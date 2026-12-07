import MonopoleEquations.BubbleTreeModels.DegreeAtEndpoints
import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OffFiniteEquivalenceReflexivity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem gaugeEquivalentOffFinite_refl (B : LiftedPrincipalBundle P 𝒜) : GaugeEquivalentOffFinite B B := by
  refine ⟨fun a b x _ => ⟨rfl, rfl⟩, ∅, fun _ _ => 1, fun a => ⟨contDiffOn_const, fun x _ => ?_⟩, ?_⟩
  · exact one_mem _
  · intro a b x _
    simp

end OffFiniteEquivalenceReflexivity

open OffFiniteEquivalenceReflexivity in
theorem degree_eq_at_endpoints [Fact ExistsGoodThickening] [Fact HasRootChartsOfGoodRegion] [Fact ExistsFiniteDimensionalReductionWithDegree] [Fact ExistsMomentEndData] [Fact DegreeEqAtEndTimesOfEndConditions] :
    DegreeEqAtEndpoints := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B 𝒟 E hS hE hW hD0 hD1 J hJ ℛ
  have hB := gaugeEquivalentOffFinite_refl B
  obtain ⟨p, b, ε, δ, hx, h⟩ := (Fact.out : ExistsGoodThickening) r s V X P 𝒜 B hB 𝒟 hS E hE hW
  subst hx
  obtain ⟨hp, hN, hε, hε1, hδ, hδ1⟩ := h.isAdmissible_and_bounds
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-δ) (1 + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hC : IsGoodThickening 𝒟 p b ε := by
    refine ⟨⟨hp, hN, hε, hε1⟩, h.extension_isAdmissible_onRegion, ?_, ?_, ?_, h.exists_limit, ?_⟩
    · obtain ⟨Ω', h1, h2, h3⟩ := h.exists_closed_domain_thickenedInterval
      exact ⟨Ω', h1, h2, fun B' z hz ht => h3 B' z hz (hI _ ht)⟩
    · intro B' z hz ht
      obtain ⟨h1, h2, h3, h4, -⟩ := h.good_region B' z hz (hI _ ht)
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨κ, hκ⟩ := h.exists_wordValue_bound
      exact ⟨κ, fun B' z hz ht i w hw => hκ B' z hz ⟨by linarith [ht.1], by linarith [ht.2]⟩ i w hw⟩
    · exact (Fact.out : HasRootChartsOfGoodRegion) r s V X P 𝒜 B hB 𝒟 hS p b ε δ hp h.extension_isAdmissible_onRegion hε hδ h.good_region
  obtain ⟨k, Y, _, _, _, K, z, χ, hK, hdeg⟩ := (Fact.out : ExistsFiniteDimensionalReductionWithDegree) r s V X P 𝒜 B hB 𝒟 hS p b ε δ h J hJ ℛ
  obtain ⟨L, J', R, ι, ε', Λ, hE'⟩ := (Fact.out : ExistsMomentEndData) r s V X P 𝒜 B hB 𝒟 hS p b ε hC hD0 hD1 k Y K z χ hK
  obtain ⟨n, h0, h1⟩ := (Fact.out : DegreeEqAtEndTimesOfEndConditions) k Y K _ _ R ι ε' Λ hE'
  exact ⟨n, hdeg 0 ⟨le_rfl, zero_le_one⟩ n h0, hdeg 1 ⟨zero_le_one, le_rfl⟩ n h1⟩

instance instFactDegreeEqAtEndpoints
    [Fact ExistsGoodThickening] [Fact HasRootChartsOfGoodRegion] [Fact ExistsFiniteDimensionalReductionWithDegree] [Fact ExistsMomentEndData] [Fact DegreeEqAtEndTimesOfEndConditions] :
    Fact DegreeEqAtEndpoints := ⟨degree_eq_at_endpoints⟩

theorem degreeInvariance_of_degreeEqAtEndpoints [Fact DegreeEqAtEndpoints] [Fact OrientedCompletionRealizationZeroSet] [Fact DegreeWellDefined] : DegreeEqZeroOfEmptyStart := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B 𝒟 E hS hE hW hD0 hD1 h0 J hJ ℛ
  obtain ⟨n, hn0, hn1⟩ := (Fact.out : DegreeEqAtEndpoints) r s V X P 𝒜 B 𝒟 E hS hE hW hD0 hD1 J hJ ℛ
  have hZ := (Fact.out : OrientedCompletionRealizationZeroSet) X 𝒜 r s V P hS.isAdmissible B 𝒟 E J ℛ hE
  have hn : n = 0 := (hZ.2.2.2 0 h0 n).1 hn0
  subst hn
  have hDB := (Fact.out : DegreeWellDefined) _ _ _ _ _ ℛ.extendedSystem (augmentedLinearMap ℛ.stabilizedLinearization) hZ.1 1
  exact ⟨hn1, fun m hm => hDB.2.2.1 m 0 hm hn1⟩

instance instFactDegreeInvariantUnderBubbling
    [Fact DegreeEqAtEndpoints] [Fact OrientedCompletionRealizationZeroSet] [Fact DegreeWellDefined] : Fact DegreeEqZeroOfEmptyStart := ⟨degreeInvariance_of_degreeEqAtEndpoints⟩

end MonopoleEquations
