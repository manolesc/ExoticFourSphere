import MonopoleEquations.QuotientGluingModel.SectorGluingLocalDiffeomorphism
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.SectorChartSurjectivity
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem sectorGluingSurjective [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] : SectorGluingSurjective := by
  intro g hadm b hb hK hka
  have hb' : b.1.1 = .firstEnd ∨ b.1.1 = .secondEnd := by
    revert hb; cases b.1.1 <;> simp
  by_cases hA : 0 ≤ g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 / 4 ∧ 0 ≤ 2 * g.scaledLogNorm b.2.1 + g.scaledLogNorm b.2.2
  · rcases hb' with h | h
    · exact exists_sectorGluing_firstEnd_of_nonneg g hadm b h hK hka hA.1 hA.2
    · exact exists_sectorGluing_secondEnd_of_nonneg g hadm b h hK hka hA.1 hA.2
  by_cases hB : 2 * g.scaledLogNorm b.2.1 + g.scaledLogNorm b.2.2 ≤ 0 ∧ g.scaledLogNorm b.2.2 ≤ g.scaledLogNorm b.2.1
  · rcases hb' with h | h
    · exact exists_sectorGluing_firstEnd_of_two_mul_add_nonpos g hadm b h hK hka hB.1 hB.2
    · exact exists_sectorGluing_secondEnd_of_two_mul_add_nonpos g hadm b h hK hka hB.1 hB.2
  have hC : g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 / 4 ≤ 0 ∧ g.scaledLogNorm b.2.1 ≤ g.scaledLogNorm b.2.2 := by
    rcases le_or_gt 0 (2 * g.scaledLogNorm b.2.1 + g.scaledLogNorm b.2.2) with h | h
    · have h' : g.scaledLogNorm b.2.1 - g.scaledLogNorm b.2.2 / 4 < 0 := by
        by_contra hc; exact hA ⟨not_lt.mp hc, h⟩
      constructor <;> linarith
    · have h' : g.scaledLogNorm b.2.1 < g.scaledLogNorm b.2.2 := by
        by_contra hc; exact hB ⟨h.le, not_lt.mp hc⟩
      constructor <;> linarith
  rcases hb' with h | h
  · exact exists_sectorGluing_firstEnd_of_sub_div_four_nonpos g hadm b h hK hka hC.1 hC.2
  · exact exists_sectorGluing_secondEnd_of_sub_div_four_nonpos g hadm b h hK hka hC.1 hC.2

instance instFactSectorGluingSurjective [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] :
    Fact SectorGluingSurjective := ⟨sectorGluingSurjective⟩

theorem sectorGluingIsLocalGraph [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] [Fact TubeStripPropertiesHold] [Fact TopologicalPropertiesHold] : SectorGluingIsLocalGraph := by
  intro g hadm
  refine ⟨fun a b h => exists_isSmoothLocalDiffeomorphAt_sectorGluing g hadm a b h, ?_⟩
  rintro a b (h | h)
  · obtain ⟨φ, h1, h2, h3⟩ := exists_isSmoothLocalDiffeomorphAt_sectorGluing g hadm a b h
    exact ⟨φ, h1, h2, h3.mono fun v hv => Or.inl hv⟩
  · obtain ⟨φ, h1, h2, h3⟩ := exists_isSmoothLocalDiffeomorphAt_sectorGluing_symm g hadm a b h
    exact ⟨φ, h1, h2, h3.mono fun v hv => Or.inr hv⟩

instance instFactSectorGluingIsLocalGraph [Fact FourManifoldQuotient.LocalDiffeomorphCriteria] [Fact TubeStripPropertiesHold]
    [Fact TopologicalPropertiesHold] : Fact SectorGluingIsLocalGraph := ⟨sectorGluingIsLocalGraph⟩

end MonopoleEquations.BubbleGluing
