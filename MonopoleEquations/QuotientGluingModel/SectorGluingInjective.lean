import MonopoleEquations.QuotientGluingModel.FoldRelationOfDistinctSectors

open Set FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.SectorGluingInjectivity

theorem sectorGluingInjective_of_properties [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions]
    [Fact SectorGluingInvariant] : SectorGluingInjective := by
  intro g hg
  have hN := (Fact.out : NormalizationPropertiesHold) g hg
  have hS := (Fact.out : TubeStripPropertiesHold) g hg
  have hB := (Fact.out : NeighborPropertiesHold) g hg
  have hM := (Fact.out : MiddleDomainPropertiesHold) g hg
  have hW := (Fact.out : GluingMapsAreStripGluingMaps) g hg
  have hF := (Fact.out : FoldingMapsAreInvolutions) g hg
  have hI := (Fact.out : SectorGluingInvariant) g hg
  refine ⟨fun a a' b h h' => ?_, fun a b b' h h' => ?_⟩
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    by_cases hij : i = j
    · subst hij
      rw [gluingRelInSector_left_unique g i a a' b hi hj]
      exact relAfterFolds_refl g a' hj.1 hj.2.2.2.1
    · exact relAfterFolds_of_gluingRelInSector_of_ne g hN hS hB hM hW ⟨hF.1, hF.2.1, hF.2.2.1⟩ hI i j hij a a' b hi hj
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    by_cases hij : i = j
    · subst hij
      obtain ⟨-, hK, hl, -, -, -, p, hp, e, eκ⟩ := hi
      obtain ⟨-, hK', hl', -, -, -, p', hp', e', eκ'⟩ := hj
      have ep : p = p' := ((hg.1.tubesAreOpenCharts _).2.2.1) hp hp' (e.trans e'.symm)
      subst ep
      obtain ⟨⟨K, d⟩, κ⟩ := b
      obtain ⟨⟨K', d'⟩, κ'⟩ := b'
      simp only at hK hK' hl hl' eκ eκ'
      rw [hK, hK', hl, hl', eκ, eκ']
    · exfalso
      obtain ⟨t1, t2⟩ := mem_tube_of_inSector g i _ _ hi.2.2.2.2.2
      obtain ⟨t3, htube⟩ := mem_tube_of_inSector g j _ _ hj.2.2.2.2.2
      rcases sectorFaces_not_both_shared_of_ne i j hij with ⟨n1, n2⟩ | ⟨n1, n2⟩
      · rcases hB.eq_or_eq_or_eq_of_mem_tube _ _ _ _ t1 t2 t3 with h | h | h
        · exact sectorVerticalFace_ne_sectorOtherFace i h
        · exact n1 h.symm
        · exact n2 h.symm
      · rcases hB.eq_or_eq_or_eq_of_mem_tube _ _ _ _ t1 t2 htube with h | h | h
        · exact sectorVerticalFace_ne_sectorOtherFace i h
        · exact n1 h.symm
        · exact n2 h.symm

instance instFactSectorGluingInjective
    [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions]
    [Fact SectorGluingInvariant] : Fact SectorGluingInjective := ⟨sectorGluingInjective_of_properties⟩

end MonopoleEquations.BubbleGluing
