import MonopoleEquations.QuotientGluingModel.VerticalFoldImageExclusion
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

def HasSmallScaledLogInHorizontalTubes (u : ComplexTwoSpace) : Prop := ∀ D : TubeFace, (D = .horizontalNeg ∨ D = .horizontalDeck) → ∀ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u → g.scaledLogNorm p.1 < 1

theorem hasSmallScaledLogInHorizontalTubes_of_lt_one (hB : g.TubeNeighborProperties) (hS : g.NormalizedTubeChartProperties) {D : TubeFace} (hD : D = .horizontalNeg ∨ D = .horizontalDeck) {p : ComplexTwoSpace}
    {u : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hpu : g.normalizedTubeChart D p = u) (hl : g.scaledLogNorm p.1 < 1) : HasSmallScaledLogInHorizontalTubes g u := by
  intro D' hD' q hq hqu
  rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
  · rw [hS.injOn_normalizedTubeChart .horizontalNeg hq hp (hqu.trans hpu.symm)]; exact hl
  · exact (false_of_inTubeImage_horizontalDeck_horizontalNeg g hB ⟨q, hq, hqu⟩ ⟨p, hp, hpu⟩).elim
  · exact (false_of_inTubeImage_horizontalDeck_horizontalNeg g hB ⟨p, hp, hpu⟩ ⟨q, hq, hqu⟩).elim
  · rw [hS.injOn_normalizedTubeChart .horizontalDeck hq hp (hqu.trans hpu.symm)]; exact hl

theorem exists_foldGluing_partner_of_foldCutoff_lt_one (hO : g.IsAdmissible) (hB : g.TubeNeighborProperties) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hMF : FoldingMapsAreInvolutions)
    (hM23 : MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties) {c : LabeledPiece × ComplexTwoSpace} (hc : IsMiddleHorizontalTubePoint g c) (hh : g.foldCutoff c < 1) :
    (HasSmallScaledLogInHorizontalTubes g c.2 ∧ ∃ d, g.FoldGluing c d ∧ IsMiddleHorizontalTubePoint g d ∧ (LabelMatchesDeckTube g d ↔ ¬ LabelMatchesDeckTube g c)) ∨ ∃ d, g.FoldGluing c d ∧ IsVerticalFoldImageOfCorner g d := by
  have hcM := hc.1
  simp only [GluingData.foldCutoff, hcM, if_true, min_lt_iff] at hh
  rcases hh with (h | h) | (h | h)
  · obtain ⟨p, hp, hpc, hlr⟩ := exists_preimage_of_truncLogRadius_lt_one g hS h
    rcases hc.2.2 with h23 | ⟨r, hr, hrc⟩
    · exact (false_of_inTubeImage_of_not_neighbor g hB (D := .verticalDeck) (D' := .horizontalDeck) (by decide) (by decide) ⟨p, hp, hpc⟩ h23).elim
    · right
      have hpS := mem_tubeStrip_of_scaledLogNorm_lt_one g hM hp (hpc ▸ hc.2.1) hlr
      have hfS := (hMF g hO).1.1.mapsTo hpS
      exact ⟨(swapLabel c.1, g.normalizedTubeChart .verticalDeck (verticalFoldingMap p)), Or.inl ⟨hcM, hcM, by simp [swapLabel], hc.2.1,
        (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hfS).2, p, hp, verticalFoldingMap p, (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hfS).1, hpc, rfl, hlr, rfl⟩,
        p, hpS, r, hr, hrc.trans hpc.symm, rfl⟩
  · obtain ⟨p, hp, hpc, -⟩ := exists_preimage_of_truncLogRadius_lt_one g hS h
    rcases hc.2.2 with h' | h'
    · exact (false_of_inTubeImage_of_not_neighbor g hB (D := .verticalInv) (D' := .horizontalDeck) (by decide) (by decide) ⟨p, hp, hpc⟩ h').elim
    · exact (false_of_inTubeImage_of_not_neighbor g hB (D := .verticalInv) (D' := .horizontalNeg) (by decide) (by decide) ⟨p, hp, hpc⟩ h').elim
  · obtain ⟨p, hp, hpc, hlr⟩ := exists_preimage_of_truncLogRadius_lt_one g hS h
    left
    refine ⟨hasSmallScaledLogInHorizontalTubes_of_lt_one g hB hS (Or.inl rfl) hp hpc hlr, ?_⟩
    have hpS := mem_tubeStrip_of_scaledLogNorm_lt_one g hM hp (hpc ▸ hc.2.1) hlr
    have hfS := (hMF g hO).2.2.1.1.mapsTo hpS
    have hfD := (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hfS).1
    refine ⟨(swapLabel c.1, g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p)), Or.inr (Or.inr (Or.inl ⟨hcM, hcM, by simp [swapLabel],
      hc.2.1, (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hfS).2, p, hp, horizontalNegFoldingMap p, hfD, hpc, rfl, hlr, rfl⟩)),
      ⟨hcM, (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hfS).2, Or.inr ⟨_, hfD, rfl⟩⟩, ?_⟩
    have n1 : ¬ InTubeImage g .horizontalDeck c.2 := fun h' => false_of_inTubeImage_horizontalDeck_horizontalNeg g hB h' ⟨p, hp, hpc⟩
    have n2 : ¬ InTubeImage g .horizontalDeck (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p)) := fun h' => false_of_inTubeImage_horizontalDeck_horizontalNeg g hB h' ⟨_, hfD, rfl⟩
    unfold LabelMatchesDeckTube
    simp only [swapLabel, n1, n2]
    cases c.1.2 <;> simp
  · obtain ⟨p, hp, hpc, hlr⟩ := exists_preimage_of_truncLogRadius_lt_one g hS h
    left
    refine ⟨hasSmallScaledLogInHorizontalTubes_of_lt_one g hB hS (Or.inr rfl) hp hpc hlr, ?_⟩
    have hpS := mem_tubeStrip_of_scaledLogNorm_lt_one g hM hp (hpc ▸ hc.2.1) hlr
    obtain ⟨p', hp'S, hf⟩ := (hM23 g hO).2.1 p hpS
    have hfD := (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hp'S).1
    refine ⟨(swapLabel c.1, g.normalizedTubeChart .horizontalDeck p'), Or.inr (Or.inr (Or.inr ⟨hcM, hcM, by simp [swapLabel],
      hc.2.1, (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hp'S).2, p, hp, p', hfD, hpc, rfl, hlr, hf⟩)),
      ⟨hcM, (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hp'S).2, Or.inl ⟨_, hfD, rfl⟩⟩, ?_⟩
    have n1 : InTubeImage g .horizontalDeck c.2 := ⟨p, hp, hpc⟩
    have n2 : InTubeImage g .horizontalDeck (g.normalizedTubeChart .horizontalDeck p') := ⟨_, hfD, rfl⟩
    unfold LabelMatchesDeckTube
    simp only [swapLabel, n1, n2]
    cases c.1.2 <;> simp

theorem relAfterWalls_or_label_swap_of_relAfterFolds (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hB : g.TubeNeighborProperties) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties)
    (hJ : TubeChartsCompatibleAtCrossings) (hMW : GluingMapsAreStripGluingMaps) (hMF : FoldingMapsAreInvolutions) (hM23 : MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties)
    (hF1 : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff) (hF2 : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff)
    {c c' : LabeledPiece × ComplexTwoSpace} (hc : IsMiddleHorizontalTubePoint g c) (hc' : IsMiddleHorizontalTubePoint g c') (h : g.RelAfterFolds c c') :
    g.RelAfterWalls c c' ∨ (HasSmallScaledLogInHorizontalTubes g c.2 ∧ (LabelMatchesDeckTube g c' ↔ ¬ LabelMatchesDeckTube g c)) := by
  unfold GluingData.RelAfterFolds FoldedRel at h
  rcases h with h | ⟨a1, b1, h1, hp2, h2⟩
  · exact Or.inl h
  have hh : g.foldCutoff c < 1 := by rw [hF2.height_eq_of_rel _ _ h1]; exact (hF2.mem_height_of_fold _ _ hp2).2.2.1
  rcases exists_foldGluing_partner_of_foldCutoff_lt_one g hO hB hS hM hMF hM23 hc hh with ⟨hlo, d, hd, hdt, hdT⟩ | ⟨d, hd, hdF⟩
  · right
    have hdc := relAfterWalls_trans g hF1 (hF2.rel_of_fold_of_rel c a1 d b1 hd hp2 h1) h2
    exact ⟨hlo, (labelMatchesDeckTube_iff_of_relAfterWalls g hO hA hB hdc hdt hc').symm.trans hdT⟩
  · exact (false_of_verticalFoldImage_relAfterWalls g hO hA hB hS hM hJ hMW hMF hdF
      (relAfterWalls_trans g hF1 (hF2.rel_of_fold_of_rel c a1 d b1 hd hp2 h1) h2) hc').elim

end MonopoleEquations.ExtendedCoverInjectivity
