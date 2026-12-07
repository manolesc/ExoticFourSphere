import MonopoleEquations.QuotientGluingModel.SectorBoxImages
open scoped Topology
open Set Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorBoxDecomposition

variable {g : GluingData}

lemma middleDomain_subset_setOfLogRadiusGe : g.middleDomain ⊆ g.setOfLogRadiusGe (-50) := fun u hu =>
  ⟨hu.1, fun D p hp e => by linarith [hu.2.1 D p hp e]⟩

lemma isOpen_middleDomain (hT : g.TopologicalProperties) : IsOpen g.middleDomain := hT.isOpen_pieceDomain (.middle, true)

lemma continuousOn_truncLogRadius_middleDomain (hT : g.TopologicalProperties) (D : TubeFace) : ContinuousOn (g.truncLogRadius D 1) g.middleDomain :=
  (hT.continuousOn_truncLogRadius D 1 (by norm_num)).mono middleDomain_subset_setOfLogRadiusGe

lemma continuousOn_min {f h : ComplexTwoSpace → ℝ} {s : Set ComplexTwoSpace} (hf : ContinuousOn f s) (hh : ContinuousOn h s) :
    ContinuousOn (fun u => min (f u) (h u)) s :=
  continuous_min.comp_continuousOn (hf.prodMk hh)

lemma isOpen_positiveLogRadiusLocus_inter_middleDomain (hT : g.TopologicalProperties) : IsOpen (g.positiveLogRadiusLocus ∩ g.middleDomain) := by
  have h : ∀ D : TubeFace, IsOpen (g.middleDomain ∩ g.truncLogRadius D 1 ⁻¹' Ioi 0) := fun D =>
    (continuousOn_truncLogRadius_middleDomain hT D).isOpen_inter_preimage (isOpen_middleDomain hT) isOpen_Ioi
  have e : g.positiveLogRadiusLocus ∩ g.middleDomain = ⋂ D : TubeFace, (g.middleDomain ∩ g.truncLogRadius D 1 ⁻¹' Ioi 0) := by
    ext u
    simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨hP, hM⟩ D; exact ⟨hM, hP.2 D⟩
    · intro H; exact ⟨⟨(H .vertical).1.1, fun D => (H D).2⟩, (H .vertical).1⟩
  rw [e]; exact isOpen_iInter_of_finite h

lemma isOpen_positiveLogRadiusLocus (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (hR : g.FromNormalizedProperties) (hT : g.TopologicalProperties) :
    IsOpen g.positiveLogRadiusLocus := by
  rw [positiveLogRadiusLocus_eq_union hS hN hR]
  exact (isOpen_positiveLogRadiusLocus_inter_middleDomain hT).union (isOpen_iUnion fun i =>
    hS.isOpen_image_normalizedTubeChart (sectorVerticalFace i) _ (isOpen_sectorBox g i) (fun p hp => (mem_normalizedTubeDomain_and_bounds_of_mem_sectorBox hS hN hp).1))

lemma isOpen_positiveCutoffLocus (hT : g.TopologicalProperties) (hC : g.RelClassDescription) : IsOpen g.positiveCutoffLocus := by
  have c1 : ContinuousOn (fun u => g.pairGluingCutoff ((.middle, true), u)) g.middleDomain := by
    rw [show (fun u => g.pairGluingCutoff ((.middle, true), u)) = fun u =>
      min (min (g.truncLogRadius .horizontal 1 u) (g.truncLogRadius .horizontalNegDeck 1 u)) (min (g.truncLogRadius .verticalInvDeck 1 u) (g.truncLogRadius .vertical 1 u)) from
      funext pairGluingCutoff_middle_eq]
    exact continuousOn_min (continuousOn_min (continuousOn_truncLogRadius_middleDomain hT _) (continuousOn_truncLogRadius_middleDomain hT _)) (continuousOn_min (continuousOn_truncLogRadius_middleDomain hT _) (continuousOn_truncLogRadius_middleDomain hT _))
  have c2 : ContinuousOn (fun u => g.foldCutoff ((.middle, true), u)) g.middleDomain := by
    rw [show (fun u => g.foldCutoff ((.middle, true), u)) = fun u =>
      min (min (g.truncLogRadius .verticalDeck 1 u) (g.truncLogRadius .verticalInv 1 u)) (min (g.truncLogRadius .horizontalNeg 1 u) (g.truncLogRadius .horizontalDeck 1 u)) from
      funext foldCutoff_middle_eq]
    exact continuousOn_min (continuousOn_min (continuousOn_truncLogRadius_middleDomain hT _) (continuousOn_truncLogRadius_middleDomain hT _)) (continuousOn_min (continuousOn_truncLogRadius_middleDomain hT _) (continuousOn_truncLogRadius_middleDomain hT _))
  have c3 : ContinuousOn (fun u => g.sectorCutoff ((.middle, true), u)) g.middleDomain := hC.continuousOn_sectorCutoff true
  have o1 := c1.isOpen_inter_preimage (isOpen_middleDomain hT) (isOpen_Ioi (a := (0 : ℝ)))
  have o2 := (c2.mono inter_subset_left).isOpen_inter_preimage o1 (isOpen_Ioi (a := (0 : ℝ)))
  have o3 := ((c3.mono inter_subset_left).mono inter_subset_left).isOpen_inter_preimage o2
    (isOpen_Ioi (a := (0 : ℝ)))
  convert o3 using 1
  ext u
  simp only [GluingData.positiveCutoffLocus, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, and_assoc]

end MonopoleEquations.SectorBoxDecomposition

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.SectorBoxDecomposition

theorem positiveCutoffLocusAlternatingRankSum_holds [Fact MonopoleEquations.BubbleGluing.PositiveLocusAlternatingRankSum] [Fact MonopoleEquations.BubbleGluing.AdmissibleRelClassDescription] [Fact MonopoleEquations.BubbleGluing.RadialRegionFiniteHomology]
    [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NormalizationPropertiesHold] [Fact MonopoleEquations.BubbleGluing.TopologicalPropertiesHold]
    [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.AlternatingRankSumOpenUnionFormula] [Fact FourManifoldQuotient.RotationInvariantExcision] : MonopoleEquations.BubbleGluing.PositiveCutoffLocusAlternatingRankSum := by
  intro g hg hfin
  have hS : g.NormalizedTubeChartProperties := (Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) g hg
  have hR : g.FromNormalizedProperties := (Fact.out : MonopoleEquations.BubbleGluing.NormalizationPropertiesHold) g hg
  have hT : g.TopologicalProperties := (Fact.out : MonopoleEquations.BubbleGluing.TopologicalPropertiesHold) g hg
  have hC : g.RelClassDescription := (Fact.out : MonopoleEquations.BubbleGluing.AdmissibleRelClassDescription) g hg
  have hBF : MonopoleEquations.BubbleGluing.RadialRegionFiniteHomology := Fact.out
  have hB : FourManifoldQuotient.AlternatingRankSumBasicProperties := Fact.out
  have hMV : FourManifoldQuotient.AlternatingRankSumOpenUnionFormula := Fact.out
  have hP : FourManifoldQuotient.RotationInvariantExcision := Fact.out
  have hpos : HasAlternatingRankSum ↥g.positiveLogRadiusLocus 2 := (Fact.out : MonopoleEquations.BubbleGluing.PositiveLocusAlternatingRankSum) g hg
  have hi : ∀ i, cellClosedDisc g i ⊆ sectorBox g i ∧ IsRotationInvariant (sectorBox g i) ∧ IsRotationInvariant (sectorBox g i \ cellClosedDisc g i) ∧
      g.normalizedTubeChart (sectorVerticalFace i) '' sectorBox g i ⊆ g.positiveLogRadiusLocus ∧
      Topology.IsOpenEmbedding (fun p : ↥(sectorBox g i) => g.normalizedTubeChart (sectorVerticalFace i) p.1) := fun i =>
    ⟨sep_subset _ _, (isRotationInvariant_sectorBox g i).1, (isRotationInvariant_sectorBox g i).2, image_sectorBox_subset_positiveLogRadiusLocus hS hN i,
      isOpenEmbedding_normalizedTubeChart hS _ (isOpen_sectorBox g i) (fun p hp => (mem_normalizedTubeDomain_and_bounds_of_mem_sectorBox hS hN hp).1)⟩
  exact (hP.2 ComplexTwoSpace g.positiveLogRadiusLocus g.positiveCutoffLocus (Fin 6) (fun i => g.normalizedTubeChart (sectorVerticalFace i)) (sectorBox g) (cellClosedDisc g)
    (isOpen_positiveLogRadiusLocus hS hN hR hT) (isOpen_positiveCutoffLocus hT hC) (positiveCutoffLocus_eq_diff hS hN hR) hi (disjoint_image_sectorBox hS hN hR)).2
    (fun i => hasFiniteHomology_sectorBox hg hBF hB hMV hS hN hR i) ⟨hpos.choose, hpos.choose_spec.1⟩ hfin 2 hpos

instance instFactPositiveCutoffLocusAlternatingRankSum
    [Fact MonopoleEquations.BubbleGluing.PositiveLocusAlternatingRankSum] [Fact MonopoleEquations.BubbleGluing.AdmissibleRelClassDescription] [Fact MonopoleEquations.BubbleGluing.RadialRegionFiniteHomology]
    [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NormalizationPropertiesHold] [Fact MonopoleEquations.BubbleGluing.TopologicalPropertiesHold]
    [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.AlternatingRankSumOpenUnionFormula] [Fact FourManifoldQuotient.RotationInvariantExcision] : Fact MonopoleEquations.BubbleGluing.PositiveCutoffLocusAlternatingRankSum := ⟨positiveCutoffLocusAlternatingRankSum_holds⟩

end MonopoleEquations.BubbleGluing
