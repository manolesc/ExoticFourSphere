import MonopoleEquations.QuotientGluingModel.FoldPairCutoffContinuity
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldCutoffExcision

theorem transferToFoldPairCutoffPosImage_of_excision (hPeel : FourManifoldQuotient.RotationInvariantExcision) (hNF : MonopoleEquations.BubbleGluing.NeckFiniteHomology) (hCO : MonopoleEquations.BubbleGluing.AdmissibleRelClassDescription) (hSO : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold)
    (hNO : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) (hMO : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) (hTO : MonopoleEquations.BubbleGluing.TopologicalPropertiesHold)
    (hF1O : MonopoleEquations.BubbleGluing.PairGluingIsFolding) (hF2O : MonopoleEquations.BubbleGluing.FoldGluingIsFolding) (hWO : MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps) : MonopoleEquations.BubbleGluing.TransferToFoldPairCutoffPosImage := by
  intro g hg C X _ _ _ M
  have hS := hSO g hg
  have hNb := hNO g hg
  have hMtA := hMO g hg
  have hTp := hTO g hg
  have hC := hCO g hg
  have hF1 := hF1O g hg
  have hF2 := hF2O g hg
  have hW1 := (hWO g hg).1
  have hW2 := (hWO g hg).2
  have hNk := hNF g hg
  have hN : ∀ D, g.neckRegion D ⊆ g.tubeStrip D 1 := fun D => (hNk D).1.2.2.1
  have hMt : IsOpen g.middleDomain := hTp.isOpen_pieceDomain (.middle, true)
  have hYf : IsOpen M.foldCutoffPosImage := isOpen_middleImageOf M _ fun b =>
    isOpen_middleDomain_inter_two_pos hMt (hC.continuousOn_sectorCutoff b) (continuousOn_foldCutoff hTp b)
  have hYd : IsOpen M.foldPairCutoffPosImage := isOpen_middleImageOf M _ fun b =>
    isOpen_middleDomain_inter_three_pos hMt (hC.continuousOn_sectorCutoff b) (continuousOn_foldCutoff hTp b) (continuousOn_pairGluingCutoff hTp b)
  have hnhds : ∀ i : Bool × Bool, ∀ p ∈ g.neckRegion (separatingFace i.1),
      Filter.map (middlePieceTubeMap M i) (𝓝 p) = 𝓝 (middlePieceTubeMap M i p) := by
    intro i p hp
    have hp' := mem_middleDomain_of_mem_tubeStrip hMtA (hN _ hp)
    have h1 := map_nhds_eq_of_isLocalDiffeomorphAt (hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart (separatingFace i.1) p hp'.1)
    have h2 := map_nhds_eq_of_isLocalDiffeomorphAt (M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, i.2) _ (show _ ∈ g.pieceDomain (.middle, i.2) from hp'.2))
    show Filter.map (M.pieceMap (.middle, i.2) ∘ g.normalizedTubeChart (separatingFace i.1)) (𝓝 p) = _
    rw [← Filter.map_map, h1, h2]; rfl
  have hinj : ∀ i : Bool × Bool, InjOn (middlePieceTubeMap M i) (g.neckRegion (separatingFace i.1)) := by
    intro i p hp p' hp' he
    obtain ⟨hM, -, h2⟩ := isMiddlePoint_and_cutoffs_pos_of_mem_neckRegion hS hNb hMtA hC (hN _) (separatingFace_isHorizontalOrVerticalInvDeckFace i.1) hp i.2
    obtain ⟨hM', -, h2'⟩ := isMiddlePoint_and_cutoffs_pos_of_mem_neckRegion hS hNb hMtA hC (hN _) (separatingFace_isHorizontalOrVerticalInvDeckFace i.1) hp' i.2
    rcases eq_or_pairGluingSymm_of_pieceMap_eq hC M hM hM' he h2 h2' with h | h
    · exact hS.injOn_normalizedTubeChart (separatingFace i.1) hp.1 hp'.1 (congrArg Prod.snd h)
    · exact absurd h (not_pairGluingSymm_of_normalizedTubeChart hNb (separatingFace_isHorizontalOrVerticalInvDeckFace _) (separatingFace_isHorizontalOrVerticalInvDeckFace _) hp.1 hp'.1 rfl rfl)
  have hcond : ∀ i : Bool × Bool, neckLogNormZeroSlice g i ⊆ g.neckRegion (separatingFace i.1) ∧ IsRotationInvariant (g.neckRegion (separatingFace i.1)) ∧
      IsRotationInvariant (g.neckRegion (separatingFace i.1) \ neckLogNormZeroSlice g i) ∧ middlePieceTubeMap M i '' g.neckRegion (separatingFace i.1) ⊆ M.foldCutoffPosImage ∧
      Topology.IsOpenEmbedding (fun p : ↥(g.neckRegion (separatingFace i.1)) => middlePieceTubeMap M i p.1) := by
    intro i
    refine ⟨inter_subset_left, (hNk _).1.1, isRotationInvariant_diff_scaledLogNorm_eq_zero (hNk _).1.1, ?_,
      isOpenEmbedding_restrict_of_map_nhds_eq (hNk _).1.2.1 (hnhds i) (hinj i)⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hM, h3, h2⟩ := isMiddlePoint_and_cutoffs_pos_of_mem_neckRegion hS hNb hMtA hC (hN _) (separatingFace_isHorizontalOrVerticalInvDeckFace i.1) hp i.2
    exact ⟨_, hM, h3, h2, rfl⟩
  have hdisj : ∀ i j : Bool × Bool, i ≠ j →
      Disjoint (middlePieceTubeMap M i '' g.neckRegion (separatingFace i.1)) (middlePieceTubeMap M j '' g.neckRegion (separatingFace j.1)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    obtain ⟨hM, -, h2⟩ := isMiddlePoint_and_cutoffs_pos_of_mem_neckRegion hS hNb hMtA hC (hN _) (separatingFace_isHorizontalOrVerticalInvDeckFace i.1) hp i.2
    obtain ⟨hM', -, h2'⟩ := isMiddlePoint_and_cutoffs_pos_of_mem_neckRegion hS hNb hMtA hC (hN _) (separatingFace_isHorizontalOrVerticalInvDeckFace j.1) hp' j.2
    rcases eq_or_pairGluingSymm_of_pieceMap_eq hC M hM' hM he h2' h2 with h | h
    · apply hij
      have e1 : j.2 = i.2 := congrArg (fun a : LabeledPiece × ComplexTwoSpace => a.1.2) h
      have e2 : g.normalizedTubeChart (separatingFace j.1) p' = g.normalizedTubeChart (separatingFace i.1) p := congrArg Prod.snd h
      obtain ⟨c, b⟩ := i
      obtain ⟨c', b'⟩ := j
      dsimp only at e1 e2
      subst e1
      by_cases hc : c' = c
      · subst hc; rfl
      · exact absurd e2 (normalizedTubeChart_separatingFace_ne hNb hc hp'.1 hp.1)
    · exact not_pairGluingSymm_of_normalizedTubeChart hNb (separatingFace_isHorizontalOrVerticalInvDeckFace _) (separatingFace_isHorizontalOrVerticalInvDeckFace _) hp'.1 hp.1 rfl rfl h
  have hfin : ∀ i : Bool × Bool, HasFiniteHomology ↥(g.neckRegion (separatingFace i.1) \ neckLogNormZeroSlice g i) := by
    intro i
    show HasFiniteHomology ↥(g.neckRegion (separatingFace i.1) \ (g.neckRegion (separatingFace i.1) ∩ {p | g.scaledLogNorm p.1 = 0}))
    rw [sdiff_self_inter]
    exact (hNk _).1.2.2.2
  exact (hPeel.2 X M.foldCutoffPosImage M.foldPairCutoffPosImage (Bool × Bool) (middlePieceTubeMap M) (fun i => g.neckRegion (separatingFace i.1)) (neckLogNormZeroSlice g) hYf hYd
    (foldPairCutoffPosImage_eq_diff hS hNb hMtA hC hN hF1 hF2 hW1 hW2 M) hcond hdisj).1 hfin

end MonopoleEquations.FoldCutoffExcision

namespace MonopoleEquations.BubbleGluing

theorem transferToFoldPairCutoffPosImage_holds [Fact FourManifoldQuotient.RotationInvariantExcision] [Fact NeckFiniteHomology] [Fact AdmissibleRelClassDescription] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact MiddleDomainPropertiesHold] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact GluingMapsAreStripGluingMaps] : TransferToFoldPairCutoffPosImage :=
  MonopoleEquations.FoldCutoffExcision.transferToFoldPairCutoffPosImage_of_excision Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out

instance instFactGluingAcrossWalls
    [Fact FourManifoldQuotient.RotationInvariantExcision] [Fact NeckFiniteHomology] [Fact AdmissibleRelClassDescription] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact MiddleDomainPropertiesHold] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact GluingMapsAreStripGluingMaps] : Fact TransferToFoldPairCutoffPosImage :=
  ⟨transferToFoldPairCutoffPosImage_holds⟩

end MonopoleEquations.BubbleGluing
