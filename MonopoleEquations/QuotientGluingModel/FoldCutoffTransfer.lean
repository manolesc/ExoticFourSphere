import MonopoleEquations.QuotientGluingModel.FoldCutoffOpenness

open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FoldTransfer
open FaceFold

variable {g : GluingData}

lemma isRotationInvariant_diff_setOf {S : Set ComplexTwoSpace} (hS : IsRotationInvariant S) (P : ℝ → ℂ → Prop) :
    IsRotationInvariant (S \ {p | P (g.scaledLogNorm p.1) p.2}) := by
  intro p hp
  refine ⟨(hS p hp.1).1, fun u => ⟨(hS p hp.1).2 u, ?_⟩⟩
  have e : g.scaledLogNorm ((u : ℂ) * p.1) = g.scaledLogNorm p.1 := by
    unfold GluingData.scaledLogNorm logNorm; rw [norm_mul, Circle.norm_coe, one_mul]
  intro h; apply hp.2; show P (g.scaledLogNorm p.1) p.2
  have h' : P (g.scaledLogNorm ((u : ℂ) * p.1)) p.2 := h
  rwa [e] at h'

lemma foldRegions_excision_conditions (H : FoldTransferHypotheses g) (i : Fin 4) : foldZeroLoci g i ⊆ foldRegions g i ∧ IsRotationInvariant (foldRegions g i) ∧
    IsRotationInvariant (foldRegions g i \ foldZeroLoci g i) ∧ HasFiniteHomology ↥(foldRegions g i \ foldZeroLoci g i) ∧ IsOpen (foldRegions g i) := by
  refine ⟨foldZeroLoci_subset_foldRegions i, ?_⟩
  fin_cases i
  · show IsRotationInvariant (g.neckRegion .verticalDeck) ∧ IsRotationInvariant (g.neckRegion .verticalDeck \ (g.neckRegion .verticalDeck ∩ {p | g.scaledLogNorm p.1 = 0})) ∧
      HasFiniteHomology ↥(g.neckRegion .verticalDeck \ (g.neckRegion .verticalDeck ∩ {p | g.scaledLogNorm p.1 = 0})) ∧ IsOpen (g.neckRegion .verticalDeck)
    rw [sdiff_self_inter]
    exact ⟨(H.forall_face_nonFold _).1.1, isRotationInvariant_diff_setOf (H.forall_face_nonFold _).1.1 (fun ρ _ => ρ = 0), (H.forall_face_nonFold _).1.2.2.2, (H.forall_face_nonFold _).1.2.1⟩
  · show IsRotationInvariant (g.neckRegion .verticalInv) ∧ IsRotationInvariant (g.neckRegion .verticalInv \ (g.neckRegion .verticalInv ∩ {p | g.scaledLogNorm p.1 = 0})) ∧
      HasFiniteHomology ↥(g.neckRegion .verticalInv \ (g.neckRegion .verticalInv ∩ {p | g.scaledLogNorm p.1 = 0})) ∧ IsOpen (g.neckRegion .verticalInv)
    rw [sdiff_self_inter]
    exact ⟨(H.forall_face_nonFold _).1.1, isRotationInvariant_diff_setOf (H.forall_face_nonFold _).1.1 (fun ρ _ => ρ = 0), (H.forall_face_nonFold _).1.2.2.2, (H.forall_face_nonFold _).1.2.1⟩
  · show IsRotationInvariant (g.neckRegion .horizontalNeg) ∧ IsRotationInvariant (g.neckRegion .horizontalNeg \ (g.neckRegion .horizontalNeg ∩ {p | g.scaledLogNorm p.1 = 0})) ∧
      HasFiniteHomology ↥(g.neckRegion .horizontalNeg \ (g.neckRegion .horizontalNeg ∩ {p | g.scaledLogNorm p.1 = 0})) ∧ IsOpen (g.neckRegion .horizontalNeg)
    rw [sdiff_self_inter]
    exact ⟨(H.forall_face_nonFold _).1.1, isRotationInvariant_diff_setOf (H.forall_face_nonFold _).1.1 (fun ρ _ => ρ = 0), (H.forall_face_nonFold _).1.2.2.2, (H.forall_face_nonFold _).1.2.1⟩
  · show IsRotationInvariant (g.torusEndNeighborhood .horizontalDeck 0) ∧ IsRotationInvariant (g.torusEndNeighborhood .horizontalDeck 0 \ (g.torusEndNeighborhood .horizontalDeck 0 ∩
      {p | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset .horizontalDeck 0 p.2 = 0})) ∧ HasFiniteHomology ↥(g.torusEndNeighborhood .horizontalDeck 0 \ (g.torusEndNeighborhood .horizontalDeck 0 ∩
      {p | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset .horizontalDeck 0 p.2 = 0})) ∧ IsOpen (g.torusEndNeighborhood .horizontalDeck 0)
    rw [sdiff_self_inter]
    exact ⟨((H.forall_face_nonFold _).2 0 rfl).1, isRotationInvariant_diff_setOf ((H.forall_face_nonFold _).2 0 rfl).1 (fun ρ w => ρ = 0 ∧ g.neighborOffset .horizontalDeck 0 w = 0),
      ((H.forall_face_nonFold _).2 0 rfl).2.2.2, ((H.forall_face_nonFold _).2 0 rfl).2.1⟩

lemma injOn_trueLabelFaceChart_foldRegions {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (H : FoldTransferHypotheses g)
    (M : QuotientModel g C X) (i : Fin 4) : InjOn (trueLabelFaceChart M (foldFaces i)) (foldRegions g i) := by
  intro p hp p' hp' he
  fin_cases i
  · exact eq_of_pieceMap_eq_of_mem_neckRegion H M (by simp [IsSecondFoldFace]) hp hp' he
  · exact eq_of_pieceMap_eq_of_mem_neckRegion H M (by simp [IsSecondFoldFace]) hp hp' he
  · exact eq_of_pieceMap_eq_of_mem_neckRegion H M (by simp [IsSecondFoldFace]) hp hp' he
  · exact eq_of_pieceMap_eq_of_mem_torusEnd H M hp hp' he

theorem transfers_middleImageOffFoldAxis_foldCutoffPosImage {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (H : FoldTransferHypotheses g)
    (M : QuotientModel g C X) (hP : RotationInvariantExcision) : TransfersFiniteHomologyAndRankSum M.middleImageOffFoldAxis M.foldCutoffPosImage := by
  have c1 : ∀ i : Fin 4, foldZeroLoci g i ⊆ foldRegions g i ∧ IsRotationInvariant (foldRegions g i) ∧ IsRotationInvariant (foldRegions g i \ foldZeroLoci g i) ∧
      trueLabelFaceChart M (foldFaces i) '' foldRegions g i ⊆ M.middleImageOffFoldAxis ∧
      Topology.IsOpenEmbedding (fun p : ↥(foldRegions g i) => trueLabelFaceChart M (foldFaces i) p.1) := fun i => by
    obtain ⟨a, b, c, -, e⟩ := foldRegions_excision_conditions H i
    have hd : foldRegions g i ⊆ g.normalizedTubeDomain (foldFaces i) := fun p hp => (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties (mem_tubeStrip_and_pos_of_mem_foldRegions H i hp).1).1
    refine ⟨a, b, c, image_foldRegions_subset_middleImageOffFoldAxis H M i, isOpenEmbedding_restrict_trueLabelFaceChart H M e hd
      (fun p hp => (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties (mem_tubeStrip_and_pos_of_mem_foldRegions H i hp).1).2) (injOn_trueLabelFaceChart_foldRegions H M i)⟩
  have step1 := (hP.2 X M.middleImageOffFoldAxis (M.foldCutoffPosImage ∪ trueLabelFaceChart M .horizontalDeck '' g.neckRegion .horizontalDeck) (Fin 4) (fun i => trueLabelFaceChart M (foldFaces i))
    (foldRegions g) (foldZeroLoci g) (isOpen_middleImageOffFoldAxis H M) (isOpen_foldCutoffPosImage_union_image_neckRegion H M) (foldCutoffPosImage_union_image_neckRegion_eq_diff H M) c1 (disjoint_image_foldRegions H M)).1
    (fun i => (foldRegions_excision_conditions H i).2.2.2.1)
  have c2 : ∀ _i : Unit, horizontalDeckNeckZeroLocus g ⊆ g.neckRegion .horizontalDeck ∧ IsRotationInvariant (g.neckRegion .horizontalDeck) ∧
      IsRotationInvariant (g.neckRegion .horizontalDeck \ horizontalDeckNeckZeroLocus g) ∧ trueLabelFaceChart M .horizontalDeck '' g.neckRegion .horizontalDeck ⊆ M.foldCutoffPosImage ∪ trueLabelFaceChart M .horizontalDeck '' g.neckRegion .horizontalDeck ∧
      Topology.IsOpenEmbedding (fun p : ↥(g.neckRegion .horizontalDeck) => trueLabelFaceChart M .horizontalDeck p.1) := fun _ => by
    refine ⟨inter_subset_left, (H.forall_face_nonFold _).1.1, ?_, subset_union_right, ?_⟩
    · rw [horizontalDeckNeckZeroLocus, sdiff_self_inter]; exact isRotationInvariant_diff_setOf (H.forall_face_nonFold _).1.1 (fun ρ _ => ρ = 0)
    · exact isOpenEmbedding_restrict_trueLabelFaceChart H M (H.forall_face_nonFold _).1.2.1 (fun p hp => hp.1) (fun p hp => (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).2)
        (fun p hp p' hp' he => eq_of_pieceMap_eq_of_mem_neckRegion H M (by simp [IsSecondFoldFace]) hp hp' he)
  have step2 := (hP.2 X (M.foldCutoffPosImage ∪ trueLabelFaceChart M .horizontalDeck '' g.neckRegion .horizontalDeck) M.foldCutoffPosImage Unit (fun _ => trueLabelFaceChart M .horizontalDeck)
    (fun _ => g.neckRegion .horizontalDeck) (fun _ => horizontalDeckNeckZeroLocus g) (isOpen_foldCutoffPosImage_union_image_neckRegion H M) (isOpen_foldCutoffPosImage H M) (foldCutoffPosImage_eq_diff_image_horizontalDeckNeckZeroLocus H M) c2
    (fun i j h => absurd (Subsingleton.elim i j) h)).1
    (fun _ => by rw [horizontalDeckNeckZeroLocus, sdiff_self_inter]; exact (H.forall_face_nonFold _).1.2.2.2)
  intro hF
  obtain ⟨f1, g1⟩ := step1 hF
  obtain ⟨f2, g2⟩ := step2 f1
  exact ⟨f2, fun c hc => g1 c (g2 c hc)⟩

end FoldTransfer

open FoldTransfer FaceFold in
theorem transferToFoldCutoffPosImage [Fact RotationInvariantExcision] [Fact AdmissibleRelClassDescription] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact NeckFiniteHomology] :
    TransferToFoldCutoffPosImage := by
  intro g hg C X _ _ _ M
  have hS : g.NormalizedTubeChartProperties := (Fact.out : TubeStripPropertiesHold) g hg
  have hF : FoldingMapsAreInvolutions := Fact.out
  have h23 : HorizontalDeckFoldRelProperties := Fact.out
  have H : FoldTransferHypotheses g :=
    { isAdmissible := hg
      normalizedTubeChartProperties := hS
      middleDomainProperties := (Fact.out : MiddleDomainPropertiesHold) g hg
      tubeNeighborProperties := (Fact.out : NeighborPropertiesHold) g hg
      topologicalProperties := (Fact.out : TopologicalPropertiesHold) g hg
      relClassDescription := (Fact.out : AdmissibleRelClassDescription) g hg
      pairGluing_isFoldingInvolution := (Fact.out : PairGluingIsFolding) g hg
      foldGluing_isFoldingInvolution := (Fact.out : FoldGluingIsFolding) g hg
      horizontalGluingMap_isStripGluingMap := ((Fact.out : GluingMapsAreStripGluingMaps) g hg).1
      verticalGluingMap_isStripGluingMap := ((Fact.out : GluingMapsAreStripGluingMaps) g hg).2
      exists_good_foldChart_of_face := by
        rintro D (rfl | rfl | rfl | rfl)
        · exact ⟨_, Or.inl ⟨rfl, rfl⟩, isStripFoldRel_of_isFaceFold hS hg hF h23 (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨_, Or.inr (Or.inl ⟨rfl, rfl⟩), isStripFoldRel_of_isFaceFold hS hg hF h23 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
            isStripFoldRel_of_isFaceFold hS hg hF h23 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
            isStripFoldRel_of_isFaceFold hS hg hF h23 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
      forall_face_nonFold := (Fact.out : NeckFiniteHomology) g hg }
  exact transfers_middleImageOffFoldAxis_foldCutoffPosImage H M Fact.out

instance instFactTransferToFoldCutoffPosImage
    [Fact RotationInvariantExcision] [Fact AdmissibleRelClassDescription] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact NeckFiniteHomology] :
    Fact TransferToFoldCutoffPosImage := ⟨transferToFoldCutoffPosImage⟩

end MonopoleEquations.BubbleGluing
