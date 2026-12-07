import MonopoleEquations.QuotientGluingModel.TorusEndOpenEmbedding
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section

namespace MonopoleEquations.TorusEndBoxes
open MonopoleEquations.BubbleGluing
variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma middleImageOffFoldAxis_eq_middleImage_diff (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties)
    (hC : g.RelClassDescription) (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap) (hV : g.IsStripGluingMap .verticalDeck .verticalDeck verticalFoldingMap)
    (h23 : BubbleGluing.HorizontalDeckFoldRelProperties) (M : QuotientModel g C X) (hsub : ∀ i, g.torusEndNeighborhood (boxFace i) (boxIndex i) ⊆ g.tubeStrip (boxFace i) 1) :
    M.middleImageOffFoldAxis = M.middleImage \ ⋃ i, (fun p => M.pieceMap (.middle, true) (g.normalizedTubeChart (boxFace i) p)) '' removedCircles g i := by
  ext x
  constructor
  · rintro ⟨a, haM, h3, hc, rfl⟩
    refine ⟨⟨a, haM, h3, trivial, rfl⟩, fun hx => hc ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp, hpe⟩ := hi
    have hbM : g.IsMiddlePoint ((.middle, true), g.normalizedTubeChart (boxFace i) p) := ⟨rfl, (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM (hsub i hp.1)).2⟩
    have hR := (pieceMap_eq_iff_relAfterSectors M hbM haM).mp hpe
    obtain ⟨h1, h2, -⟩ := hC.cutoffs_eq_of_relAfterFolds _ _ hbM ((hC.relAfterSectors_iff_relAfterFolds _ _ hbM haM).mp hR)
    have h1' : |g.horizontalMinLogRadius a.2| = 0 := by
      rw [← h1]; show |g.horizontalMinLogRadius (g.normalizedTubeChart (boxFace i) p)| = 0; rw [horizontalMinLogRadius_eq_zero_of_mem_removedCircles hS hN i hp]; simp
    have h2' : |g.foldCutoff a| = 0 := by
      rw [← h2, foldCutoff_eq_zero_of_mem_removedCircles hS hM hN i (hsub i) hp]; simp
    exact ⟨abs_eq_zero.mp h1', abs_eq_zero.mp h2'⟩
  · rintro ⟨⟨a, haM, h3, -, rfl⟩, hnot⟩
    refine ⟨a, haM, h3, fun ⟨hw, h2⟩ => hnot ?_, rfl⟩
    obtain ⟨a₁, q, hq, hM1, he, hl, h2eq, hR⟩ := exists_horizontal_relAfterFolds_of_minLogRadius_eq_zero hS hM hN hC hW haM.1 haM.2 hw
    obtain ⟨i, p, hp, hpe⟩ := exists_mem_removedCircles_of_foldCutoff_eq_zero hS hM hN hq hl hM1 he (by rw [h2eq, h2])
    have ha₁M : g.IsMiddlePoint a₁ := ⟨hM1, by rw [he]; exact (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq).2⟩
    have e1 : M.pieceMap a₁.1 a₁.2 = M.pieceMap a.1 a.2 := (pieceMap_eq_iff_relAfterSectors M ha₁M haM).mpr (Or.inl hR)
    have hpM := (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM (hsub i hp.1)).2
    refine mem_iUnion.mpr ⟨i, ?_⟩
    cases hlab : a₁.1.2
    · obtain ⟨p', hp', hphi⟩ := exists_foldGluing_of_mem_removedCircles hg hP hM hV h23 i (hsub i) hp
      have hp'M := (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM (hsub i hp'.1)).2
      have hR2 : g.RelAfterSectors ((.middle, false), g.normalizedTubeChart (boxFace i) p) ((.middle, true), g.normalizedTubeChart (boxFace i) p') :=
        Or.inl (Or.inr ⟨_, _, (hC.relAfterWalls_iff _ _).mpr (Or.inl ⟨hpM, rfl⟩),
          hphi, (hC.relAfterWalls_iff _ _).mpr (Or.inl ⟨hp'M, rfl⟩)⟩)
      have e2 := (pieceMap_eq_iff_relAfterSectors M ⟨rfl, hpM⟩ ⟨rfl, hp'M⟩).mpr hR2
      have ha1 : a₁ = ((.middle, false), g.normalizedTubeChart (boxFace i) p) :=
        Prod.ext (Prod.ext hM1 hlab) (he.trans hpe.symm)
      refine ⟨p', hp', ?_⟩
      show M.pieceMap (.middle, true) (g.normalizedTubeChart (boxFace i) p') = M.pieceMap a.1 a.2
      rw [← e1, ha1]; exact e2.symm
    · have ha1 : a₁ = ((.middle, true), g.normalizedTubeChart (boxFace i) p) :=
        Prod.ext (Prod.ext hM1 hlab) (he.trans hpe.symm)
      refine ⟨p, hp, ?_⟩
      show M.pieceMap (.middle, true) (g.normalizedTubeChart (boxFace i) p) = M.pieceMap a.1 a.2
      rw [← e1, ha1]

end MonopoleEquations.TorusEndBoxes

namespace MonopoleEquations.BubbleGluing

theorem transferOuterImageToRestricted [Fact FourManifoldQuotient.RotationInvariantExcision] [Fact NeckFiniteHomology] [Fact AdmissibleRelClassDescription] [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold]
    [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TopologicalPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] : TransferOuterImageToRestricted := by
  intro g hg C X _ _ _ M
  have hS := (Fact.out : TubeStripPropertiesHold) g hg
  have hM := (Fact.out : MiddleDomainPropertiesHold) g hg
  have hN := (Fact.out : NeighborPropertiesHold) g hg
  have hT := (Fact.out : TopologicalPropertiesHold) g hg
  have hP := (Fact.out : ParameterBoundsHold) g hg
  have hC := (Fact.out : AdmissibleRelClassDescription) g hg
  have hNk := (Fact.out : NeckFiniteHomology) g hg
  have hF := (Fact.out : FoldingMapsAreInvolutions) g hg
  have hG : ∀ D W, TorusEndBoxes.IsTubeFold g D W → TorusEndBoxes.IsInvolutiveStripFold g D W := fun D W h =>
    TorusEndBoxes.isInvolutiveStripFold_of_isTubeFold hS hg (Fact.out : FoldingMapsAreInvolutions) (Fact.out : HorizontalDeckFoldRelProperties) h
  have hOU : IsOpen g.middleDomain := hT.isOpen_pieceDomain (.middle, true)
  have hsub : ∀ i, g.torusEndNeighborhood (TorusEndBoxes.boxFace i) (TorusEndBoxes.boxIndex i) ⊆ g.tubeStrip (TorusEndBoxes.boxFace i) 1 :=
    fun i => ((hNk (TorusEndBoxes.boxFace i)).2 (TorusEndBoxes.boxIndex i) (TorusEndBoxes.isTorusEnd_boxFace_boxIndex i)).2.2.1
  have hPl := (Fact.out : FourManifoldQuotient.RotationInvariantExcision).2 X M.middleImage M.middleImageOffFoldAxis Bool
    (fun i p => M.pieceMap (.middle, true) (g.normalizedTubeChart (TorusEndBoxes.boxFace i) p))
    (fun i => g.torusEndNeighborhood (TorusEndBoxes.boxFace i) (TorusEndBoxes.boxIndex i)) (TorusEndBoxes.removedCircles g)
    (TorusEndBoxes.isOpen_middleImage hOU hC M) (TorusEndBoxes.isOpen_middleImageOffFoldAxis hT hOU hC M)
    (TorusEndBoxes.middleImageOffFoldAxis_eq_middleImage_diff hg hP hS hM hN hC ((Fact.out : GluingMapsAreStripGluingMaps) g hg).1 hF.1 (Fact.out : HorizontalDeckFoldRelProperties) M hsub)
    ?cond ?disj
  · refine hPl.1 fun i => ?_
    have hFin := ((hNk (TorusEndBoxes.boxFace i)).2 (TorusEndBoxes.boxIndex i) (TorusEndBoxes.isTorusEnd_boxFace_boxIndex i)).2.2.2
    have e : g.torusEndNeighborhood (TorusEndBoxes.boxFace i) (TorusEndBoxes.boxIndex i) \ TorusEndBoxes.removedCircles g i =
        g.torusEndNeighborhood (TorusEndBoxes.boxFace i) (TorusEndBoxes.boxIndex i) \
          {p | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset (TorusEndBoxes.boxFace i) (TorusEndBoxes.boxIndex i) p.2 = 0} := by
      ext p
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h1, h⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.2⟩⟩
    show HasFiniteHomology ↥(g.torusEndNeighborhood (TorusEndBoxes.boxFace i) (TorusEndBoxes.boxIndex i) \ TorusEndBoxes.removedCircles g i)
    rw [e]; exact hFin
  case cond =>
    intro i
    obtain ⟨hRot, hO, -, -⟩ := (hNk (TorusEndBoxes.boxFace i)).2 (TorusEndBoxes.boxIndex i) (TorusEndBoxes.isTorusEnd_boxFace_boxIndex i)
    refine ⟨fun p hp => hp.1, hRot, ?_, ?_, TorusEndBoxes.isOpenEmbedding_pieceMap_torusEndNeighborhood hS hM hN hC hG M i (hsub i) hO⟩
    · rintro p ⟨hpS, hpZ⟩
      obtain ⟨h0, hrot⟩ := hRot p hpS
      refine ⟨h0, fun u => ⟨hrot u, fun hZ => hpZ ⟨hpS, ?_, hZ.2.2⟩⟩⟩
      have := hZ.2.1
      simp only at this
      rwa [TorusEndBoxes.scaledLogNorm_circle_mul] at this
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨((.middle, true), g.normalizedTubeChart (TorusEndBoxes.boxFace i) p),
        ⟨rfl, (TorusEndBoxes.mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM (hsub i hp)).2⟩,
        TorusEndBoxes.sectorCutoff_pos_of_mem_torusEndNeighborhood hS hC i (hsub i) hp true, trivial, rfl⟩
  case disj =>
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have h := TorusEndBoxes.normalizedTubeChart_eq_of_pieceMap_eq hS hM hN hC hG M (hsub i) (hsub j) hp hq he.symm
    cases i <;> cases j
    · exact hij rfl
    · exact TorusEndBoxes.false_of_normalizedTubeChart_eq_of_not_neighbor hN (D := .verticalDeck) (D' := .horizontalDeck) (by decide) (by decide) hp.1 hq.1 h
    · exact TorusEndBoxes.false_of_normalizedTubeChart_eq_of_not_neighbor hN (D := .horizontalDeck) (D' := .verticalDeck) (by decide) (by decide) hp.1 hq.1 h
    · exact hij rfl

instance instFactGluingAcrossJunction
    [Fact FourManifoldQuotient.RotationInvariantExcision] [Fact NeckFiniteHomology] [Fact AdmissibleRelClassDescription] [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold]
    [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TopologicalPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] : Fact TransferOuterImageToRestricted :=
  ⟨transferOuterImageToRestricted⟩

end MonopoleEquations.BubbleGluing
