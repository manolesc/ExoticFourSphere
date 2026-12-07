import MonopoleEquations.QuotientGluingModel.FoldCutoffPositiveImage
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FoldTransfer
open FaceFold

variable {g : GluingData}

section
variable {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma isOpen_pieceMap_image (M : QuotientModel g C X) (i : LabeledPiece) {O : Set ComplexTwoSpace} (hO : IsOpen O) (hOU : O ⊆ g.pieceDomain i) :
    IsOpen (M.pieceMap i '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨Φ, hs, heq⟩ := M.isQuotientPresentation.isLocalDiffeomorphAt i u (hOU hu)
  have h1 : O ∩ Φ.source ∈ 𝓝 u := Filter.inter_mem (hO.mem_nhds hu) (Φ.open_source.mem_nhds hs)
  have h2 := Φ.toOpenPartialHomeomorph.image_mem_nhds hs h1
  have e1 : Φ.toOpenPartialHomeomorph '' (O ∩ Φ.source) ⊆ M.pieceMap i '' O := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv.1, heq hv.2⟩
  have e2 : Φ.toOpenPartialHomeomorph u = M.pieceMap i u := (heq hs).symm
  rw [← e2]; exact Filter.mem_of_superset h2 e1

lemma isOpen_trueLabelFaceChart_image (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {D : TubeFace} {W : Set ComplexTwoSpace} (hW : IsOpen W)
    (hWd : W ⊆ g.normalizedTubeDomain D) (hWM : ∀ p ∈ W, g.normalizedTubeChart D p ∈ g.middleDomain) : IsOpen (trueLabelFaceChart M D '' W) := by
  have : trueLabelFaceChart M D '' W = M.pieceMap (.middle, true) '' (g.normalizedTubeChart D '' W) := by rw [image_image]; rfl
  rw [this]
  exact isOpen_pieceMap_image M _ (H.normalizedTubeChartProperties.isOpen_image_normalizedTubeChart D W hW hWd) (by rintro _ ⟨p, hp, rfl⟩; exact hWM p hp)

lemma continuousAt_trueLabelFaceChart (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (hu : g.normalizedTubeChart D p ∈ g.middleDomain) : ContinuousAt (trueLabelFaceChart M D) p := by
  have h1 : ContinuousAt (g.normalizedTubeChart D) p := continuousAt_of_isSmoothLocalDiffeomorphAt (H.normalizedTubeChartProperties.isSmoothLocalDiffeomorphAt_normalizedTubeChart D p hp)
  have h2 : ContinuousAt (M.pieceMap (.middle, true)) (g.normalizedTubeChart D p) :=
    (M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, true) _ hu).contMDiffAt.continuousAt
  exact ContinuousAt.comp (f := g.normalizedTubeChart D) h2 h1

lemma isOpenEmbedding_restrict_trueLabelFaceChart (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {D : TubeFace} {S : Set ComplexTwoSpace} (hS : IsOpen S)
    (hSd : S ⊆ g.normalizedTubeDomain D) (hSmid : ∀ p ∈ S, g.normalizedTubeChart D p ∈ g.middleDomain) (hinj : InjOn (trueLabelFaceChart M D) S) :
    Topology.IsOpenEmbedding (fun p : ↥S => trueLabelFaceChart M D p.1) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuousOn_iff_continuous_restrict.1
      (fun p hp => (continuousAt_trueLabelFaceChart H M (hSd hp) (hSmid p hp)).continuousWithinAt)
  · intro a b h; exact Subtype.ext (hinj a.2 b.2 h)
  · intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    have : (fun p : ↥S => trueLabelFaceChart M D p.1) '' (Subtype.val ⁻¹' O') = trueLabelFaceChart M D '' (O' ∩ S) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, ⟨hp, p.2⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩; exact ⟨⟨p, hpS⟩, hp, rfl⟩
    rw [this]
    exact isOpen_trueLabelFaceChart_image H M (hO'.inter hS) (fun p hp => hSd hp.2) (fun p hp => hSmid p hp.2)

lemma middleImageOf_eq_iUnion (M : QuotientModel g C X) (Cn : LabeledPiece × ComplexTwoSpace → Prop) :
    M.middleImageOf Cn = ⋃ β : Bool, M.pieceMap (.middle, β) '' {u ∈ g.middleDomain | 0 < g.sectorCutoff ((.middle, β), u) ∧ Cn ((.middle, β), u)} := by
  ext x; constructor
  · rintro ⟨⟨⟨c, β⟩, u⟩, ⟨hc, hu⟩, h3, hCa, rfl⟩
    simp only at hc; subst hc
    exact mem_iUnion.2 ⟨β, u, ⟨hu, h3, hCa⟩, rfl⟩
  · intro hx; obtain ⟨β, u, ⟨hu, h3, hCa⟩, rfl⟩ := mem_iUnion.1 hx
    exact ⟨((.middle, β), u), ⟨rfl, hu⟩, h3, hCa, rfl⟩

lemma isOpen_middleImageOf (M : QuotientModel g C X) (Cn : LabeledPiece × ComplexTwoSpace → Prop)
    (hC : ∀ β, IsOpen {u ∈ g.middleDomain | 0 < g.sectorCutoff ((.middle, β), u) ∧ Cn ((.middle, β), u)}) :
    IsOpen (M.middleImageOf Cn) := by
  rw [middleImageOf_eq_iUnion]
  exact isOpen_iUnion fun β => isOpen_pieceMap_image M _ (hC β) (fun u hu => hu.1)

end

lemma continuousOn_truncLogRadius (H : FoldTransferHypotheses g) (D : TubeFace) : ContinuousOn (g.truncLogRadius D 1) g.middleDomain :=
  (H.topologicalProperties.continuousOn_truncLogRadius D 1 (by norm_num)).mono middleDomain_subset_setOfLogRadiusGe

lemma continuousOn_horizontalMinLogRadius (H : FoldTransferHypotheses g) : ContinuousOn g.horizontalMinLogRadius g.middleDomain := by
  unfold GluingData.horizontalMinLogRadius; exact continuousOn_min (continuousOn_truncLogRadius H _) (continuousOn_truncLogRadius H _)

lemma continuousOn_foldCutoff (H : FoldTransferHypotheses g) (β : Bool) : ContinuousOn (fun u => g.foldCutoff ((.middle, β), u)) g.middleDomain := by
  have : (fun u => g.foldCutoff ((.middle, β), u)) = fun u => min (min (g.truncLogRadius .verticalDeck 1 u) (g.truncLogRadius .verticalInv 1 u))
      (min (g.truncLogRadius .horizontalNeg 1 u) (g.truncLogRadius .horizontalDeck 1 u)) := by
    funext u; exact foldCutoff_of_middle rfl
  rw [this]
  exact continuousOn_min (continuousOn_min (continuousOn_truncLogRadius H _) (continuousOn_truncLogRadius H _)) (continuousOn_min (continuousOn_truncLogRadius H _) (continuousOn_truncLogRadius H _))

lemma isOpen_setOf_pos_and_not_both_zero {s : Set ComplexTwoSpace} (hs : IsOpen s) {f g h : ComplexTwoSpace → ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    IsOpen {u ∈ s | 0 < f u ∧ ¬ (g u = 0 ∧ h u = 0)} := by
  have e : {u ∈ s | 0 < f u ∧ ¬ (g u = 0 ∧ h u = 0)} =
      (s ∩ f ⁻¹' Ioi 0) ∩ ((s ∩ g ⁻¹' {0}ᶜ) ∪ (s ∩ h ⁻¹' {0}ᶜ)) := by
    ext u
    simp only [mem_sep_iff, mem_inter_iff, mem_union, mem_preimage, mem_Ioi, mem_compl_iff,
      mem_singleton_iff]
    tauto
  rw [e]
  exact (hf.isOpen_inter_preimage hs isOpen_Ioi).inter
    ((hg.isOpen_inter_preimage hs isOpen_compl_singleton).union
      (hh.isOpen_inter_preimage hs isOpen_compl_singleton))

lemma isOpen_setOf_pos_and_pos {s : Set ComplexTwoSpace} (hs : IsOpen s) {f h : ComplexTwoSpace → ℝ} (hf : ContinuousOn f s)
    (hh : ContinuousOn h s) : IsOpen {u ∈ s | 0 < f u ∧ 0 < h u} := by
  have e : {u ∈ s | 0 < f u ∧ 0 < h u} = (s ∩ f ⁻¹' Ioi 0) ∩ (s ∩ h ⁻¹' Ioi 0) := by
    ext u
    simp only [mem_sep_iff, mem_inter_iff, mem_preimage, mem_Ioi]
    tauto
  rw [e]
  exact (hf.isOpen_inter_preimage hs isOpen_Ioi).inter (hh.isOpen_inter_preimage hs isOpen_Ioi)

section
variable {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma isOpen_middleImageOffFoldAxis (H : FoldTransferHypotheses g) (M : QuotientModel g C X) : IsOpen M.middleImageOffFoldAxis :=
  isOpen_middleImageOf M _ fun β => isOpen_setOf_pos_and_not_both_zero (H.topologicalProperties.isOpen_pieceDomain (.middle, β)) (H.relClassDescription.continuousOn_sectorCutoff β) (continuousOn_horizontalMinLogRadius H) (continuousOn_foldCutoff H β)

lemma isOpen_foldCutoffPosImage (H : FoldTransferHypotheses g) (M : QuotientModel g C X) : IsOpen M.foldCutoffPosImage :=
  isOpen_middleImageOf M _ fun β => isOpen_setOf_pos_and_pos (H.topologicalProperties.isOpen_pieceDomain (.middle, β)) (H.relClassDescription.continuousOn_sectorCutoff β) (continuousOn_foldCutoff H β)

lemma isOpen_foldCutoffPosImage_union_image_neckRegion (H : FoldTransferHypotheses g) (M : QuotientModel g C X) : IsOpen (M.foldCutoffPosImage ∪ trueLabelFaceChart M .horizontalDeck '' g.neckRegion .horizontalDeck) :=
  (isOpen_foldCutoffPosImage H M).union (isOpen_trueLabelFaceChart_image H M (H.forall_face_nonFold .horizontalDeck).1.2.1 (fun p hp => hp.1)
    (fun p hp => (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).2))

end

end FoldTransfer
end MonopoleEquations.BubbleGluing
