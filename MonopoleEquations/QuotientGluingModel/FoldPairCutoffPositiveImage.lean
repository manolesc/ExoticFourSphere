import MonopoleEquations.QuotientGluingModel.SeparatingFace
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldCutoffExcision

section
variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def middlePieceTubeMap (M : QuotientModel g C X) (i : Bool × Bool) (p : ComplexTwoSpace) : X := M.pieceMap (.middle, i.2) (g.normalizedTubeChart (separatingFace i.1) p)
def neckLogNormZeroSlice (g : GluingData) (i : Bool × Bool) : Set ComplexTwoSpace := g.neckRegion (separatingFace i.1) ∩ {p | g.scaledLogNorm p.1 = 0}

variable (hS : g.NormalizedTubeChartProperties) (hNb : g.TubeNeighborProperties) (hMt : g.MiddleDomainProperties) (hC : g.RelClassDescription)
include hS hNb hMt hC

theorem exists_middlePieceTubeMap_eq_of_pairGluingCutoff_eq_zero (hF2 : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff) (hW1 : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
    (hW2 : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) (M : QuotientModel g C X) {a : LabeledPiece × ComplexTwoSpace} (hM : g.IsMiddlePoint a)
    (h1 : g.pairGluingCutoff a = 0) (h2 : 0 < g.foldCutoff a) (h3 : 0 < g.sectorCutoff a) :
    ∃ i p, p ∈ neckLogNormZeroSlice g i ∧ middlePieceTubeMap M i p = M.pieceMap a.1 a.2 := by
  obtain ⟨⟨l, b⟩, u⟩ := a
  obtain ⟨hl, hu⟩ := hM
  dsimp only at hl hu
  subst hl
  have key : ∀ c b' : Bool, ∀ p ∈ g.normalizedTubeDomain (separatingFace c), g.normalizedTubeChart (separatingFace c) p ∈ g.middleDomain → g.scaledLogNorm p.1 = 0 →
      0 < g.foldCutoff ((.middle, b'), g.normalizedTubeChart (separatingFace c) p) → 0 < g.sectorCutoff ((.middle, b'), g.normalizedTubeChart (separatingFace c) p) →
      p ∈ neckLogNormZeroSlice g (c, b') :=
    fun c b' p hp hu hl h2 h3 => ⟨mem_neckRegion_of_cutoffs_pos hS hNb hMt hC (separatingFace_isHorizontalOrVerticalInvDeckFace c) hp hu hl h2 h3, hl⟩
  rw [pairGluingCutoff_middle_eq] at h1
  have h4 : g.truncLogRadius .horizontal 1 u = 0 ∨ g.truncLogRadius .horizontalNegDeck 1 u = 0 ∨ g.truncLogRadius .verticalInvDeck 1 u = 0 ∨ g.truncLogRadius .vertical 1 u = 0 := by
    rcases min_choice (min (g.truncLogRadius .horizontal 1 u) (g.truncLogRadius .horizontalNegDeck 1 u)) (min (g.truncLogRadius .verticalInvDeck 1 u) (g.truncLogRadius .vertical 1 u))
      with h | h <;> rw [h] at h1
    · rcases min_choice (g.truncLogRadius .horizontal 1 u) (g.truncLogRadius .horizontalNegDeck 1 u) with h' | h' <;> rw [h'] at h1 <;> simp [h1]
    · rcases min_choice (g.truncLogRadius .verticalInvDeck 1 u) (g.truncLogRadius .vertical 1 u) with h' | h' <;> rw [h'] at h1 <;> simp [h1]
  have hMa : g.IsMiddlePoint ((.middle, b), u) := ⟨rfl, hu⟩
  rcases h4 with h | h | h | h
  · obtain ⟨p, hp, rfl, hl⟩ := exists_scaledLogNorm_eq_zero_of_truncLogRadius_eq_zero hS h
    exact ⟨(true, b), p, key true b p hp hu hl h2 h3, rfl⟩
  · obtain ⟨p, hp, hpe, hl⟩ := exists_scaledLogNorm_eq_zero_of_truncLogRadius_eq_zero hS h
    have hpS : p ∈ g.tubeStrip .horizontalNegDeck 1 := mem_tubeStrip_of_mem_middleDomain hMt hp (hpe ▸ hu) (by rw [hl]; norm_num)
    obtain ⟨q, hq, hqp⟩ := hW1.1.2.2 hpS
    have hlq : g.scaledLogNorm q.1 = 0 := by have := (hW1.2 q hq).1; rw [hqp, hl] at this; linarith
    have hq' := mem_middleDomain_of_mem_tubeStrip hMt hq
    have hG : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) ((.middle, !b), g.normalizedTubeChart .horizontal q) ((.middle, b), u) :=
      ⟨rfl, rfl, by cases b <;> rfl, hq'.2, hu, q, hq'.1, p, hp, rfl, hpe,
        by rw [hlq]; norm_num, hqp.symm⟩
    have hR1 : g.RelAfterWalls ((.middle, b), u) ((.middle, !b), g.normalizedTubeChart .horizontal q) := (hC.relAfterWalls_iff _ _).2 (Or.inr (Or.inr (Or.inl hG)))
    have hR1' : g.RelAfterWalls ((.middle, !b), g.normalizedTubeChart .horizontal q) ((.middle, b), u) := (hC.relAfterWalls_iff _ _).2 (Or.inr (Or.inl (Or.inl hG)))
    have h2c := hF2.height_eq_of_rel _ _ hR1
    have h3c := (hC.cutoffs_eq_of_relAfterFolds _ _ hMa (Or.inl hR1)).2.2
    have hMc : g.IsMiddlePoint ((.middle, !b), g.normalizedTubeChart .horizontal q) := ⟨rfl, hq'.2⟩
    refine ⟨(true, !b), q, key true (!b) q hq'.1 hq'.2 hlq (h2c ▸ h2) (h3c ▸ h3), ?_⟩
    exact (M.isQuotientPresentation.eq_iff_rel _ _ _ (mem_pieceDomain_of_isMiddlePoint hMc) _ (mem_pieceDomain_of_isMiddlePoint hMa)).2 (Or.inl (Or.inl hR1'))
  · obtain ⟨p, hp, rfl, hl⟩ := exists_scaledLogNorm_eq_zero_of_truncLogRadius_eq_zero hS h
    exact ⟨(false, b), p, key false b p hp hu hl h2 h3, rfl⟩
  · obtain ⟨p, hp, hpe, hl⟩ := exists_scaledLogNorm_eq_zero_of_truncLogRadius_eq_zero hS h
    have hpS : p ∈ g.tubeStrip .vertical 1 := mem_tubeStrip_of_mem_middleDomain hMt hp (hpe ▸ hu) (by rw [hl]; norm_num)
    obtain ⟨q, hq, hqp⟩ := hW2.1.2.2 hpS
    have hlq : g.scaledLogNorm q.1 = 0 := by have := (hW2.2 q hq).1; rw [hqp, hl] at this; linarith
    have hq' := mem_middleDomain_of_mem_tubeStrip hMt hq
    have hG : g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) ((.middle, b), g.normalizedTubeChart .verticalInvDeck q) ((.middle, b), u) :=
      ⟨rfl, rfl, by cases b <;> rfl, hq'.2, hu, q, hq'.1, p, hp, rfl, hpe,
        by rw [hlq]; norm_num, hqp.symm⟩
    have hR1 : g.RelAfterWalls ((.middle, b), u) ((.middle, b), g.normalizedTubeChart .verticalInvDeck q) := (hC.relAfterWalls_iff _ _).2 (Or.inr (Or.inr (Or.inr hG)))
    have hR1' : g.RelAfterWalls ((.middle, b), g.normalizedTubeChart .verticalInvDeck q) ((.middle, b), u) := (hC.relAfterWalls_iff _ _).2 (Or.inr (Or.inl (Or.inr hG)))
    have h2c := hF2.height_eq_of_rel _ _ hR1
    have h3c := (hC.cutoffs_eq_of_relAfterFolds _ _ hMa (Or.inl hR1)).2.2
    have hMc : g.IsMiddlePoint ((.middle, b), g.normalizedTubeChart .verticalInvDeck q) := ⟨rfl, hq'.2⟩
    refine ⟨(false, b), q, key false b q hq'.1 hq'.2 hlq (h2c ▸ h2) (h3c ▸ h3), ?_⟩
    exact (M.isQuotientPresentation.eq_iff_rel _ _ _ (mem_pieceDomain_of_isMiddlePoint hMc) _ (mem_pieceDomain_of_isMiddlePoint hMa)).2 (Or.inl (Or.inl hR1'))

theorem foldPairCutoffPosImage_eq_diff (hN : ∀ D, g.neckRegion D ⊆ g.tubeStrip D 1) (hF1 : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff)
    (hF2 : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff) (hW1 : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
    (hW2 : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) (M : QuotientModel g C X) :
    M.foldPairCutoffPosImage = M.foldCutoffPosImage \ ⋃ i, middlePieceTubeMap M i '' neckLogNormZeroSlice g i := by
  ext x
  simp only [QuotientModel.foldPairCutoffPosImage, QuotientModel.foldCutoffPosImage, QuotientModel.middleImageOf, mem_sdiff, mem_ofPred_eq, mem_iUnion, mem_image,
    not_exists, not_and]
  constructor
  · rintro ⟨a, hM, h3, ⟨h2, h1⟩, rfl⟩
    refine ⟨⟨a, hM, h3, h2, rfl⟩, fun i p hpZ hpe => ?_⟩
    obtain ⟨hpN, hpl⟩ := hpZ
    obtain ⟨hMa', -, h2'⟩ := isMiddlePoint_and_cutoffs_pos_of_mem_neckRegion hS hNb hMt hC (hN _) (separatingFace_isHorizontalOrVerticalInvDeckFace i.1) hpN i.2
    have hz := pairGluingCutoff_normalizedTubeChart_eq_zero hS hNb (separatingFace_isHorizontalOrVerticalInvDeckFace i.1) hpN.1 (fun j => (mem_neckRegion_iff.1 hpN).2.2 j |>.1) hpl i.2
    rcases eq_or_pairGluingSymm_of_pieceMap_eq hC M hMa' hM hpe h2' h2 with h | h
    · rw [← h, hz] at h1; exact lt_irrefl _ h1
    · have := (hF1.mem_height_of_fold _ _ h).2.2.2; rw [hz] at this; linarith
  · rintro ⟨⟨a, hM, h3, h2, rfl⟩, hno⟩
    rcases lt_trichotomy 0 (g.pairGluingCutoff a) with hpos | hz | hneg
    · exact ⟨a, hM, h3, ⟨h2, hpos⟩, rfl⟩
    · exfalso
      obtain ⟨i, p, hp, he⟩ := exists_middlePieceTubeMap_eq_of_pairGluingCutoff_eq_zero hS hNb hMt hC hF2 hW1 hW2 M hM hz.symm h2 h3
      exact hno i p hp he
    · obtain ⟨a', b, ⟨-, rfl⟩, hΦ⟩ := hF1.exists_fold_of_height_lt_one a.1 a.2 (mem_pieceDomain_of_isMiddlePoint hM) (by linarith)
      have hb := (isMiddlePoint_of_pairGluingSymm hΦ).2
      have hR1 : g.RelAfterWalls a b := (hC.relAfterWalls_iff a b).2 (Or.inr hΦ)
      have hR1' : g.RelAfterWalls b a := (hC.relAfterWalls_iff b a).2 (Or.inr (Or.symm hΦ))
      have hb1 : g.pairGluingCutoff b = -g.pairGluingCutoff a := (hF1.mem_height_of_fold _ _ hΦ).2.2.2
      refine ⟨b, hb, ?_, ⟨?_, ?_⟩, ?_⟩
      · rw [← (hC.cutoffs_eq_of_relAfterFolds a b hM (Or.inl hR1)).2.2]; exact h3
      · rw [← hF2.height_eq_of_rel a b hR1]; exact h2
      · rw [hb1]; linarith
      · exact (M.isQuotientPresentation.eq_iff_rel _ _ _ (mem_pieceDomain_of_isMiddlePoint hb) _ (mem_pieceDomain_of_isMiddlePoint hM)).2 (Or.inl (Or.inl hR1'))

end
end MonopoleEquations.FoldCutoffExcision
