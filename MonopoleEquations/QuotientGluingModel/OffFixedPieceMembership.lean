import MonopoleEquations.QuotientGluingModel.HorizontalDeckInvolutionFixedPoints
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace InvolutionFixedPoints

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
variable [Fact EtalePreservedByFolding] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingRespectsRelAfterWalls] [Fact MiddleDomainPropertiesHold] [Fact FoldingMapsAreInvolutions]
  [Fact TubeStripPropertiesHold]

theorem not_relAfterSectors_of_verticalDeck_scaledLogNorm_eq_zero (hg : g.IsAdmissible) {u p : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (hp : p ∈ g.normalizedTubeDomain .verticalDeck)
    (he : g.normalizedTubeChart .verticalDeck p = u) (h0 : g.scaledLogNorm p.1 = 0) : ¬ g.RelAfterSectors ((.middle, true), u) ((.middle, false), u) := by
  intro h
  have hS := mem_tubeStrip_of_scaledLogNorm_lt_one hg hp (by rw [h0]; norm_num) (he ▸ hu)
  obtain ⟨⟨hbij, -⟩, -⟩ := ((Fact.out : FoldingMapsAreInvolutions) g hg)
  have hq := hbij.mapsTo hS
  obtain ⟨hqd, hqM⟩ := normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip hg hq
  have hb0 : g.FoldGluing ((.middle, true), u) ((.middle, false), g.normalizedTubeChart .verticalDeck (verticalFoldingMap p)) :=
    Or.inl ⟨rfl, rfl, rfl, hu, hqM, p, hp, _, hqd, he, rfl, by rw [h0]; norm_num, rfl⟩
  have hr : g.RelAfterWalls ((.middle, false), g.normalizedTubeChart .verticalDeck (verticalFoldingMap p)) ((.middle, false), u) := relAfterWalls_bnot_of_foldGluing_of_relAfterSectors hg true u _ h hb0
  rcases eq_or_verticalGluing_of_relAfterWalls_middle false hr with e | ⟨-, -, r, hr, r', hr', -, -, (⟨e1, -⟩ | ⟨e1, -⟩)⟩
  · exact neg_inv_conj_ne_self hS.1 (congrArg Prod.fst
      (((Fact.out : TubeStripPropertiesHold) g hg).injOn_normalizedTubeChart .verticalDeck hqd hp (e.trans he.symm)))
  · exact normalizedTubeChart_verticalDeck_ne_verticalInvDeck hg hqd hr e1.symm
  · exact normalizedTubeChart_verticalDeck_ne_verticalInvDeck hg hp hr (he.trans e1.symm)

theorem not_relAfterSectors_of_verticalInv_scaledLogNorm_eq_zero (hg : g.IsAdmissible) {u p : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (hp : p ∈ g.normalizedTubeDomain .verticalInv)
    (he : g.normalizedTubeChart .verticalInv p = u) (h0 : g.scaledLogNorm p.1 = 0) : ¬ g.RelAfterSectors ((.middle, true), u) ((.middle, false), u) := by
  intro h
  have hS := mem_tubeStrip_of_scaledLogNorm_lt_one hg hp (by rw [h0]; norm_num) (he ▸ hu)
  obtain ⟨-, ⟨hbij, -⟩, -⟩ := ((Fact.out : FoldingMapsAreInvolutions) g hg)
  have hq := hbij.mapsTo hS
  obtain ⟨hqd, hqM⟩ := normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip hg hq
  have hb0 : g.FoldGluing ((.middle, true), u) ((.middle, false), g.normalizedTubeChart .verticalInv (verticalFoldingMap p)) :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl, hu, hqM, p, hp, _, hqd, he, rfl, by rw [h0]; norm_num, rfl⟩)
  have hr : g.RelAfterWalls ((.middle, false), g.normalizedTubeChart .verticalInv (verticalFoldingMap p)) ((.middle, false), u) := relAfterWalls_bnot_of_foldGluing_of_relAfterSectors hg true u _ h hb0
  rcases eq_or_verticalGluing_of_relAfterWalls_middle false hr with e | ⟨-, -, r, hr, r', hr', -, -, (⟨-, e2⟩ | ⟨-, e2⟩)⟩
  · exact neg_inv_conj_ne_self hS.1 (congrArg Prod.fst
      (((Fact.out : TubeStripPropertiesHold) g hg).injOn_normalizedTubeChart .verticalInv hqd hp (e.trans he.symm)))
  · exact normalizedTubeChart_verticalInv_ne_vertical hg hp hr' (he.trans e2.symm)
  · exact normalizedTubeChart_verticalInv_ne_vertical hg hqd hr' e2.symm

variable [Fact ClosedPieceMapCompatible] [Fact FoldGluingIsFolding]

theorem mem_offFixedPiece_of_truncLogRadius_pos (hg : g.IsAdmissible) [ClosedFourManifold X] (M : QuotientModel g C X)
    {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) (h13 : 0 < g.truncLogRadius .horizontalNeg 1 u) (h23 : 0 < g.truncLogRadius .horizontalDeck 1 u) : u ∈ M.offFixedPiece := by
  by_cases hMt : u ∈ g.middleDomain
  · refine ⟨hu, fun hfix => ?_⟩
    have h := (involution_closedPieceMap_eq_iff_relAfterSectors M hMt).1 hfix
    have h2 := foldCutoff_eq_zero_of_relAfterSectors_middle_bnot hg true u h
    rw [GluingData.foldCutoff, if_pos rfl] at h2
    have n25 := truncLogRadius_nonneg hu .verticalDeck
    have n35 := truncLogRadius_nonneg hu .verticalInv
    by_cases z25 : g.truncLogRadius .verticalDeck 1 u = 0
    · obtain ⟨p, hp, he, h0⟩ := exists_scaledLogNorm_eq_zero_of_truncLogRadius_eq_zero z25
      exact not_relAfterSectors_of_verticalDeck_scaledLogNorm_eq_zero hg hMt hp he h0 h
    by_cases z35 : g.truncLogRadius .verticalInv 1 u = 0
    · obtain ⟨p, hp, he, h0⟩ := exists_scaledLogNorm_eq_zero_of_truncLogRadius_eq_zero z35
      exact not_relAfterSectors_of_verticalInv_scaledLogNorm_eq_zero hg hMt hp he h0 h
    have : 0 < min (min (g.truncLogRadius .verticalDeck 1 u) (g.truncLogRadius .verticalInv 1 u)) (min (g.truncLogRadius .horizontalNeg 1 u) (g.truncLogRadius .horizontalDeck 1 u)) :=
      lt_min (lt_min (lt_of_le_of_ne n25 (Ne.symm z25)) (lt_of_le_of_ne n35 (Ne.symm z35)))
        (lt_min h13 h23)
    simp only at h2
    linarith
  · have hn : ¬ ∀ i κ, g.InSector i u κ → 30 < g.scaledLogNormRadius κ := by
      intro hh
      refine hMt ⟨hu.1, fun D p hp e => ?_, hh⟩
      have := hu.2 D p hp e
      linarith
    push Not at hn
    obtain ⟨i, κ, hs, hκ⟩ := hn
    exact mem_offFixedPiece_of_inSector hg M hu hs (by linarith)

theorem mem_offFixedPiece_of_notMem_middlePieceAwayFromCorners (hg : g.IsAdmissible) [ClosedFourManifold X] (M : QuotientModel g C X)
    {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) (hPc : u ∉ g.middlePieceAwayFromCorners) : u ∈ M.offFixedPiece := by
  have hn : ¬ ∀ i κ, g.InSector i u κ → 35 ≤ g.scaledLogNormRadius κ := fun hh => hPc ⟨hu, hh⟩
  push Not at hn
  obtain ⟨i, κ, hs, hκ⟩ := hn
  exact mem_offFixedPiece_of_inSector hg M hu hs (by linarith)

theorem mem_offFixedPiece_iff_norm_ne_one (hg : g.IsAdmissible) [ClosedFourManifold X] (M : QuotientModel g C X)
    {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp1 : ‖p.1‖ = 1) (hPc : g.normalizedTubeChart .horizontalNeg p ∈ g.middlePieceAwayFromCorners) :
    (g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPiece ↔ ‖p.2‖ ≠ 1) := by
  have hMt : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain := ((Fact.out : ClosedPieceMapCompatible) g hg C X M).2.1 hPc
  have h0 : g.scaledLogNorm p.1 = 0 := scaledLogNorm_eq_zero_of_norm_eq_one hp1
  have hS := mem_tubeStrip_of_scaledLogNorm_lt_one hg hp (by rw [h0]; norm_num) hMt
  obtain ⟨-, -, ⟨hbij, -⟩, -⟩ := ((Fact.out : FoldingMapsAreInvolutions) g hg)
  have hq := hbij.mapsTo hS
  obtain ⟨hqd, hqM⟩ := normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip hg hq
  constructor
  · rintro ⟨-, hY⟩ hp2
    apply hY
    rw [involution_closedPieceMap_eq_iff_relAfterSectors M hMt]
    have hfp : horizontalNegFoldingMap p = p := Prod.ext (inv_conj_eq_self_of_norm_eq_one hp1) (inv_conj_eq_self_of_norm_eq_one hp2)
    apply relAfterSectors_of_foldGluing (a := ((.middle, true), g.normalizedTubeChart .horizontalNeg p)) (b := ((.middle, false), g.normalizedTubeChart .horizontalNeg p)) hMt hMt
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hMt, hMt, p, hp, p, hp, rfl, rfl,
      by rw [h0]; norm_num, hfp.symm⟩))
  · intro hp2
    refine ⟨hPc.1, fun hfix => ?_⟩
    have h := (involution_closedPieceMap_eq_iff_relAfterSectors M hMt).1 hfix
    have hb0 : g.FoldGluing ((.middle, true), g.normalizedTubeChart .horizontalNeg p) ((.middle, false), g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p)) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hMt, hqM, p, hp, _, hqd, rfl, rfl,
        by rw [h0]; norm_num, rfl⟩))
    have hr : g.RelAfterWalls ((.middle, false), g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p)) ((.middle, false), g.normalizedTubeChart .horizontalNeg p) :=
      relAfterWalls_bnot_of_foldGluing_of_relAfterSectors hg true _ _ h hb0
    rcases eq_or_verticalGluing_of_relAfterWalls_middle false hr with e | ⟨-, -, r, hr, r', hr', -, -, (⟨-, e2⟩ | ⟨-, e2⟩)⟩
    · have := congrArg Prod.snd (((Fact.out : TubeStripPropertiesHold) g hg).injOn_normalizedTubeChart .horizontalNeg hqd hp e)
      exact hp2 (norm_eq_one_of_inv_conj_eq_self hp.1 this)
    · exact normalizedTubeChart_horizontalNeg_ne_vertical hg hp hr' e2.symm
    · exact normalizedTubeChart_horizontalNeg_ne_vertical hg hqd hr' e2.symm

end InvolutionFixedPoints
end MonopoleEquations.BubbleGluing
