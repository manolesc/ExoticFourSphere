import MonopoleEquations.QuotientGluingModel.LogSectorCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace SectorCoordinateCover
variable {g : GluingData}

lemma heightUnit_pos (hP : g.CutoffProfileProperties) : 0 < g.heightUnit := by
  unfold GluingData.heightUnit; have := hP.depth_ge; positivity

lemma abs_scaledLogNorm_le (hr : 0 < g.heightUnit) {z : ℂ} (hz : z ≠ 0) :
    |g.scaledLogNorm z| ≤ 35 ↔ Real.exp (-(35 * g.heightUnit)) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (35 * g.heightUnit) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold GluingData.scaledLogNorm logNorm
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le, Real.le_log_iff_exp_le hn,
    Real.log_le_iff_le_exp hn]

lemma scaledLogNormRadius_le_iff (κ : ComplexTwoSpace) : g.scaledLogNormRadius κ ≤ 35 ↔ |g.scaledLogNorm κ.1| ≤ 35 ∧ |g.scaledLogNorm κ.2| ≤ 35 := by
  unfold GluingData.scaledLogNormRadius; rw [norm_prod_le_iff]; rfl

def cellCompactPart (g : GluingData) : Set ComplexTwoSpace := {κ | Real.exp (-(35 * g.heightUnit)) ≤ ‖κ.1‖ ∧ ‖κ.1‖ ≤ Real.exp (35 * g.heightUnit) ∧
  Real.exp (-(35 * g.heightUnit)) ≤ ‖κ.2‖ ∧ ‖κ.2‖ ≤ Real.exp (35 * g.heightUnit)}

lemma setOf_scaledLogNormRadius_le_eq_cellCompactPart (hr : 0 < g.heightUnit) : {κ : ComplexTwoSpace | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ g.scaledLogNormRadius κ ≤ 35} = cellCompactPart g := by
  ext κ
  constructor
  · rintro ⟨h1, h2, h⟩
    rw [scaledLogNormRadius_le_iff] at h
    obtain ⟨a, b⟩ := (abs_scaledLogNorm_le hr h1).1 h.1
    obtain ⟨c, d⟩ := (abs_scaledLogNorm_le hr h2).1 h.2
    exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩
    have h1 : κ.1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) a)
    have h2 : κ.2 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) c)
    refine ⟨h1, h2, ?_⟩
    rw [scaledLogNormRadius_le_iff]
    exact ⟨(abs_scaledLogNorm_le hr h1).2 ⟨a, b⟩, (abs_scaledLogNorm_le hr h2).2 ⟨c, d⟩⟩

lemma isCompact_cellCompactPart (g : GluingData) : IsCompact (cellCompactPart g) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : cellCompactPart g = ({κ : ComplexTwoSpace | Real.exp (-(35 * g.heightUnit)) ≤ ‖κ.1‖} ∩ {κ | ‖κ.1‖ ≤ Real.exp (35 * g.heightUnit)}) ∩
        ({κ | Real.exp (-(35 * g.heightUnit)) ≤ ‖κ.2‖} ∩ {κ | ‖κ.2‖ ≤ Real.exp (35 * g.heightUnit)}) := by
      ext κ; simp [cellCompactPart, and_assoc]
    rw [e]
    exact ((isClosed_le continuous_const continuous_fst.norm).inter
      (isClosed_le continuous_fst.norm continuous_const)).inter
      ((isClosed_le continuous_const continuous_snd.norm).inter
      (isClosed_le continuous_snd.norm continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : ComplexTwoSpace)) (r := Real.exp (35 * g.heightUnit))).subset ?_
    intro κ hκ
    rw [mem_closedBall, dist_zero_right, norm_prod_le_iff]
    exact ⟨hκ.2.1, hκ.2.2.2⟩

lemma isCompact_and_subset_endDomain (hr : 0 < g.heightUnit) : IsCompact {κ : ComplexTwoSpace | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ g.scaledLogNormRadius κ ≤ 35} ∧
    {κ : ComplexTwoSpace | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ g.scaledLogNormRadius κ ≤ 35} ⊆ g.endDomain := by
  refine ⟨by rw [setOf_scaledLogNormRadius_le_eq_cellCompactPart hr]; exact isCompact_cellCompactPart g, ?_⟩
  rintro κ ⟨h1, h2, h⟩
  exact ⟨h1, h2, by linarith⟩

lemma pieceDomain_of_ne_middle (j : LabeledPiece) (h : j.1 ≠ .middle) : g.pieceDomain j = g.endDomain := by
  obtain ⟨c, b⟩ := j; cases c <;> simp_all [GluingData.pieceDomain]

lemma compactPiece_of_ne_middle (j : LabeledPiece) (h : j.1 ≠ .middle) : g.compactPiece j = {κ : ComplexTwoSpace | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ g.scaledLogNormRadius κ ≤ 35} := by
  obtain ⟨c, b⟩ := j; cases c <;> simp_all [GluingData.compactPiece]

lemma pieceDomain_of_eq_middle {j : LabeledPiece} (h : j.1 = .middle) : g.pieceDomain j = g.middleDomain := by
  obtain ⟨c, b⟩ := j; cases c <;> simp_all [GluingData.pieceDomain]

lemma compactPiece_of_eq_middle {j : LabeledPiece} (h : j.1 = .middle) : g.compactPiece j = g.middlePieceAwayFromCorners := by
  obtain ⟨c, b⟩ := j; cases c <;> simp_all [GluingData.compactPiece]

lemma piece_eq_middle_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : b.1.1 = .middle := by
  rcases h with (h | h) | (h | h)
  exacts [h.2.1, h.2.1, h.1, h.1]

lemma piece_eq_middle_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : b.1.1 = .middle := by
  rcases h with h | h | h | h
  exacts [h.2.1, h.2.1, h.2.1, h.2.1]

def HasLargeSectorCoords (g : GluingData) (u : ComplexTwoSpace) : Prop := ∀ i κ, g.InSector i u κ → 35 ≤ g.scaledLogNormRadius κ

lemma sectorCutoff_nonneg_of_hasLargeSectorCoords {a : LabeledPiece × ComplexTwoSpace} (hM : a.1.1 = .middle) (hg : HasLargeSectorCoords g a.2) : 0 ≤ g.sectorCutoff a := by
  rw [GluingData.sectorCutoff, if_pos hM]
  split_ifs with hh
  · obtain ⟨i, hi⟩ := hh.choose_spec
    have := hg i _ hi
    exact le_min zero_le_one (div_nonneg (by linarith) (by norm_num))
  · exact zero_le_one

lemma hasLargeSectorCoords_of_sectorCutoff_nonneg (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties) {a : LabeledPiece × ComplexTwoSpace} (hM : a.1.1 = .middle)
    (h : 0 ≤ g.sectorCutoff a) : HasLargeSectorCoords g a.2 := by
  intro i κ hin
  rw [GluingData.sectorCutoff, if_pos hM] at h
  split_ifs at h with hh
  · obtain ⟨i0, hi0⟩ := hh.choose_spec
    rw [scaledLogNormRadius_eq_of_inSector hN hS hB hin hi0]
    have := (le_min_iff.1 h).2
    have h5 : (0 : ℝ) < 5 := by norm_num
    rcases div_nonneg_iff.1 this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · exact absurd ⟨κ, i, hin⟩ hh

lemma mem_setOfLogRadiusGe_zero_of_cutoffs_nonneg (hS : g.NormalizedTubeChartProperties) {a : LabeledPiece × ComplexTwoSpace} (hM : a.1.1 = .middle) (h1 : 0 ≤ g.pairGluingCutoff a)
    (h2 : 0 ≤ g.foldCutoff a) (hMp : a.2 ∈ genericLocus) : a.2 ∈ g.setOfLogRadiusGe 0 := by
  refine ⟨hMp, fun D p hp e => ?_⟩
  rw [GluingData.pairGluingCutoff, if_pos hM] at h1
  rw [GluingData.foldCutoff, if_pos hM] at h2
  have hr : 0 ≤ g.truncLogRadius D 1 a.2 := by
    simp only [le_min_iff] at h1 h2
    cases D <;> tauto
  rw [← e, hS.truncLogRadius_normalizedTubeChart D 1 p hp] at hr
  exact le_trans hr (min_le_left _ _)

section
variable (hT : g.TopologicalProperties) (hES : FourManifoldQuotient.EtalePreservedByFolding) (F1 : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff)
  (F2 : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff) (F3 : IsFoldingInvolution g.pieceDomain g.RelAfterFolds g.SectorGluingSymm g.sectorCutoff)
include hT hES F1 F2 F3

lemma isEtaleEquivalence_identityRel_and_relAfter : IsEtaleEquivalence g.pieceDomain (IdentityRel g.pieceDomain) ∧ IsEtaleEquivalence g.pieceDomain g.RelAfterWalls ∧ IsEtaleEquivalence g.pieceDomain g.RelAfterFolds ∧ IsEtaleEquivalence g.pieceDomain g.RelAfterSectors := by
  have e0 := hES.1 LabeledPiece g.pieceDomain hT.isOpen_pieceDomain
  have e1 := hES.2 LabeledPiece g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff e0 F1
  have e2 := hES.2 LabeledPiece g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff e1 F2
  have e3 := hES.2 LabeledPiece g.pieceDomain g.RelAfterFolds g.SectorGluingSymm g.sectorCutoff e2 F3
  exact ⟨e0, e1, e2, e3⟩

lemma exists_relAfterFolds_foldCutoff_nonneg (a : LabeledPiece × ComplexTwoSpace) (hM : a.1.1 = .middle) (ha : a.2 ∈ g.pieceDomain a.1) :
    ∃ b, g.RelAfterFolds a b ∧ b.1.1 = .middle ∧ 0 ≤ g.foldCutoff b := by
  obtain ⟨_, e1, e2, _⟩ := isEtaleEquivalence_identityRel_and_relAfter hT hES F1 F2 F3
  by_cases hh : 0 ≤ g.foldCutoff a
  · exact ⟨a, e2.refl_of_mem a.1 a.2 ha, hM, hh⟩
  obtain ⟨a', b, hra, hphi⟩ := F2.exists_fold_of_height_lt_one a.1 a.2 ha (by linarith)
  have hm := F2.mem_height_of_fold a' b hphi
  have hinv := F2.height_eq_of_rel _ _ hra
  refine ⟨b, Or.inr ⟨a', b, hra, hphi, e1.refl_of_mem b.1 b.2 hm.2.1⟩, piece_eq_middle_of_foldGluing hphi, ?_⟩
  rw [hm.2.2.2, ← hinv]; linarith

lemma exists_relAfterWalls_pairGluingCutoff_nonneg (a : LabeledPiece × ComplexTwoSpace) (hM : a.1.1 = .middle) (ha : a.2 ∈ g.pieceDomain a.1) :
    ∃ b, g.RelAfterWalls a b ∧ b.1.1 = .middle ∧ 0 ≤ g.pairGluingCutoff b := by
  obtain ⟨e0, e1, _, _⟩ := isEtaleEquivalence_identityRel_and_relAfter hT hES F1 F2 F3
  by_cases hh : 0 ≤ g.pairGluingCutoff a
  · exact ⟨a, e1.refl_of_mem a.1 a.2 ha, hM, hh⟩
  obtain ⟨a', b, hra, hphi⟩ := F1.exists_fold_of_height_lt_one a.1 a.2 ha (by linarith)
  have hm := F1.mem_height_of_fold a' b hphi
  have hinv := F1.height_eq_of_rel _ _ hra
  refine ⟨b, Or.inr ⟨a', b, hra, hphi, e0.refl_of_mem b.1 b.2 hm.2.1⟩, piece_eq_middle_of_pairGluingSymm hphi, ?_⟩
  rw [hm.2.2.2, ← hinv]; linarith

lemma exists_relAfterSectors_compactPiece_of_middle (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties) (a : LabeledPiece × ComplexTwoSpace) (hM : a.1.1 = .middle)
    (ha : a.2 ∈ g.pieceDomain a.1) : ∃ j, ∃ v ∈ g.compactPiece j, g.RelAfterSectors a (j, v) := by
  obtain ⟨_, e1, e2, e3⟩ := isEtaleEquivalence_identityRel_and_relAfter hT hES F1 F2 F3
  have hMt : a.2 ∈ g.middleDomain := by rw [pieceDomain_of_eq_middle hM] at ha; exact ha
  by_cases hg : HasLargeSectorCoords g a.2
  · obtain ⟨a1, r01, hM1, h21⟩ := exists_relAfterFolds_foldCutoff_nonneg hT hES F1 F2 F3 a hM ha
    have ha1 := (e2.mem_of_rel a a1 r01).2
    obtain ⟨a2, r12, hmiddle₂, h12⟩ := exists_relAfterWalls_pairGluingCutoff_nonneg hT hES F1 F2 F3 a1 hM1 ha1
    have ha2 := (e1.mem_of_rel a1 a2 r12).2
    have h22 : 0 ≤ g.foldCutoff a2 := by rw [← F2.height_eq_of_rel a1 a2 r12]; exact h21
    have r02 : g.RelAfterFolds a a2 := e2.trans _ _ _ r01 (Or.inl r12)
    have h32 : 0 ≤ g.sectorCutoff a2 := by rw [← F3.height_eq_of_rel a a2 r02]; exact sectorCutoff_nonneg_of_hasLargeSectorCoords hM hg
    have hMt2 : a2.2 ∈ g.middleDomain := by rw [pieceDomain_of_eq_middle hmiddle₂] at ha2; exact ha2
    refine ⟨a2.1, a2.2, ?_, Or.inl r02⟩
    rw [compactPiece_of_eq_middle hmiddle₂]
    exact ⟨mem_setOfLogRadiusGe_zero_of_cutoffs_nonneg hS hmiddle₂ h12 h22 hMt2.1, hasLargeSectorCoords_of_sectorCutoff_nonneg hN hS hB hmiddle₂ h32⟩
  · simp only [HasLargeSectorCoords, not_forall, not_le] at hg
    obtain ⟨i, κ, hin, hlt⟩ := hg
    obtain ⟨p, -, p', -, -, -, hk⟩ := exists_normalizedTubeChart_of_inSector hN hS hB hin
    obtain ⟨n1, n2, -⟩ := hk i κ hin
    set j : LabeledPiece := ((g.sectors i).endPiece, xor a.1.2 (g.sectors i).flipsLabel)
    have hj : j.1 ≠ .middle := sectors_endPiece_ne_middle g i
    have hvK : κ ∈ g.endDomain := ⟨n1, n2, by linarith⟩
    refine ⟨j, κ, ?_, ?_⟩
    · rw [compactPiece_of_ne_middle j hj]; exact ⟨n1, n2, hlt.le⟩
    · have hG : g.SectorGluing a (j, κ) := ⟨i, hM, rfl, rfl, hMt, hvK, hin⟩
      have hvU : κ ∈ g.pieceDomain j := by rw [pieceDomain_of_ne_middle j hj]; exact hvK
      exact Or.inr ⟨a, (j, κ), e2.refl_of_mem a.1 a.2 ha, Or.inl hG, e2.refl_of_mem j κ hvU⟩

lemma exists_relAfterSectors_compactPiece_of_ne_middle (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties)
    (hCS : ∀ b : LabeledPiece × ComplexTwoSpace, b.1.1 ≠ .middle → b.2 ∈ g.endDomain → 30 < g.scaledLogNormRadius b.2 → ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0)
    (b : LabeledPiece × ComplexTwoSpace) (hK : b.1.1 ≠ .middle) (hb : b.2 ∈ g.pieceDomain b.1) : ∃ j, ∃ v ∈ g.compactPiece j, g.RelAfterSectors b (j, v) := by
  obtain ⟨_, _, e2, e3⟩ := isEtaleEquivalence_identityRel_and_relAfter hT hES F1 F2 F3
  have hbK : b.2 ∈ g.endDomain := by rw [pieceDomain_of_ne_middle b.1 hK] at hb; exact hb
  by_cases hle : g.scaledLogNormRadius b.2 ≤ 35
  · refine ⟨b.1, b.2, ?_, e3.refl_of_mem b.1 b.2 hb⟩
    rw [compactPiece_of_ne_middle b.1 hK]; exact ⟨hbK.1, hbK.2.1, hle⟩
  obtain ⟨a, hG, _⟩ := hCS b hK hbK (by linarith)
  obtain ⟨i, haM, -, -, haMt, -, -⟩ := id hG
  have haU : a.2 ∈ g.pieceDomain a.1 := by rw [pieceDomain_of_eq_middle haM]; exact haMt
  have rba : g.RelAfterSectors b a := Or.inr ⟨b, a, e2.refl_of_mem b.1 b.2 hb, Or.inr hG, e2.refl_of_mem a.1 a.2 haU⟩
  obtain ⟨j, v, hv, r⟩ := exists_relAfterSectors_compactPiece_of_middle hT hES F1 F2 F3 hN hS hB a haM haU
  exact ⟨j, v, hv, e3.trans _ _ _ rba r⟩

end
end SectorCoordinateCover

open SectorCoordinateCover in
theorem compactPiecesSaturate [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact TopologicalPropertiesHold]
    [Fact FourManifoldQuotient.EtalePreservedByFolding] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact SectorGluingSymmIsFolding] [Fact SectorGluingSurjective] : CompactPiecesSaturate := by
  intro g hvalid
  have hP := (Fact.out : ParameterBoundsHold) g hvalid
  have hN := (Fact.out : NormalizationPropertiesHold) g hvalid
  have hS := (Fact.out : TubeStripPropertiesHold) g hvalid
  have hB := (Fact.out : NeighborPropertiesHold) g hvalid
  have hT := (Fact.out : TopologicalPropertiesHold) g hvalid
  have hES := (Fact.out : FourManifoldQuotient.EtalePreservedByFolding)
  have F1 := (Fact.out : PairGluingIsFolding) g hvalid
  have F2 := (Fact.out : FoldGluingIsFolding) g hvalid
  have F3 := (Fact.out : SectorGluingSymmIsFolding) g hvalid
  have hCS := (Fact.out : SectorGluingSurjective) g hvalid
  have hr := heightUnit_pos hP
  refine ⟨fun j => ?_, fun j u hu => ?_⟩
  · by_cases hM : j.1 = .middle
    · rw [compactPiece_of_eq_middle hM, pieceDomain_of_eq_middle hM]; exact ⟨isCompact_middlePieceAwayFromCorners hN hS hB hT, middlePieceAwayFromCorners_subset_middleDomain g⟩
    · rw [compactPiece_of_ne_middle j hM, pieceDomain_of_ne_middle j hM]; exact isCompact_and_subset_endDomain hr
  · by_cases hM : j.1 = .middle
    · exact exists_relAfterSectors_compactPiece_of_middle hT hES F1 F2 F3 hN hS hB (j, u) hM hu
    · exact exists_relAfterSectors_compactPiece_of_ne_middle hT hES F1 F2 F3 hN hS hB hCS (j, u) hM hu

instance instFactSaturation
    [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact TopologicalPropertiesHold] [Fact FourManifoldQuotient.EtalePreservedByFolding]
    [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact SectorGluingSymmIsFolding] [Fact SectorGluingSurjective] : Fact CompactPiecesSaturate := ⟨compactPiecesSaturate⟩

end MonopoleEquations.BubbleGluing
