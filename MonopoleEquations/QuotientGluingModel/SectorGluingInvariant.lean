import MonopoleEquations.QuotientGluingModel.FirstEndSectorMaps
import MonopoleEquations.QuotientGluingModel.SecondEndSectorMaps
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace SectorGluingInvariance
open MonopoleEquations.BubbleGluing
variable {g : GluingData}

def MemSameEndPieceSector (g : GluingData) (i : Fin 6) (fl : Bool) (u' κ : ComplexTwoSpace) : Prop :=
  ∃ i', (g.sectors i').endPiece = (g.sectors i).endPiece ∧ (g.sectors i).flipsLabel = xor fl (g.sectors i').flipsLabel ∧ g.InSector i' u' κ

theorem memSameEndPieceSector_verticalGluingMap (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalInvDeck 1) (hy : verticalGluingMap x ∈ g.tubeStrip .vertical 1) {i : Fin 6}
    {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) (hin : g.InSector i (g.normalizedTubeChart .verticalInvDeck x) κ) :
    MemSameEndPieceSector g i false (g.normalizedTubeChart .vertical (verticalGluingMap x)) κ := by
  rcases eq_chartFace_or_adjacentFace_of_inSector E (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1 hin with h | h <;> fin_cases i <;> (try simp [GluingData.sectors] at h) <;>
    first
    | exact ⟨1, rfl, rfl, inSector_one_verticalGluingMap_of_inSector_zero E hx hy hκ hin⟩
    | exact ⟨3, rfl, rfl, inSector_three_verticalGluingMap_of_inSector_five E hx hy hκ hin⟩

theorem memSameEndPieceSector_verticalGluingMap_symm (E : GluingHypotheses g) {y : ComplexTwoSpace} (hx : verticalGluingMap y ∈ g.tubeStrip .vertical 1) (hy : y ∈ g.tubeStrip .verticalInvDeck 1) {i : Fin 6}
    {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) (hin : g.InSector i (g.normalizedTubeChart .vertical (verticalGluingMap y)) κ) :
    MemSameEndPieceSector g i false (g.normalizedTubeChart .verticalInvDeck y) κ := by
  rcases eq_chartFace_or_adjacentFace_of_inSector E (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1 hin with h | h <;> fin_cases i <;> (try simp [GluingData.sectors] at h) <;>
    first
    | exact ⟨0, rfl, rfl, inSector_zero_of_inSector_one_verticalGluingMap E hx hy hκ hin⟩
    | exact ⟨5, rfl, rfl, inSector_five_of_inSector_three_verticalGluingMap E hx hy hκ hin⟩

theorem memSameEndPieceSector_horizontalGluingMap (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .horizontal 1) (hy : horizontalGluingMap x ∈ g.tubeStrip .horizontalNegDeck 1) {i : Fin 6}
    {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) (hin : g.InSector i (g.normalizedTubeChart .horizontal x) κ) :
    MemSameEndPieceSector g i true (g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap x)) κ := by
  rcases eq_chartFace_or_adjacentFace_of_inSector E (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1 hin with h | h <;> fin_cases i <;> (try simp [GluingData.sectors] at h) <;>
    first
    | exact ⟨1, rfl, rfl, inSector_one_horizontalGluingMap_of_inSector_two E hx hy hκ hin⟩

theorem memSameEndPieceSector_horizontalGluingMap_symm (E : GluingHypotheses g) {y : ComplexTwoSpace} (hx : horizontalGluingMap y ∈ g.tubeStrip .horizontalNegDeck 1) (hy : y ∈ g.tubeStrip .horizontal 1) {i : Fin 6}
    {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) (hin : g.InSector i (g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap y)) κ) :
    MemSameEndPieceSector g i true (g.normalizedTubeChart .horizontal y) κ := by
  rcases eq_chartFace_or_adjacentFace_of_inSector E (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1 hin with h | h <;> fin_cases i <;> (try simp [GluingData.sectors] at h) <;>
    first
    | exact ⟨2, rfl, rfl, inSector_two_of_inSector_one_horizontalGluingMap E hx hy hκ hin⟩

theorem memSameEndPieceSector_verticalFoldingMap_verticalDeck (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalDeck 1) (hy : verticalFoldingMap x ∈ g.tubeStrip .verticalDeck 1) {i : Fin 6}
    {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) (hin : g.InSector i (g.normalizedTubeChart .verticalDeck x) κ) :
    MemSameEndPieceSector g i true (g.normalizedTubeChart .verticalDeck (verticalFoldingMap x)) κ := by
  rcases eq_chartFace_or_adjacentFace_of_inSector E (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1 hin with h | h <;> fin_cases i <;> (try simp [GluingData.sectors] at h) <;>
    first
    | exact ⟨4, rfl, rfl, inSector_four_verticalFoldingMap_of_inSector_three E hx hy hκ hin⟩
    | exact ⟨3, rfl, rfl, inSector_three_verticalFoldingMap_of_inSector_four E hx hy hκ hin⟩

theorem memSameEndPieceSector_verticalFoldingMap_verticalInv (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalInv 1) (hy : verticalFoldingMap x ∈ g.tubeStrip .verticalInv 1) {i : Fin 6}
    {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) (hin : g.InSector i (g.normalizedTubeChart .verticalInv x) κ) :
    MemSameEndPieceSector g i true (g.normalizedTubeChart .verticalInv (verticalFoldingMap x)) κ := by
  rcases eq_chartFace_or_adjacentFace_of_inSector E (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1 hin with h | h <;> fin_cases i <;> (try simp [GluingData.sectors] at h) <;>
    first
    | exact ⟨2, rfl, rfl, inSector_two_verticalFoldingMap_of_inSector_zero E hx hy hκ hin⟩
    | exact ⟨0, rfl, rfl, inSector_zero_verticalFoldingMap_of_inSector_two E hx hy hκ hin⟩

theorem memSameEndPieceSector_horizontalNegFoldingMap (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .horizontalNeg 1) (hy : horizontalNegFoldingMap x ∈ g.tubeStrip .horizontalNeg 1) {i : Fin 6}
    {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) (hin : g.InSector i (g.normalizedTubeChart .horizontalNeg x) κ) :
    MemSameEndPieceSector g i true (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap x)) κ := by
  rcases eq_chartFace_or_adjacentFace_of_inSector E (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1 hin with h | h <;> fin_cases i <;> (try simp [GluingData.sectors] at h) <;>
    first
    | exact ⟨5, rfl, rfl, inSector_five_horizontalNegFoldingMap_of_inSector_four E hx hy hκ hin⟩
    | exact ⟨4, rfl, rfl, inSector_four_horizontalNegFoldingMap_of_inSector_five E hx hy hκ hin⟩

theorem not_inSector_horizontalDeck (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.normalizedTubeDomain .horizontalDeck) {i : Fin 6} {κ : ComplexTwoSpace}
    (hin : g.InSector i (g.normalizedTubeChart .horizontalDeck x) κ) : False := by
  rcases eq_chartFace_or_adjacentFace_of_inSector E hx hin with h | h <;> fin_cases i <;> simp [GluingData.sectors] at h

theorem eq_xor_of_eq_xor {a b f : Bool} (h : a = xor b f) : b = xor a f := by
  subst h; cases b <;> cases f <;> rfl

theorem sectorGluing_of_pairGluingSymm_or_foldGluing (E : GluingHypotheses g) (a a' b : LabeledPiece × ComplexTwoSpace) (hΦ : g.PairGluingSymm a a' ∨ g.FoldGluing a a') (hG : g.SectorGluing a b) :
    g.SectorGluing a' b := by
  obtain ⟨i, -, hb1, hb2, -, hκ, hin⟩ := hG
  have fin : ∀ fl, a'.1.1 = .middle → a'.1.2 = xor a.1.2 fl → a'.2 ∈ g.middleDomain → MemSameEndPieceSector g i fl a'.2 b.2 →
      g.SectorGluing a' b := by
    rintro fl h1 h2 hm ⟨i', hK, hf, hin'⟩
    refine ⟨i', h1, hb1.trans hK.symm, ?_, hm, hκ, hin'⟩
    rw [hb2, h2, hf]; cases a.1.2 <;> cases fl <;> cases (g.sectors i').flipsLabel <;> rfl
  rcases hΦ with (h | h) | (h | h | h | h)
  · rcases h with ⟨-, h1, h2, hma, hma', p, hp, p', -, ht, ht', hl, rfl⟩ |
      ⟨-, h1, h2, hma, hma', p, hp, p', -, ht, ht', hl, rfl⟩
    · have hx := mem_tubeStrip_of_mem_normalizedTubeDomain E hp (ht ▸ hma) hl
      have hy := E.isStripGluingMap_horizontal.1.mapsTo hx
      have ho := memSameEndPieceSector_horizontalGluingMap E hx hy hκ (by rw [ht]; exact hin)
      rw [ht'] at ho
      exact fin true h1 h2 hma' ho
    · have hx := mem_tubeStrip_of_mem_normalizedTubeDomain E hp (ht ▸ hma) hl
      have hy := E.isStripGluingMap_vertical.1.mapsTo hx
      have ho := memSameEndPieceSector_verticalGluingMap E hx hy hκ (by rw [ht]; exact hin)
      rw [ht'] at ho
      exact fin false h1 h2 hma' ho
  · rcases h with ⟨h1, -, h2, hma', hma, p, hp, p', -, ht, ht', hl, rfl⟩ |
      ⟨h1, -, h2, hma', hma, p, hp, p', -, ht, ht', hl, rfl⟩
    · have hy := mem_tubeStrip_of_mem_normalizedTubeDomain E hp (ht ▸ hma') hl
      have hx := E.isStripGluingMap_horizontal.1.mapsTo hy
      have ho := memSameEndPieceSector_horizontalGluingMap_symm E hx hy hκ (by rw [ht']; exact hin)
      rw [ht] at ho
      exact fin true h1 (eq_xor_of_eq_xor h2) hma' ho
    · have hy := mem_tubeStrip_of_mem_normalizedTubeDomain E hp (ht ▸ hma') hl
      have hx := E.isStripGluingMap_vertical.1.mapsTo hy
      have ho := memSameEndPieceSector_verticalGluingMap_symm E hx hy hκ (by rw [ht']; exact hin)
      rw [ht] at ho
      exact fin false h1 (eq_xor_of_eq_xor h2) hma' ho
  · obtain ⟨-, h1, h2, hma, hma', p, hp, p', -, ht, ht', hl, rfl⟩ := h
    have hx := mem_tubeStrip_of_mem_normalizedTubeDomain E hp (ht ▸ hma) hl
    have hy := E.isStripGluingMap_verticalDeck.1.mapsTo hx
    have ho := memSameEndPieceSector_verticalFoldingMap_verticalDeck E hx hy hκ (by rw [ht]; exact hin)
    rw [ht'] at ho
    exact fin true h1 h2 hma' ho
  · obtain ⟨-, h1, h2, hma, hma', p, hp, p', -, ht, ht', hl, rfl⟩ := h
    have hx := mem_tubeStrip_of_mem_normalizedTubeDomain E hp (ht ▸ hma) hl
    have hy := E.isStripGluingMap_verticalInv.1.mapsTo hx
    have ho := memSameEndPieceSector_verticalFoldingMap_verticalInv E hx hy hκ (by rw [ht]; exact hin)
    rw [ht'] at ho
    exact fin true h1 h2 hma' ho
  · obtain ⟨-, h1, h2, hma, hma', p, hp, p', -, ht, ht', hl, rfl⟩ := h
    have hx := mem_tubeStrip_of_mem_normalizedTubeDomain E hp (ht ▸ hma) hl
    have hy := E.isStripGluingMap_horizontalNeg.1.mapsTo hx
    have ho := memSameEndPieceSector_horizontalNegFoldingMap E hx hy hκ (by rw [ht]; exact hin)
    rw [ht'] at ho
    exact fin true h1 h2 hma' ho
  · obtain ⟨-, -, -, -, -, p, hp, p', -, ht, -, -, -⟩ := h
    exact (not_inSector_horizontalDeck E hp (by rw [ht]; exact hin)).elim

end SectorGluingInvariance

namespace BubbleGluing
open SectorGluingInvariance

theorem sectorGluingInvariant [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact GluingMapsAreStripGluingMaps]
    [Fact FoldingMapsAreInvolutions] : SectorGluingInvariant := by
  intro g hg a a' b hΦ hG
  have hW := (Fact.out : GluingMapsAreStripGluingMaps) g hg
  have hF := (Fact.out : FoldingMapsAreInvolutions) g hg
  have E : GluingHypotheses g := ⟨hg, (Fact.out : ParameterBoundsHold) g hg, (Fact.out : NormalizationPropertiesHold) g hg, (Fact.out : TubeStripPropertiesHold) g hg,
    (Fact.out : NeighborPropertiesHold) g hg, (Fact.out : MiddleDomainPropertiesHold) g hg, hW.1, hW.2, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1,
    hF.2.2.2.2.1, hF.2.2.2.2.2⟩
  exact sectorGluing_of_pairGluingSymm_or_foldGluing E a a' b hΦ hG

instance instFactSectorGluingInvariant [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold]
    [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] :
    Fact SectorGluingInvariant := ⟨sectorGluingInvariant⟩

end BubbleGluing
end MonopoleEquations
