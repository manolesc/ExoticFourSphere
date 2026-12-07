import MonopoleEquations.QuotientGluingModel.GluingHypotheses
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace SectorGluingInvariance
open MonopoleEquations.BubbleGluing
variable {g : GluingData}

theorem inSector_one_verticalGluingMap_of_inSector_zero (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalInvDeck 1) (hy : verticalGluingMap x ∈ g.tubeStrip .vertical 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 0 (g.normalizedTubeChart .verticalInvDeck x) κ) : g.InSector 1 (g.normalizedTubeChart .vertical (verticalGluingMap x)) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨-, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .verticalInv) (by decide) hκ hin ⟨P, hP, hPt⟩
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hb2 := hb.2
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  have hX := hxd.2.2
  obtain ⟨hX1, hX2, hX3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hX
  have hc := isCornerGluing_of_tubeChart_eq E (D := .verticalInv) (D' := .verticalInvDeck) (by decide) hP hX hPt
  simp only [IsCornerGluing, false_or] at hc
  obtain ⟨hc1, -, h1, h2⟩ := hc
  have hY : g.fromNormalized .vertical (verticalGluingMap x) = g.normalizedVerticalGluingMap (g.fromNormalized .verticalInvDeck x) := E.fromNormalizedProperties.fromNormalized_verticalGluingMap x (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ x hxd) hxd.1 hxd.2.1
  have he : g.neighborOffset .vertical 0 (verticalGluingMap x).2 < 100 := by
    have e1 : g.neighborOffset .vertical 0 (verticalGluingMap x).2 = g.neighborOffset .verticalInvDeck 2 x.2 := by
      simp [GluingData.neighborOffset, verticalGluingMap, transitionAtZero_one_sub_inv hxd.1]
    rw [e1]; rw [abs_lt] at hb2; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 0) hyd he
  refine ⟨⟨R, hR, hRt⟩, _, hyd.2.2, rfl, ?_⟩
  rw [hκe, hY]
  exact (chart_sectors_one_normalizedVerticalGluingMap g hX1 hX2 (localCoordAtOne_ne_zero hX3 (by linarith [cutoffRadius_lt_one E])) h1 h2).symm

theorem inSector_two_verticalFoldingMap_of_inSector_zero (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalInv 1) (hy : verticalFoldingMap x ∈ g.tubeStrip .verticalInv 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 0 (g.normalizedTubeChart .verticalInv x) κ) : g.InSector 2 (g.normalizedTubeChart .verticalInv (verticalFoldingMap x)) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨hT, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .verticalInvDeck) (by decide) hκ hin hT
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hX := hxd.2.2
  obtain ⟨hX1, hX2, hX3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hX
  have hPX : P = g.fromNormalized .verticalInv x := inj E hP hX hPt
  have hY : g.fromNormalized .verticalInv (verticalFoldingMap x) = g.normalizedVerticalFoldingMap (g.fromNormalized .verticalInv x) :=
    (E.fromNormalizedProperties.fromNormalized_verticalFoldingMap x (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ x hxd) hxd.1 hxd.2.1).2
  have he : g.neighborOffset .verticalInv 0 (verticalFoldingMap x).2 < 100 := by
    have e1 : g.neighborOffset .verticalInv 0 (verticalFoldingMap x).2 = g.neighborOffset .verticalInv 2 x.2 := by
      simp [GluingData.neighborOffset, verticalFoldingMap, transitionAtZero_one_sub, localCoordAtOne_conj, scaledLogNorm_neg, scaledLogNorm_conj]
    rw [e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 0) hyd he
  refine ⟨⟨R, hR, hRt⟩, _, hyd.2.2, rfl, ?_⟩
  rw [hκe, hY, hPX]
  exact (chart_sectors_two_normalizedVerticalFoldingMap g hX1).symm

theorem inSector_zero_of_inSector_one_verticalGluingMap (E : GluingHypotheses g) {y : ComplexTwoSpace} (hx : verticalGluingMap y ∈ g.tubeStrip .vertical 1) (hy : y ∈ g.tubeStrip .verticalInvDeck 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 1 (g.normalizedTubeChart .vertical (verticalGluingMap y)) κ) : g.InSector 0 (g.normalizedTubeChart .verticalInvDeck y) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨hT, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .horizontalNegDeck) (by decide) hκ hin hT
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hPX : P = g.fromNormalized .vertical (verticalGluingMap y) := inj E hP hxd.2.2 hPt
  have hXY : g.fromNormalized .vertical (verticalGluingMap y) = g.normalizedVerticalGluingMap (g.fromNormalized .verticalInvDeck y) := E.fromNormalizedProperties.fromNormalized_verticalGluingMap y (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ y hyd) hyd.1 hyd.2.1
  have hYd := hyd.2.2
  obtain ⟨hY1, hY2, hY3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hYd
  have he : g.neighborOffset .verticalInvDeck 2 y.2 < 100 := by
    have e1 : g.neighborOffset .vertical 0 (verticalGluingMap y).2 = g.neighborOffset .verticalInvDeck 2 y.2 := by
      simp [GluingData.neighborOffset, verticalGluingMap, transitionAtZero_one_sub_inv hyd.1]
    rw [← e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 2) hyd he
  have hc := isCornerGluing_of_tubeChart_eq E (D := .verticalInvDeck) (D' := .verticalInv) (by decide) hYd hR hRt.symm
  simp only [IsCornerGluing, or_false] at hc
  obtain ⟨hc1, -, h1, h2⟩ := hc
  refine ⟨normalizedTubeChart_mem_tube hyd, R, hR, hRt, ?_⟩
  rw [hκe, hPX, hXY]
  exact chart_sectors_one_normalizedVerticalGluingMap g hY1 hY2 (localCoordAtOne_ne_zero hY3 (by linarith [cutoffRadius_lt_one E])) h1 h2

theorem inSector_two_of_inSector_one_horizontalGluingMap (E : GluingHypotheses g) {y : ComplexTwoSpace} (hx : horizontalGluingMap y ∈ g.tubeStrip .horizontalNegDeck 1) (hy : y ∈ g.tubeStrip .horizontal 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 1 (g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap y)) κ) : g.InSector 2 (g.normalizedTubeChart .horizontal y) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨-, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .vertical) (by decide) hκ hin ⟨P, hP, hPt⟩
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hX := hxd.2.2
  have hc := isCornerGluing_of_tubeChart_eq E (D := .vertical) (D' := .horizontalNegDeck) (by decide) hP hX hPt
  simp only [IsCornerGluing, false_or] at hc
  obtain ⟨hP1, hsnd⟩ := hc
  have hXY : g.fromNormalized .horizontalNegDeck (horizontalGluingMap y) = g.normalizedHorizontalGluingMap (g.fromNormalized .horizontal y) := E.fromNormalizedProperties.fromNormalized_horizontalGluingMap y (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ y hyd)
  rw [hXY] at hP1 hsnd
  have hYd := hyd.2.2
  obtain ⟨hY1, hY2, hY3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hYd
  have he : g.neighborOffset .horizontal 1 y.2 < 100 := by
    have e1 : g.neighborOffset .horizontalNegDeck 1 (horizontalGluingMap y).2 = g.neighborOffset .horizontal 1 y.2 := by
      simp [GluingData.neighborOffset, horizontalGluingMap, scaledLogNorm_conj]
    rw [← e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 1) hyd he
  have hc := isCornerGluing_of_tubeChart_eq E (D := .horizontal) (D' := .verticalInv) (by decide) hYd hR hRt.symm
  simp only [IsCornerGluing, or_false] at hc
  obtain ⟨hR1, hR2⟩ := hc
  refine ⟨normalizedTubeChart_mem_tube hyd, R, hR, hRt, ?_⟩
  rw [hκe]
  exact (chart_sectors_two_eq_one_of_normalizedHorizontalGluingMap g hY1 hY2 hP1 hsnd hR1 hR2).symm

theorem inSector_zero_verticalFoldingMap_of_inSector_two (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalInv 1) (hy : verticalFoldingMap x ∈ g.tubeStrip .verticalInv 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 2 (g.normalizedTubeChart .verticalInv x) κ) : g.InSector 0 (g.normalizedTubeChart .verticalInv (verticalFoldingMap x)) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨hT, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .horizontal) (by decide) hκ hin hT
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hX := hxd.2.2
  have hPX : P = g.fromNormalized .verticalInv x := inj E hP hX hPt
  have hY : g.fromNormalized .verticalInv (verticalFoldingMap x) = g.normalizedVerticalFoldingMap (g.fromNormalized .verticalInv x) :=
    (E.fromNormalizedProperties.fromNormalized_verticalFoldingMap x (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ x hxd) hxd.1 hxd.2.1).2
  have he : g.neighborOffset .verticalInv 2 (verticalFoldingMap x).2 < 100 := by
    have e1 : g.neighborOffset .verticalInv 2 (verticalFoldingMap x).2 = g.neighborOffset .verticalInv 0 x.2 := by
      simp [GluingData.neighborOffset, verticalFoldingMap, localCoordAtOne_one_sub, transitionAtZero_conj, scaledLogNorm_neg, scaledLogNorm_conj]
    rw [e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 2) hyd he
  refine ⟨⟨R, hR, hRt⟩, _, hyd.2.2, rfl, ?_⟩
  rw [hκe, hY, hPX]
  exact (chart_sectors_zero_normalizedVerticalFoldingMap g _).symm

theorem inSector_one_horizontalGluingMap_of_inSector_two (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .horizontal 1) (hy : horizontalGluingMap x ∈ g.tubeStrip .horizontalNegDeck 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 2 (g.normalizedTubeChart .horizontal x) κ) : g.InSector 1 (g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap x)) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨-, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .verticalInv) (by decide) hκ hin ⟨P, hP, hPt⟩
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hX := hxd.2.2
  obtain ⟨hX1, hX2, hX3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hX
  have hc := isCornerGluing_of_tubeChart_eq E (D := .verticalInv) (D' := .horizontal) (by decide) hP hX hPt
  simp only [IsCornerGluing, false_or] at hc
  obtain ⟨hP1, hsnd⟩ := hc
  have hY : g.fromNormalized .horizontalNegDeck (horizontalGluingMap x) = g.normalizedHorizontalGluingMap (g.fromNormalized .horizontal x) := E.fromNormalizedProperties.fromNormalized_horizontalGluingMap x (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ x hxd)
  have he : g.neighborOffset .horizontalNegDeck 1 (horizontalGluingMap x).2 < 100 := by
    have e1 : g.neighborOffset .horizontalNegDeck 1 (horizontalGluingMap x).2 = g.neighborOffset .horizontal 1 x.2 := by
      simp [GluingData.neighborOffset, horizontalGluingMap, scaledLogNorm_conj]
    rw [e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 1) hyd he
  have hc := isCornerGluing_of_tubeChart_eq E (D := .horizontalNegDeck) (D' := .vertical) (by decide) hyd.2.2 hR hRt.symm
  simp only [IsCornerGluing, or_false] at hc
  obtain ⟨hR1, hR2⟩ := hc
  rw [hY] at hR1 hR2
  refine ⟨normalizedTubeChart_mem_tube hyd, R, hR, hRt, ?_⟩
  rw [hκe]
  exact chart_sectors_two_eq_one_of_normalizedHorizontalGluingMap g hX1 hX2 hR1 hR2 hP1 hsnd

end SectorGluingInvariance
end MonopoleEquations
