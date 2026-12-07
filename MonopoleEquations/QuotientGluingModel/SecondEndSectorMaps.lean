import MonopoleEquations.QuotientGluingModel.GluingHypotheses
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace SectorGluingInvariance
open MonopoleEquations.BubbleGluing
variable {g : GluingData}

theorem inSector_five_of_inSector_three_verticalGluingMap (E : GluingHypotheses g) {y : ComplexTwoSpace} (hx : verticalGluingMap y ∈ g.tubeStrip .vertical 1) (hy : y ∈ g.tubeStrip .verticalInvDeck 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 3 (g.normalizedTubeChart .vertical (verticalGluingMap y)) κ) : g.InSector 5 (g.normalizedTubeChart .verticalInvDeck y) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨hT, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .verticalDeck) (by decide) hκ hin hT
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hPX : P = g.fromNormalized .vertical (verticalGluingMap y) := inj E hP hxd.2.2 hPt
  have hXY : g.fromNormalized .vertical (verticalGluingMap y) = g.normalizedVerticalGluingMap (g.fromNormalized .verticalInvDeck y) := E.fromNormalizedProperties.fromNormalized_verticalGluingMap y (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ y hyd) hyd.1 hyd.2.1
  have he : g.neighborOffset .verticalInvDeck 1 y.2 < 100 := by
    have e1 : g.neighborOffset .vertical 2 (verticalGluingMap y).2 = g.neighborOffset .verticalInvDeck 1 y.2 := by
      simp [GluingData.neighborOffset, verticalGluingMap, localCoordAtOne_one_sub_inv hyd.1, scaledLogNorm_neg]
    rw [← e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 1) hyd he
  refine ⟨⟨R, hR, hRt⟩, _, hyd.2.2, rfl, ?_⟩
  rw [hκe, hPX, hXY]
  exact chart_sectors_three_normalizedVerticalGluingMap g hyd.1

theorem inSector_four_verticalFoldingMap_of_inSector_three (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalDeck 1) (hy : verticalFoldingMap x ∈ g.tubeStrip .verticalDeck 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 3 (g.normalizedTubeChart .verticalDeck x) κ) : g.InSector 4 (g.normalizedTubeChart .verticalDeck (verticalFoldingMap x)) κ := by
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
  obtain ⟨hX1, hX2, hX3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hX
  have hc := isCornerGluing_of_tubeChart_eq E (D := .vertical) (D' := .verticalDeck) (by decide) hP hX hPt
  simp only [IsCornerGluing, or_false] at hc
  obtain ⟨-, hc2, h1, h2⟩ := hc
  have hY : g.fromNormalized .verticalDeck (verticalFoldingMap x) = g.normalizedVerticalFoldingMap (g.fromNormalized .verticalDeck x) :=
    (E.fromNormalizedProperties.fromNormalized_verticalFoldingMap x (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ x hxd) hxd.1 hxd.2.1).1
  have he : g.neighborOffset .verticalDeck 0 (verticalFoldingMap x).2 < 100 := by
    have e1 : g.neighborOffset .verticalDeck 0 (verticalFoldingMap x).2 = g.neighborOffset .verticalDeck 2 x.2 := by
      simp [GluingData.neighborOffset, verticalFoldingMap, transitionAtZero_one_sub, localCoordAtOne_conj, scaledLogNorm_neg, scaledLogNorm_conj]
    rw [e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 0) hyd he
  refine ⟨⟨R, hR, hRt⟩, _, hyd.2.2, rfl, ?_⟩
  rw [hκe, hY]
  exact (sectors_four_chart_foldingMap_eq_sectors_three_chart g hX1 (localCoordAtOne_ne_zero hX3 (by linarith [cutoffRadius_lt_one E])) h1 h2).symm

theorem inSector_three_verticalFoldingMap_of_inSector_four (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalDeck 1) (hy : verticalFoldingMap x ∈ g.tubeStrip .verticalDeck 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 4 (g.normalizedTubeChart .verticalDeck x) κ) : g.InSector 3 (g.normalizedTubeChart .verticalDeck (verticalFoldingMap x)) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨hT, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .horizontalNeg) (by decide) hκ hin hT
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hX := hxd.2.2
  obtain ⟨hX1, hX2, hX3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hX
  have hPX : P = g.fromNormalized .verticalDeck x := inj E hP hX hPt
  have hY : g.fromNormalized .verticalDeck (verticalFoldingMap x) = g.normalizedVerticalFoldingMap (g.fromNormalized .verticalDeck x) :=
    (E.fromNormalizedProperties.fromNormalized_verticalFoldingMap x (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ x hxd) hxd.1 hxd.2.1).1
  have he : g.neighborOffset .verticalDeck 2 (verticalFoldingMap x).2 < 100 := by
    have e1 : g.neighborOffset .verticalDeck 2 (verticalFoldingMap x).2 = g.neighborOffset .verticalDeck 0 x.2 := by
      simp [GluingData.neighborOffset, verticalFoldingMap, localCoordAtOne_one_sub, transitionAtZero_conj, scaledLogNorm_neg, scaledLogNorm_conj]
    rw [e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 2) hyd he
  have hc := isCornerGluing_of_tubeChart_eq E (D := .vertical) (D' := .verticalDeck) (by decide) hR hyd.2.2 hRt
  simp only [IsCornerGluing, or_false] at hc
  obtain ⟨-, hc2, h1, h2⟩ := hc
  have hY3 := (ne_zero_and_ne_one_of_mem_tubeDomain hyd.2.2).2.2
  rw [hY] at hc2 h1 h2 hY3
  refine ⟨normalizedTubeChart_mem_tube hyd, R, hR, hRt, ?_⟩
  rw [hκe, hPX]
  exact (sectors_three_chart_eq_sectors_four_chart_of_foldingMap g hX1 (localCoordAtOne_ne_zero hY3 (by linarith [cutoffRadius_lt_one E])) h1 h2).symm

theorem inSector_five_horizontalNegFoldingMap_of_inSector_four (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .horizontalNeg 1) (hy : horizontalNegFoldingMap x ∈ g.tubeStrip .horizontalNeg 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 4 (g.normalizedTubeChart .horizontalNeg x) κ) : g.InSector 5 (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap x)) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨-, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .verticalDeck) (by decide) hκ hin ⟨P, hP, hPt⟩
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hX := hxd.2.2
  obtain ⟨hX1, hX2, hX3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hX
  have hc := isCornerGluing_of_tubeChart_eq E (D := .verticalDeck) (D' := .horizontalNeg) (by decide) hP hX hPt
  simp only [IsCornerGluing, false_or] at hc
  obtain ⟨hP1, hsnd⟩ := hc
  have ee : g.neighborOffset .horizontalNeg 1 x.2 = 1000 / 3 - g.scaledLogNorm x.2 := by simp [GluingData.neighborOffset]
  have hbig : cutoffRadius⁻¹ ≤ ‖x.2‖ := cutoffRadius_inv_le_norm_of_scaledLogNorm_gt E (by linarith)
  have hY := E.fromNormalizedProperties.fromNormalized_horizontalNegFoldingMap_of_le_norm x (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ x hxd) hbig
  have he : g.neighborOffset .horizontalNeg 0 (horizontalNegFoldingMap x).2 < 100 := by
    have e1 : g.neighborOffset .horizontalNeg 0 (horizontalNegFoldingMap x).2 = 1000 / 3 - g.scaledLogNorm x.2 := by
      simp [GluingData.neighborOffset, horizontalNegFoldingMap, scaledLogNorm_inv, scaledLogNorm_conj]; try ring
    rw [e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 0) hyd he
  have hc := isCornerGluing_of_tubeChart_eq E (D := .horizontalNeg) (D' := .verticalInvDeck) (by decide) hyd.2.2 hR hRt.symm
  simp only [IsCornerGluing, or_false] at hc
  obtain ⟨hR1, hR2⟩ := hc
  rw [hY] at hR1 hR2
  refine ⟨normalizedTubeChart_mem_tube hyd, R, hR, hRt, ?_⟩
  rw [hκe]
  exact (sectors_five_chart_eq_sectors_four_chart_of_inv_conj g hX1 hX2 hP1 hsnd hR1 hR2).symm

theorem inSector_three_verticalGluingMap_of_inSector_five (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .verticalInvDeck 1) (hy : verticalGluingMap x ∈ g.tubeStrip .vertical 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 5 (g.normalizedTubeChart .verticalInvDeck x) κ) : g.InSector 3 (g.normalizedTubeChart .vertical (verticalGluingMap x)) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨hT, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .horizontalNeg) (by decide) hκ hin hT
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hX := hxd.2.2
  have hPX : P = g.fromNormalized .verticalInvDeck x := inj E hP hX hPt
  have hY : g.fromNormalized .vertical (verticalGluingMap x) = g.normalizedVerticalGluingMap (g.fromNormalized .verticalInvDeck x) := E.fromNormalizedProperties.fromNormalized_verticalGluingMap x (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ x hxd) hxd.1 hxd.2.1
  have he : g.neighborOffset .vertical 2 (verticalGluingMap x).2 < 100 := by
    have e1 : g.neighborOffset .vertical 2 (verticalGluingMap x).2 = g.neighborOffset .verticalInvDeck 1 x.2 := by
      simp [GluingData.neighborOffset, verticalGluingMap, localCoordAtOne_one_sub_inv hxd.1, scaledLogNorm_neg]
    rw [e1]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 2) hyd he
  refine ⟨⟨R, hR, hRt⟩, _, hyd.2.2, rfl, ?_⟩
  rw [hκe, hY, hPX]
  exact (chart_sectors_three_normalizedVerticalGluingMap g (Y := g.fromNormalized .verticalInvDeck x) hxd.1).symm

theorem inSector_four_horizontalNegFoldingMap_of_inSector_five (E : GluingHypotheses g) {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip .horizontalNeg 1) (hy : horizontalNegFoldingMap x ∈ g.tubeStrip .horizontalNeg 1) {κ : ComplexTwoSpace}
    (hκ : κ ∈ g.endDomain) (hin : g.InSector 5 (g.normalizedTubeChart .horizontalNeg x) κ) : g.InSector 4 (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap x)) κ := by
  have hxd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hx).1
  have hyd := (mem_normalizedTubeDomain_of_mem_tubeStrip E hy).1
  obtain ⟨-, P, hP, hPt, hκe⟩ := id hin
  obtain ⟨j, hj, hb⟩ := exists_neighbor_norm_logCellCoords_lt_of_mem_tube E hx (Do := .verticalInvDeck) (by decide) hκ hin ⟨P, hP, hPt⟩
  fin_cases j <;> simp [neighbor] at hj
  simp [logCellCoords] at hb
  have hl := scaledLogNorm_mem_Ioo_of_mem_tubeStrip hx
  obtain ⟨b1, b2⟩ := hb
  rw [abs_lt] at b1 b2
  have hX := hxd.2.2
  have hc := isCornerGluing_of_tubeChart_eq E (D := .verticalInvDeck) (D' := .horizontalNeg) (by decide) hP hX hPt
  simp only [IsCornerGluing, false_or] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have ee : g.neighborOffset .horizontalNeg 0 x.2 = g.scaledLogNorm x.2 + 1000 / 3 := by simp [GluingData.neighborOffset]
  have ey : g.scaledLogNorm (horizontalNegFoldingMap x).2 = -g.scaledLogNorm x.2 := by simp [horizontalNegFoldingMap, scaledLogNorm_inv, scaledLogNorm_conj]
  have hbig : cutoffRadius⁻¹ ≤ ‖(horizontalNegFoldingMap x).2‖ := cutoffRadius_inv_le_norm_of_scaledLogNorm_gt E (by linarith)
  have hXY := E.fromNormalizedProperties.fromNormalized_horizontalNegFoldingMap_of_le_norm (horizontalNegFoldingMap x) (E.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ _ hyd) hbig
  rw [E.horizontalNegFoldingMap_involutive] at hXY
  rw [hXY] at hc1 hc2
  have hYd := hyd.2.2
  obtain ⟨hY1, hY2, hY3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hYd
  have he : g.neighborOffset .horizontalNeg 1 (horizontalNegFoldingMap x).2 < 100 := by
    have e1 : g.neighborOffset .horizontalNeg 1 (horizontalNegFoldingMap x).2 = 1000 / 3 - g.scaledLogNorm (horizontalNegFoldingMap x).2 := by simp [GluingData.neighborOffset]
    rw [e1, ey]; linarith
  obtain ⟨R, hR, hRt⟩ := exists_tubeChart_neighbor_eq_normalizedTubeChart E (j := 1) hyd he
  have hc := isCornerGluing_of_tubeChart_eq E (D := .horizontalNeg) (D' := .verticalDeck) (by decide) hYd hR hRt.symm
  simp only [IsCornerGluing, or_false] at hc
  obtain ⟨hR1, hR2⟩ := hc
  refine ⟨normalizedTubeChart_mem_tube hyd, R, hR, hRt, ?_⟩
  rw [hκe]
  exact sectors_five_chart_eq_sectors_four_chart_of_inv_conj g hY1 hY2 hR1 hR2 hc1 hc2

end SectorGluingInvariance
end MonopoleEquations
