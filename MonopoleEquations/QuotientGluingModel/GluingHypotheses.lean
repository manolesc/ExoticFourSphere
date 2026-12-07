import MonopoleEquations.QuotientGluingModel.SectorChartSymmetries
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace SectorGluingInvariance
open MonopoleEquations.BubbleGluing

structure GluingHypotheses (g : GluingData) : Prop where
  isAdmissible : g.IsAdmissible
  cutoffProfileProperties : g.CutoffProfileProperties
  fromNormalizedProperties : g.FromNormalizedProperties
  normalizedTubeChartProperties : g.NormalizedTubeChartProperties
  neighbourProperties : g.TubeNeighborProperties
  middleDomainProperties : g.MiddleDomainProperties
  isStripGluingMap_horizontal : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap
  isStripGluingMap_vertical : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap
  isStripGluingMap_verticalDeck : g.IsStripGluingMap .verticalDeck .verticalDeck verticalFoldingMap
  isStripGluingMap_verticalInv : g.IsStripGluingMap .verticalInv .verticalInv verticalFoldingMap
  isStripGluingMap_horizontalNeg : g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap
  verticalFoldingMap_involutive : ∀ p, verticalFoldingMap (verticalFoldingMap p) = p
  horizontalNegFoldingMap_involutive : ∀ p, horizontalNegFoldingMap (horizontalNegFoldingMap p) = p
  horizontalGluingMap_involutive : ∀ p, horizontalGluingMap (horizontalGluingMap p) = p

variable {g : GluingData}

theorem heightUnit_pos (E : GluingHypotheses g) : 0 < g.heightUnit := by
  have := E.cutoffProfileProperties.depth_ge; simp only [GluingData.heightUnit]; linarith

theorem cutoffRadius_lt_one (E : GluingHypotheses g) : g.params.cutoffRadius < 1 := by have := E.cutoffProfileProperties.tubeRadius_bounds.2.2.1; linarith

theorem ne_zero_and_ne_one_of_mem_tubeDomain {D : TubeFace} {X : ComplexTwoSpace} (hX : X ∈ tubeDomain g.params D) : X.1 ≠ 0 ∧ X.2 ≠ 0 ∧ X.2 ≠ 1 := by
  cases D <;> exact ⟨hX.1, hX.2.2.1, hX.2.2.2⟩

theorem mem_normalizedTubeDomain_of_mem_tubeStrip (E : GluingHypotheses g) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (E.middleDomainProperties.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩

theorem mem_tubeStrip_of_mem_normalizedTubeDomain (E : GluingHypotheses g) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (hl : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 := by
  have h := (E.middleDomainProperties.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hl, h.2.2.2.2.2⟩

theorem scaledLogNorm_mem_Ioo_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : -1 < g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 < 1 :=
  ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩

theorem normalizedTubeChart_mem_tube {D : TubeFace} {y : ComplexTwoSpace} (hy : y ∈ g.normalizedTubeDomain D) : g.normalizedTubeChart D y ∈ tube g.params D :=
  ⟨_, hy.2.2, rfl⟩

theorem exists_neighbor_norm_logCellCoords_lt_of_mem_tube (E : GluingHypotheses g) {Dg Do : TubeFace} {x : ComplexTwoSpace} (hx : x ∈ g.tubeStrip Dg 1) (hne : Dg ≠ Do) {i : Fin 6}
    {κ : ComplexTwoSpace} (hκ : κ ∈ g.endDomain) (hin : g.InSector i (g.normalizedTubeChart Dg x) κ) (hT : g.normalizedTubeChart Dg x ∈ tube g.params Do) :
    ∃ j, Do = neighbor Dg j ∧ ‖logCellCoords Dg j (g.scaledLogNorm x.1) (g.neighborOffset Dg j x.2)‖ < 40 := by
  obtain ⟨hxd, -⟩ := mem_normalizedTubeDomain_of_mem_tubeStrip E hx
  rw [← E.normalizedTubeChartProperties.image_normalizedTubeChart Do] at hT
  obtain ⟨r, hr, hrt⟩ := hT
  obtain ⟨j, hj, -, hk⟩ := E.neighbourProperties.neighbor_of_normalizedTubeChart_eq Dg Do hne x hxd r hr hrt.symm
  obtain ⟨-, -, he⟩ := hk i κ hin
  refine ⟨j, hj, ?_⟩
  rw [← he]; exact hκ.2.2

theorem exists_tubeChart_neighbor_eq_normalizedTubeChart (E : GluingHypotheses g) {D : TubeFace} {j : Fin 3} {y : ComplexTwoSpace} (hy : y ∈ g.normalizedTubeDomain D)
    (he : g.neighborOffset D j y.2 < 100) : ∃ R ∈ tubeDomain g.params (neighbor D j), tubeChart g.params (neighbor D j) R = g.normalizedTubeChart D y := by
  obtain ⟨p', hp', ht⟩ := E.neighbourProperties.exists_normalizedTubeChart_neighbor_eq D j y hy he
  exact ⟨g.fromNormalized _ p', hp'.2.2, ht⟩

theorem isCornerGluing_of_tubeChart_eq (E : GluingHypotheses g) {D D' : TubeFace} (hne : D ≠ D') {p p' : ComplexTwoSpace} (hp : p ∈ tubeDomain g.params D)
    (hp' : p' ∈ tubeDomain g.params D') (h : tubeChart g.params D p = tubeChart g.params D' p') :
    IsCornerGluing g.params D D' p p' ∨ IsCornerGluing g.params D' D p' p :=
  (E.isAdmissible.1.tubeOverlapsAtCorners D D' hne p hp p' hp').mp h

theorem inj (E : GluingHypotheses g) {D : TubeFace} {p p' : ComplexTwoSpace} (hp : p ∈ tubeDomain g.params D) (hp' : p' ∈ tubeDomain g.params D)
    (h : tubeChart g.params D p = tubeChart g.params D p') : p = p' :=
  (E.isAdmissible.1.tubesAreOpenCharts D).2.2.1 hp hp' h

theorem sectors_chartFace_ne_adjacentFace (i : Fin 6) : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace := by
  fin_cases i <;> simp [GluingData.sectors]

theorem eq_chartFace_or_adjacentFace_of_inSector (E : GluingHypotheses g) {Dg : TubeFace} {x : ComplexTwoSpace} (hxd : x ∈ g.normalizedTubeDomain Dg) {i : Fin 6} {κ : ComplexTwoSpace}
    (hin : g.InSector i (g.normalizedTubeChart Dg x) κ) : Dg = (g.sectors i).chartFace ∨ Dg = (g.sectors i).adjacentFace := by
  obtain ⟨hT', P, hP, hPt, -⟩ := hin
  rcases E.neighbourProperties.eq_or_eq_or_eq_of_mem_tube Dg (g.sectors i).chartFace (g.sectors i).adjacentFace _ (normalizedTubeChart_mem_tube hxd) ⟨P, hP, hPt⟩ hT' with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (sectors_chartFace_ne_adjacentFace i)

theorem scaledLogNorm_conj (z : ℂ) : g.scaledLogNorm (conj z) = g.scaledLogNorm z := by simp only [GluingData.scaledLogNorm, logNorm_conj]
theorem scaledLogNorm_neg (z : ℂ) : g.scaledLogNorm (-z) = g.scaledLogNorm z := by simp only [GluingData.scaledLogNorm, logNorm_neg]
theorem scaledLogNorm_inv (z : ℂ) : g.scaledLogNorm z⁻¹ = -g.scaledLogNorm z := by simp only [GluingData.scaledLogNorm, logNorm_inv, neg_div]

theorem cutoffRadius_inv_le_norm_of_scaledLogNorm_gt (E : GluingHypotheses g) {z : ℂ} (h : 200 < g.scaledLogNorm z) : cutoffRadius⁻¹ ≤ ‖z‖ := by
  have hr := heightUnit_pos E
  have hL := E.cutoffProfileProperties.depth_ge
  have h1 : 200 * g.heightUnit < logNorm z := by
    simp only [GluingData.scaledLogNorm] at h; rwa [lt_div_iff₀ hr] at h
  have h2 : 200 * g.heightUnit ≥ 20000 := by simp only [GluingData.heightUnit]; linarith
  have hz : z ≠ 0 := by
    intro h0; simp [h0, logNorm] at h1; linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h3 : Real.log 100 ≤ 99 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num); linarith
  simp only [cutoffRadius]; norm_num
  by_contra hc; push_neg at hc
  have := Real.log_lt_log hn hc
  simp only [logNorm] at h1; linarith

end SectorGluingInvariance
end MonopoleEquations
