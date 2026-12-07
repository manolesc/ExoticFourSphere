import MonopoleEquations.QuotientGluingModel.SectorNeighborBounds
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorMembership
open MonopoleEquations.BubbleGluing

theorem mem_setOfLogRadiusGe_zero_iff {g : GluingData} (N : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (D : TubeFace) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0)
    (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1) (hl : g.scaledLogNorm p.1 < 50) :
    (p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.setOfLogRadiusGe 0 ↔
      0 ≤ g.scaledLogNorm p.1 ∧ ∀ j, 0 ≤ neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) := by
  constructor
  · rintro ⟨hp, -, hP⟩
    have h0 : 0 ≤ g.scaledLogNorm p.1 := hP D p hp rfl
    refine ⟨h0, fun j => ?_⟩
    rcases lt_or_ge (g.neighborOffset D j p.2) 100 with he | he
    · obtain ⟨p', hp', e⟩ := N.exists_normalizedTubeChart_neighbor_eq D j p hp he
      obtain ⟨j', hj, l, -⟩ := N.neighbor_of_normalizedTubeChart_eq D (neighbor D j) (neighbor_ne_self D j).symm p hp p' hp' e.symm
      obtain rfl := neighbor_injective D j j' hj
      rw [← l]; exact hP _ p' hp' e
    · exact neighborLogRadius_nonneg_of_hundred_le D j h0 hl he
  · rintro ⟨h0, hn⟩
    have hp : p ∈ g.normalizedTubeDomain D :=
      N.mem_normalizedTubeDomain_of_bounds D p h1 h2 h3 (abs_lt.2 ⟨by linarith, hl⟩) fun j => neg_hundred_lt_of_neighborLogRadius_nonneg D j h0 hl (hn j)
    refine ⟨hp, S.mapsTo_normalizedTubeChart D hp, fun D' p' hp' e => ?_⟩
    by_cases hD : D = D'
    · subst hD
      rw [S.injOn_normalizedTubeChart D hp' hp e]; exact h0
    · obtain ⟨j, rfl, l, -⟩ := N.neighbor_of_normalizedTubeChart_eq D D' hD p hp p' hp' e.symm
      rw [l]; exact hn j

theorem scaledLogNormRadius_eq_norm_logCellCoords {g : GluingData} (N : g.TubeNeighborProperties) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) (j : Fin 3) (p' : ComplexTwoSpace)
    (hp' : p' ∈ g.normalizedTubeDomain (neighbor D j)) (e : g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p) :
    ∀ i κ, g.InSector i (g.normalizedTubeChart D p) κ → g.scaledLogNormRadius κ = ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖ := by
  intro i κ hs
  obtain ⟨j', hj, -, hk⟩ := N.neighbor_of_normalizedTubeChart_eq D (neighbor D j) (neighbor_ne_self D j).symm p hp p' hp' e.symm
  obtain rfl := neighbor_injective D j j' hj
  obtain ⟨-, -, hκ⟩ := hk i κ hs
  show ‖((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)‖ = _
  rw [hκ]

theorem exists_inSector_of_cutLevel_ne_zero (g : GluingData) (D : TubeFace) (j : Fin 3) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) (hl : cutLevel D j ≠ 0)
    (p' : ComplexTwoSpace) (hp' : p' ∈ g.normalizedTubeDomain (neighbor D j)) (e : g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p) :
    ∃ i κ, g.InSector i (g.normalizedTubeChart D p) κ := by
  obtain ⟨i, h | h⟩ := exists_sectorJoinsNeighbor_of_cutLevel_ne_zero g D j hl
  · refine ⟨i, (g.sectors i).chart (g.fromNormalized D p), ?_, g.fromNormalized D p, ?_, ?_, rfl⟩
    · rw [h.2]; exact ⟨g.fromNormalized _ p', hp'.2.2, e⟩
    · rw [h.1]; exact hp.2.2
    · rw [h.1]; rfl
  · refine ⟨i, (g.sectors i).chart (g.fromNormalized (neighbor D j) p'), ?_, g.fromNormalized (neighbor D j) p', ?_, ?_, rfl⟩
    · rw [h.1]; exact ⟨g.fromNormalized D p, hp.2.2, rfl⟩
    · rw [h.2]; exact hp'.2.2
    · rw [h.2]; exact e

theorem exists_cutLevel_ne_zero_of_inSector {g : GluingData} (N : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (i : Fin 6) (κ : ComplexTwoSpace) (hs : g.InSector i (g.normalizedTubeChart D p) κ) :
    ∃ j, cutLevel D j ≠ 0 ∧ g.scaledLogNormRadius κ = ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖ := by
  obtain ⟨hT', q, hq, eq, -⟩ := id hs
  have hT : g.normalizedTubeChart D p ∈ tube g.params (g.sectors i).chartFace := ⟨q, hq, eq⟩
  have key : ∀ D'', D'' ≠ D → g.normalizedTubeChart D p ∈ tube g.params D'' →
      ((g.sectors i).chartFace = D ∧ (g.sectors i).adjacentFace = D'') ∨ ((g.sectors i).adjacentFace = D ∧ (g.sectors i).chartFace = D'') →
      ∃ j, cutLevel D j ≠ 0 ∧ g.scaledLogNormRadius κ = ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖ := by
    intro D'' hne hT'' hpair
    rw [← S.image_normalizedTubeChart] at hT''
    obtain ⟨p'', hp'', e''⟩ := hT''
    obtain ⟨j, rfl, -, -⟩ := N.neighbor_of_normalizedTubeChart_eq D D'' hne.symm p hp p'' hp'' e''.symm
    exact ⟨j, cutLevel_ne_zero_of_sectorJoinsNeighbor g D j i hpair, scaledLogNormRadius_eq_norm_logCellCoords N D p hp j p'' hp'' e'' i κ hs⟩
  rcases N.eq_or_eq_or_eq_of_mem_tube D (g.sectors i).chartFace (g.sectors i).adjacentFace (g.normalizedTubeChart D p) ⟨g.fromNormalized D p, hp.2.2, rfl⟩ hT hT'
    with h | h | h
  · exact key _ (fun c => chartFace_sectors_ne_adjacentFace g i (h.symm.trans c.symm)) hT' (Or.inl ⟨h.symm, rfl⟩)
  · exact key _ (fun c => chartFace_sectors_ne_adjacentFace g i (c.trans h)) hT (Or.inr ⟨h.symm, rfl⟩)
  · exact absurd h (chartFace_sectors_ne_adjacentFace g i)

end MonopoleEquations.SectorMembership

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.SectorMembership

theorem tubeCoordMembership [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold] : TubeCoordMembership := by
  intro g hg D p h1 h2 h3
  have N := (Fact.out : NeighborPropertiesHold) g hg
  have S := (Fact.out : TubeStripPropertiesHold) g hg
  refine ⟨mem_setOfLogRadiusGe_zero_iff N S D p h1 h2 h3, fun hn => ?_, fun h0 hl1 hn hl => ?_⟩
  · have hz : g.scaledLogNorm p.1 = 0 := by simp [GluingData.scaledLogNorm, logNorm, hn]
    have hM := mem_setOfLogRadiusGe_zero_iff N S D p h1 h2 h3 (by rw [hz]; norm_num)
    rw [hz] at hM
    constructor
    · rintro ⟨hp, hPP, hc⟩
      have hn0 := (hM.1 ⟨hp, hPP⟩).2
      intro j
      have he0 : 0 ≤ g.neighborOffset D j p.2 := nonneg_of_neighborLogRadius_zero_nonneg D j (hn0 j)
      by_cases hlo : cutLevel D j = 0
      · rw [hlo]; exact he0
      rcases lt_or_ge (g.neighborOffset D j p.2) 100 with he | he
      · obtain ⟨p', hp', e⟩ := N.exists_normalizedTubeChart_neighbor_eq D j p hp he
        obtain ⟨i, κ, hs⟩ := exists_inSector_of_cutLevel_ne_zero g D j p hp hlo p' hp' e
        have hk := scaledLogNormRadius_eq_norm_logCellCoords N D p hp j p' hp' e i κ hs
        rw [hz] at hk
        exact (thirtyFive_le_norm_logCellCoords_zero_iff D j he0 hlo).1 (hk ▸ hc i κ hs)
      · linarith [cutLevel_le_seventy D j]
    · intro hlo
      have he0 : ∀ j, 0 ≤ g.neighborOffset D j p.2 := fun j => le_trans (cutLevel_nonneg D j) (hlo j)
      obtain ⟨hp, hPP⟩ := hM.2 ⟨le_refl 0, fun j => neighborLogRadius_zero_nonneg D j (he0 j)⟩
      refine ⟨hp, hPP, fun i κ hs => ?_⟩
      obtain ⟨j, hl0, hk⟩ := exists_cutLevel_ne_zero_of_inSector N S D p hp i κ hs
      rw [hk, hz]; exact (thirtyFive_le_norm_logCellCoords_zero_iff D j (he0 j) hl0).2 (hlo j)
  · obtain ⟨hp, hPP⟩ := (mem_setOfLogRadiusGe_zero_iff N S D p h1 h2 h3 (by linarith)).2 ⟨h0, hn⟩
    refine ⟨hp, hPP, fun i κ hs => ?_⟩
    obtain ⟨j, hl0, hk⟩ := exists_cutLevel_ne_zero_of_inSector N S D p hp i κ hs
    rw [hk]
    rcases hl j with c | c
    · exact absurd c hl0
    · exact thirtyFive_le_norm_logCellCoords_of_le_one D j h0 hl1 c hl0

instance instFactTubeCoordMembership [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold] : Fact TubeCoordMembership :=
  ⟨tubeCoordMembership⟩

end MonopoleEquations.BubbleGluing
