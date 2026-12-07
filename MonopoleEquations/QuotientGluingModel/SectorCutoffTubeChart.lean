import MonopoleEquations.QuotientGluingModel.SectorFacePairs
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GluingClassification
variable {g : GluingData}

lemma normalizedTubeChart_mem_tube {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) : g.normalizedTubeChart D p ∈ tube g.params D :=
  ⟨g.fromNormalized D p, hp.2.2, rfl⟩

lemma exists_inSector_of_mem_tube (i : Fin 6) {u : ComplexTwoSpace} (h1 : u ∈ tube g.params (g.sectors i).adjacentFace)
    (h2 : u ∈ tube g.params (g.sectors i).chartFace) : ∃ κ, g.InSector i u κ := by
  obtain ⟨q, hq, rfl⟩ := h2
  exact ⟨_, h1, q, hq, rfl, rfl⟩

lemma scaledLogNormRadius_eq_norm_logCellCoords (hN : g.TubeNeighborProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (j : Fin 3)
    (hl : g.neighborOffset D j p.2 < 100) {i : Fin 6} {κ : ComplexTwoSpace} (hin : g.InSector i (g.normalizedTubeChart D p) κ) :
    g.scaledLogNormRadius κ = ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖ := by
  obtain ⟨p'', hp'', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq D j p hp hl
  obtain ⟨j', hj', -, hκ⟩ := hN.neighbor_of_normalizedTubeChart_eq D (neighbor D j) (neighbor_ne_self D j).symm p hp p'' hp'' he.symm
  obtain rfl := neighbor_inj D j j' hj'
  unfold GluingData.scaledLogNormRadius
  rw [(hκ i κ hin).2.2]

lemma exists_not_isTorusEnd_of_inSector (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    {i : Fin 6} {κ : ComplexTwoSpace} (hin : g.InSector i (g.normalizedTubeChart D p) κ) :
    ∃ j, isTorusEnd D j = false ∧ g.scaledLogNormRadius κ = ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖ := by
  have hpair := isSectorFacePair_sectors (g := g) i
  have hT' : g.normalizedTubeChart D p ∈ tube g.params (g.sectors i).adjacentFace := hin.1
  have hT0 : g.normalizedTubeChart D p ∈ tube g.params (g.sectors i).chartFace := by
    obtain ⟨q, hq, e, -⟩ := hin.2
    exact ⟨q, hq, e⟩
  rcases hN.eq_or_eq_or_eq_of_mem_tube D (g.sectors i).chartFace (g.sectors i).adjacentFace (g.normalizedTubeChart D p) (normalizedTubeChart_mem_tube hp) hT0 hT' with e | e | e
  · obtain ⟨p'', hp'', he⟩ := exists_normalizedTubeChart_eq_of_mem_tube hS hT'
    have hne : D ≠ (g.sectors i).adjacentFace := by rw [e]; exact ne_of_isSectorFacePair hpair
    obtain ⟨j, hj, -, hκ⟩ := hN.neighbor_of_normalizedTubeChart_eq D _ hne p hp p'' hp'' he.symm
    refine ⟨j, ?_, ?_⟩
    · rw [e] at hj ⊢; exact isTorusEnd_eq_false_of_neighbor_eq_adjacent hpair j hj.symm
    · unfold GluingData.scaledLogNormRadius; rw [(hκ i κ hin).2.2]
  · obtain ⟨p'', hp'', he⟩ := exists_normalizedTubeChart_eq_of_mem_tube hS hT0
    have hne : D ≠ (g.sectors i).chartFace := by rw [e]; exact (ne_of_isSectorFacePair hpair).symm
    obtain ⟨j, hj, -, hκ⟩ := hN.neighbor_of_normalizedTubeChart_eq D _ hne p hp p'' hp'' he.symm
    refine ⟨j, ?_, ?_⟩
    · rw [e] at hj ⊢; exact isTorusEnd_adjacent_eq_false_of_neighbor_eq hpair j hj.symm
    · unfold GluingData.scaledLogNormRadius; rw [(hκ i κ hin).2.2]
  · exact (ne_of_isSectorFacePair hpair e).elim

lemma sectorCutoff_middle (b : Bool) (u : ComplexTwoSpace) : g.sectorCutoff ((.middle, b), u) = (open Classical in
    if h : ∃ κ, ∃ i, g.InSector i u κ then min 1 ((g.scaledLogNormRadius h.choose - 35) / 5) else 1) := by
  unfold GluingData.sectorCutoff
  rw [if_pos rfl]

lemma pos_min_one_sub_div_iff (x : ℝ) : 0 < min 1 ((x - 35) / 5) ↔ 35 < x := by
  rw [lt_min_iff]
  constructor
  · rintro ⟨-, h⟩; linarith [(div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 5)).1 h]
  · intro h; exact ⟨one_pos, div_pos (by linarith) (by norm_num)⟩

lemma sectorCutoff_normalizedTubeChart_pos_iff (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (b : Bool) (D : TubeFace) {p : ComplexTwoSpace}
    (hp : p ∈ g.tubeStrip D 1) : (0 < g.sectorCutoff ((.middle, b), g.normalizedTubeChart D p) ↔
      ∀ j, isTorusEnd D j = false → 35 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖) := by
  have d := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp).1
  have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hp
  have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hp
  rw [sectorCutoff_middle]
  by_cases hex : ∃ κ, ∃ i, g.InSector i (g.normalizedTubeChart D p) κ
  · rw [dif_pos hex, pos_min_one_sub_div_iff]
    have hin := hex.choose_spec.choose_spec
    constructor
    · intro hpos j hj
      by_cases hl : g.neighborOffset D j p.2 < 100
      · rw [← scaledLogNormRadius_eq_norm_logCellCoords hN d j hl hin]; exact hpos
      · exact lt_norm_logCellCoords_of_not_isTorusEnd D j hj l0 l1 (not_lt.mp hl)
    · intro hall
      obtain ⟨j, hj, e⟩ := exists_not_isTorusEnd_of_inSector hS hN d hin
      rw [e]; exact hall j hj
  · rw [dif_neg hex]
    simp only [zero_lt_one, true_iff]
    intro j hj
    by_cases hl : g.neighborOffset D j p.2 < 100
    · exfalso
      obtain ⟨p'', hp'', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq D j p d hl
      obtain ⟨i, hi⟩ := exists_sector_of_not_isTorusEnd (g := g) D j hj
      apply hex
      obtain ⟨κ, hκ⟩ : ∃ κ, g.InSector i (g.normalizedTubeChart D p) κ := by
        rcases hi with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · refine exists_inSector_of_mem_tube i ?_ ?_
          · rw [e2, ← he]; exact normalizedTubeChart_mem_tube hp''
          · rw [e1]; exact normalizedTubeChart_mem_tube d
        · refine exists_inSector_of_mem_tube i ?_ ?_
          · rw [e1]; exact normalizedTubeChart_mem_tube d
          · rw [e2, ← he]; exact normalizedTubeChart_mem_tube hp''
      exact ⟨κ, i, hκ⟩
    · exact lt_norm_logCellCoords_of_not_isTorusEnd D j hj l0 l1 (not_lt.mp hl)

end GluingClassification
end MonopoleEquations.BubbleGluing
