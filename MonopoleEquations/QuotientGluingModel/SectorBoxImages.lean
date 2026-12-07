import MonopoleEquations.QuotientGluingModel.SectorBoxHomology
open scoped Topology
open Set Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorBoxDecomposition

variable {g : GluingData} (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (hR : g.FromNormalizedProperties)
include hS hN hR

lemma scaledLogNormRadius_eq_and_exists_of_inSector {i : Fin 6} {u κ : ComplexTwoSpace} (h : g.InSector i u κ) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain (sectorVerticalFace i))
    (hu : g.normalizedTubeChart (sectorVerticalFace i) p = u) :
    g.scaledLogNormRadius κ = ‖logCellCoords (sectorVerticalFace i) (sectorEndIndex i) (g.scaledLogNorm p.1) (g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2)‖ ∧
    ∃ p' ∈ g.normalizedTubeDomain (sectorOtherFace i), g.normalizedTubeChart (sectorOtherFace i) p' = u ∧
      g.scaledLogNorm p'.1 = neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) (g.scaledLogNorm p.1) (g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2) := by
  have hT := h.1
  rw [(sectors_chartFace_and_adjacentFace g i).2, ← hS.image_normalizedTubeChart] at hT
  obtain ⟨p', hp', e'⟩ := hT
  obtain ⟨j, hj, hl, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq (sectorVerticalFace i) (sectorOtherFace i) (sectorVerticalFace_ne_sectorOtherFace i) p hp p' hp' (hu.trans e'.symm)
  have := eq_sectorEndIndex_of_neighbor_eq i j hj.symm
  subst this
  obtain ⟨-, -, hk'⟩ := hk i κ (hu ▸ h)
  refine ⟨?_, p', hp', e', hl⟩
  show ‖((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)‖ = _
  rw [hk']

omit hS hN in
lemma exists_mem_normalizedTubeDomain_of_inSector {i : Fin 6} {u κ : ComplexTwoSpace} (h : g.InSector i u κ) :
    ∃ p ∈ g.normalizedTubeDomain (sectorVerticalFace i), g.normalizedTubeChart (sectorVerticalFace i) p = u := by
  obtain ⟨-, p0, hp0, e, -⟩ := h
  rw [(sectors_chartFace_and_adjacentFace g i).1] at hp0 e
  obtain ⟨p, hp, ep⟩ := hR.exists_fromNormalized_eq (sectorVerticalFace i) p0 hp0
  exact ⟨p, hp, by simp only [GluingData.normalizedTubeChart, ep, e]⟩

omit hR in
lemma inSector_of_mem_sectorBox {i : Fin 6} {p : ComplexTwoSpace} (hp : p ∈ sectorBox g i) :
    g.InSector i (g.normalizedTubeChart (sectorVerticalFace i) p) ((g.sectors i).chart (g.fromNormalized (sectorVerticalFace i) p)) := by
  obtain ⟨hd, -, -, -, e2⟩ := mem_normalizedTubeDomain_and_bounds_of_mem_sectorBox hS hN hp
  refine ⟨?_, g.fromNormalized (sectorVerticalFace i) p, ?_, ?_, rfl⟩
  · rw [(sectors_chartFace_and_adjacentFace g i).2]
    obtain ⟨p', hp', e⟩ := hN.exists_normalizedTubeChart_neighbor_eq (sectorVerticalFace i) (sectorEndIndex i) p hd (by linarith)
    rw [neighbor_sectorEndIndex] at hp' e
    rw [← hS.image_normalizedTubeChart]
    exact ⟨p', hp', e⟩
  · rw [(sectors_chartFace_and_adjacentFace g i).1]; exact hd.2.2
  · rw [(sectors_chartFace_and_adjacentFace g i).1]; rfl

omit hS hR in
lemma mem_tube_of_inSector {i : Fin 6} {u κ : ComplexTwoSpace} (h : g.InSector i u κ) :
    u ∈ tube g.params (sectorVerticalFace i) ∧ u ∈ tube g.params (sectorOtherFace i) := by
  obtain ⟨hT, p0, hp0, e, -⟩ := h
  rw [(sectors_chartFace_and_adjacentFace g i).1] at hp0 e
  rw [(sectors_chartFace_and_adjacentFace g i).2] at hT
  exact ⟨⟨p0, hp0, e⟩, hT⟩

omit hS hR in
lemma eq_of_mem_four_tubes {i i' : Fin 6} {u : ComplexTwoSpace} (h1 : u ∈ tube g.params (sectorVerticalFace i)) (h2 : u ∈ tube g.params (sectorOtherFace i))
    (h3 : u ∈ tube g.params (sectorVerticalFace i')) (h4 : u ∈ tube g.params (sectorOtherFace i')) : i = i' := by
  have a := hN.eq_or_eq_or_eq_of_mem_tube (sectorVerticalFace i) (sectorOtherFace i) (sectorVerticalFace i') u h1 h2 h3
  have b := hN.eq_or_eq_or_eq_of_mem_tube (sectorVerticalFace i) (sectorOtherFace i) (sectorOtherFace i') u h1 h2 h4
  have n := sectorVerticalFace_ne_sectorOtherFace i
  exact eq_of_sectorFaces_overlap i i' (by tauto) (by tauto)

lemma scaledLogNormRadius_eq_of_inSector {i i' : Fin 6} {u κ κ' : ComplexTwoSpace} (h : g.InSector i u κ) (h' : g.InSector i' u κ') :
    g.scaledLogNormRadius κ = g.scaledLogNormRadius κ' := by
  have hi : i = i' := by
    have a := mem_tube_of_inSector hN h
    have b := mem_tube_of_inSector hN h'
    exact eq_of_mem_four_tubes hN a.1 a.2 b.1 b.2
  subst hi
  obtain ⟨p, hp, e⟩ := exists_mem_normalizedTubeDomain_of_inSector hR h
  rw [(scaledLogNormRadius_eq_and_exists_of_inSector hS hN hR h hp e).1, (scaledLogNormRadius_eq_and_exists_of_inSector hS hN hR h' hp e).1]

omit hN hR in
lemma scaledLogNorm_pos_of_mem_positiveLogRadiusLocus {u : ComplexTwoSpace} (hu : u ∈ g.positiveLogRadiusLocus) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (e : g.normalizedTubeChart D p = u) : 0 < g.scaledLogNorm p.1 := by
  have := hu.2 D
  rw [← e, hS.truncLogRadius_normalizedTubeChart D 1 p hp] at this
  exact (lt_min_iff.1 this).1

lemma exists_mem_sectorBox_of_inSector {i : Fin 6} {u κ : ComplexTwoSpace} (hu : u ∈ g.positiveLogRadiusLocus) (h : g.InSector i u κ) (hk : g.scaledLogNormRadius κ < 38) :
    ∃ p ∈ sectorBox g i, g.normalizedTubeChart (sectorVerticalFace i) p = u ∧
      g.scaledLogNormRadius κ = ‖logCellCoords (sectorVerticalFace i) (sectorEndIndex i) (g.scaledLogNorm p.1) (g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2)‖ := by
  obtain ⟨p, hp, e⟩ := exists_mem_normalizedTubeDomain_of_inSector hR h
  obtain ⟨hk', p', hp', e', hl⟩ := scaledLogNormRadius_eq_and_exists_of_inSector hS hN hR h hp e
  have l1 := scaledLogNorm_pos_of_mem_positiveLogRadiusLocus hS hu hp e
  have l2 := scaledLogNorm_pos_of_mem_positiveLogRadiusLocus hS hu hp' e'
  refine ⟨p, ⟨hR.fst_ne_zero_of_mem_normalizedTubeDomain _ p hp, hp.1, hp.2.1, l1, hl ▸ l2, hk' ▸ hk⟩, e, hk'⟩

omit hR in
lemma image_sectorBox_subset_positiveLogRadiusLocus (i : Fin 6) : g.normalizedTubeChart (sectorVerticalFace i) '' sectorBox g i ⊆ g.positiveLogRadiusLocus := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hd, far, -, -, -⟩ := mem_normalizedTubeDomain_and_bounds_of_mem_sectorBox hS hN hp
  refine ⟨hS.mapsTo_normalizedTubeChart _ hd, fun D => ?_⟩
  by_cases hD : D = sectorVerticalFace i
  · subst hD; rw [hS.truncLogRadius_normalizedTubeChart _ 1 p hd]; exact lt_min hp.2.2.2.1 one_pos
  · by_cases hT : g.normalizedTubeChart (sectorVerticalFace i) p ∈ tube g.params D
    · rw [← hS.image_normalizedTubeChart] at hT
      obtain ⟨q, hq, e⟩ := hT
      obtain ⟨j, -, hl, -⟩ := hN.neighbor_of_normalizedTubeChart_eq (sectorVerticalFace i) D (Ne.symm hD) p hd q hq e.symm
      rw [← e, hS.truncLogRadius_normalizedTubeChart D 1 q hq, hl]
      refine lt_min ?_ one_pos
      by_cases hj : j = sectorEndIndex i
      · subst hj; exact hp.2.2.2.2.1
      · exact neighborLogRadius_pos_of_le i j hp.2.2.2.1 (far j hj)
    · rw [hS.truncLogRadius_of_not_mem_tube D 1 _ hT]; exact one_pos

lemma mem_iUnion_image_cellClosedDisc_iff {u : ComplexTwoSpace} (hu : u ∈ g.positiveLogRadiusLocus) :
    u ∈ (⋃ i, g.normalizedTubeChart (sectorVerticalFace i) '' cellClosedDisc g i) ↔ ∃ i κ, g.InSector i u κ ∧ g.scaledLogNormRadius κ ≤ 35 := by
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, p, ⟨hpS, hz⟩, rfl⟩
    have h := inSector_of_mem_sectorBox hS hN hpS
    refine ⟨i, _, h, ?_⟩
    rw [(scaledLogNormRadius_eq_and_exists_of_inSector hS hN hR h (mem_normalizedTubeDomain_and_bounds_of_mem_sectorBox hS hN hpS).1 rfl).1]; exact hz
  · rintro ⟨i, κ, h, hk⟩
    obtain ⟨p, hp, e, hk'⟩ := exists_mem_sectorBox_of_inSector hS hN hR hu h (by linarith)
    exact mem_iUnion.2 ⟨i, p, ⟨hp, hk' ▸ hk⟩, e⟩

lemma sectorCutoff_middle_pos_iff (u : ComplexTwoSpace) :
    0 < g.sectorCutoff ((.middle, true), u) ↔ ∀ i κ, g.InSector i u κ → 35 < g.scaledLogNormRadius κ := by
  unfold GluingData.sectorCutoff
  rw [if_pos rfl]
  split_ifs with h
  · obtain ⟨i0, hi0⟩ := h.choose_spec
    constructor
    · intro hpos i κ hκ
      rw [scaledLogNormRadius_eq_of_inSector hS hN hR hκ hi0]
      have := (lt_min_iff.1 hpos).2
      linarith [(div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 5)).1 this]
    · intro H
      exact lt_min one_pos (div_pos (sub_pos.2 (H i0 _ hi0)) (by norm_num))
  · exact ⟨fun _ i κ hκ => absurd ⟨κ, i, hκ⟩ h, fun _ => one_pos⟩

omit hS hN hR in
lemma pairGluingCutoff_middle_eq (u : ComplexTwoSpace) : g.pairGluingCutoff ((.middle, true), u) =
    min (min (g.truncLogRadius .horizontal 1 u) (g.truncLogRadius .horizontalNegDeck 1 u)) (min (g.truncLogRadius .verticalInvDeck 1 u) (g.truncLogRadius .vertical 1 u)) := if_pos rfl
omit hS hN hR in
lemma foldCutoff_middle_eq (u : ComplexTwoSpace) : g.foldCutoff ((.middle, true), u) =
    min (min (g.truncLogRadius .verticalDeck 1 u) (g.truncLogRadius .verticalInv 1 u)) (min (g.truncLogRadius .horizontalNeg 1 u) (g.truncLogRadius .horizontalDeck 1 u)) := if_pos rfl

lemma mem_positiveCutoffLocus_iff (u : ComplexTwoSpace) : u ∈ g.positiveCutoffLocus ↔ u ∈ g.positiveLogRadiusLocus ∧ u ∉ ⋃ i, g.normalizedTubeChart (sectorVerticalFace i) '' cellClosedDisc g i := by
  constructor
  · rintro ⟨hM, a1, a2, a3⟩
    rw [pairGluingCutoff_middle_eq] at a1; rw [foldCutoff_middle_eq] at a2
    simp only [lt_min_iff] at a1 a2
    have hP : u ∈ g.positiveLogRadiusLocus := ⟨hM.1, fun D => by cases D <;> tauto⟩
    refine ⟨hP, fun hi => ?_⟩
    obtain ⟨i, κ, hκ, hk⟩ := (mem_iUnion_image_cellClosedDisc_iff hS hN hR hP).1 hi
    linarith [(sectorCutoff_middle_pos_iff hS hN hR u).1 a3 i κ hκ]
  · rintro ⟨hP, hn⟩
    have hall : ∀ i κ, g.InSector i u κ → 35 < g.scaledLogNormRadius κ := by
      intro i κ hκ
      by_contra hc; push Not at hc
      exact hn ((mem_iUnion_image_cellClosedDisc_iff hS hN hR hP).2 ⟨i, κ, hκ, hc⟩)
    refine ⟨⟨hP.1, fun D p hp e => by linarith [scaledLogNorm_pos_of_mem_positiveLogRadiusLocus hS hP hp e],
      fun i κ hκ => by linarith [hall i κ hκ]⟩, ?_, ?_, (sectorCutoff_middle_pos_iff hS hN hR u).2 hall⟩
    · rw [pairGluingCutoff_middle_eq]; exact lt_min (lt_min (hP.2 _) (hP.2 _)) (lt_min (hP.2 _) (hP.2 _))
    · rw [foldCutoff_middle_eq]; exact lt_min (lt_min (hP.2 _) (hP.2 _)) (lt_min (hP.2 _) (hP.2 _))

lemma positiveCutoffLocus_eq_diff : g.positiveCutoffLocus = g.positiveLogRadiusLocus \ ⋃ i, g.normalizedTubeChart (sectorVerticalFace i) '' cellClosedDisc g i := by
  ext u; rw [mem_positiveCutoffLocus_iff hS hN hR, Set.mem_sdiff]

lemma positiveLogRadiusLocus_eq_union : g.positiveLogRadiusLocus = (g.positiveLogRadiusLocus ∩ g.middleDomain) ∪ ⋃ i, g.normalizedTubeChart (sectorVerticalFace i) '' sectorBox g i := by
  ext u
  constructor
  · intro hu
    by_cases hM : u ∈ g.middleDomain
    · exact Or.inl ⟨hu, hM⟩
    · right
      have : ¬ ∀ i κ, g.InSector i u κ → 30 < g.scaledLogNormRadius κ := fun H =>
        hM ⟨hu.1, fun D p hp e => by linarith [scaledLogNorm_pos_of_mem_positiveLogRadiusLocus hS hu hp e], H⟩
      push Not at this
      obtain ⟨i, κ, hκ, hk⟩ := this
      obtain ⟨p, hp, e, -⟩ := exists_mem_sectorBox_of_inSector hS hN hR hu hκ (by linarith)
      exact mem_iUnion.2 ⟨i, p, hp, e⟩
  · rintro (h | h)
    · exact h.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact image_sectorBox_subset_positiveLogRadiusLocus hS hN i hi

lemma disjoint_image_sectorBox (i i' : Fin 6) (hii : i ≠ i') :
    Disjoint (g.normalizedTubeChart (sectorVerticalFace i) '' sectorBox g i) (g.normalizedTubeChart (sectorVerticalFace i') '' sectorBox g i') := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have a := mem_tube_of_inSector hN (inSector_of_mem_sectorBox hS hN hp)
  have b := mem_tube_of_inSector hN (inSector_of_mem_sectorBox hS hN hq)
  rw [e] at b
  exact hii (eq_of_mem_four_tubes hN a.1 a.2 b.1 b.2)

end MonopoleEquations.SectorBoxDecomposition
