import MonopoleEquations.QuotientGluingModel.SectorBox
open scoped Topology
open Set Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorBoxDecomposition

lemma hasFiniteHomology_of_eq_empty (hB : AlternatingRankSumBasicProperties) {Y : Type} [TopologicalSpace Y] (s : Set Y) (h : s = ∅) :
    HasFiniteHomology ↥s := by
  subst h
  obtain ⟨d, hd, -⟩ := hB.2.2.2.2.2 ↥(∅ : Set Y)
  exact ⟨d, hd⟩

lemma hasFiniteHomology_of_convex (hB : AlternatingRankSumBasicProperties) {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) : HasFiniteHomology ↥s := by
  rcases s.eq_empty_or_nonempty with h | hne
  · exact hasFiniteHomology_of_eq_empty hB s h
  · have := hs.contractibleSpace hne
    obtain ⟨d, hd, -⟩ := hB.2.2.2.2.1 ↥s
    exact ⟨d, hd⟩

def endRadialSet (i : Fin 6) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2 ∧ ‖logCellCoords (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2‖ < 38}
def sectorEndRegion (i : Fin 6) (j : Fin 3) : Set (ℝ × ℝ) :=
  if j = sectorEndIndex i then endRadialSet i ∪ {z | 79 < z.2} else {z | -100 < z.2}
def sectorEndFarRegion (i : Fin 6) (j : Fin 3) : Set (ℝ × ℝ) :=
  if j = sectorEndIndex i then {z | 79 < z.2} else {z | -100 < z.2}
def intervalZeroFifty : Set ℝ := Ioo 0 50

lemma endRadialSet_eq (i : Fin 6) : endRadialSet i = {z : ℝ × ℝ | 0 < z.1} ∩ {z : ℝ × ℝ | 0 < neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2} ∩
      {z : ℝ × ℝ | ‖logCellCoords (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2‖ < 38} := by
  ext z; simp [endRadialSet, and_assoc]

lemma isOpen_endRadialSet (i : Fin 6) : IsOpen (endRadialSet i) := by
  rw [endRadialSet_eq]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_neighborLogRadius i))).inter
    (isOpen_lt (continuous_norm.comp (continuous_logCellCoords i)) continuous_const)

lemma isLinearMap_fst : IsLinearMap ℝ (fun z : ℝ × ℝ => z.1) := (LinearMap.fst ℝ ℝ ℝ).isLinear
lemma isLinearMap_snd : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2) := (LinearMap.snd ℝ ℝ ℝ).isLinear

lemma convex_endRadialSet (i : Fin 6) : Convex ℝ (endRadialSet i) := by
  have h1 : Convex ℝ {z : ℝ × ℝ | 0 < z.1} := convex_halfSpace_gt isLinearMap_fst 0
  have h2 : Convex ℝ {z : ℝ × ℝ | 0 < neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2} := convex_halfSpace_gt (isLinearMap_neighborLogRadius i) 0
  have h3 : Convex ℝ ((fun z : ℝ × ℝ => logCellCoords (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2) ⁻¹' Metric.ball 0 38) :=
    (convex_ball 0 38).is_linear_preimage (isLinearMap_logCellCoords i)
  have e : endRadialSet i = {z : ℝ × ℝ | 0 < z.1} ∩ {z : ℝ × ℝ | 0 < neighborLogRadius (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2} ∩
      ((fun z : ℝ × ℝ => logCellCoords (sectorVerticalFace i) (sectorEndIndex i) z.1 z.2) ⁻¹' Metric.ball 0 38) := by
    rw [endRadialSet_eq]; ext z; simp
  rw [e]; exact (h1.inter h2).inter h3

lemma fst_lt_and_snd_mem_of_mem_endRadialSet (i : Fin 6) {z : ℝ × ℝ} (h : z ∈ endRadialSet i) : z.1 < 50 ∧ -40 < z.2 ∧ z.2 < 79 :=
  bounds_of_neighborLogRadius_pos_of_norm_logCellCoords_lt i h.1 h.2.1 h.2.2

lemma hasFiniteHomology_sectorEndRegion_inter (hB : AlternatingRankSumBasicProperties) (hMV : AlternatingRankSumOpenUnionFormula) (i : Fin 6) (j : Fin 3) :
    HasFiniteHomology ↥(sectorEndRegion i j ∩ intervalZeroFifty ×ˢ Iio 90) := by
  by_cases hj : j = sectorEndIndex i
  · rw [sectorEndRegion, if_pos hj]
    have hP : IsOpen (intervalZeroFifty ×ˢ Iio (90 : ℝ)) := isOpen_Ioo.prod isOpen_Iio
    have cP : Convex ℝ (intervalZeroFifty ×ˢ Iio (90 : ℝ)) := (convex_Ioo 0 50).prod (convex_Iio 90)
    have o1 : IsOpen (endRadialSet i ∩ intervalZeroFifty ×ˢ Iio 90) := (isOpen_endRadialSet i).inter hP
    have o2 : IsOpen ({z : ℝ × ℝ | 79 < z.2} ∩ intervalZeroFifty ×ˢ Iio 90) :=
      (isOpen_lt continuous_const continuous_snd).inter hP
    have c2 : Convex ℝ {z : ℝ × ℝ | 79 < z.2} := convex_halfSpace_gt isLinearMap_snd 79
    obtain ⟨a, ha⟩ := hB.1 _ (hasFiniteHomology_of_convex hB ((convex_endRadialSet i).inter cP))
    obtain ⟨b, hb⟩ := hB.1 _ (hasFiniteHomology_of_convex hB (c2.inter cP))
    have hE : (endRadialSet i ∩ intervalZeroFifty ×ˢ Iio 90) ∩ ({z : ℝ × ℝ | 79 < z.2} ∩ intervalZeroFifty ×ˢ Iio 90) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h, -⟩, h', -⟩
      linarith [(fst_lt_and_snd_mem_of_mem_endRadialSet i h).2.2]
    obtain ⟨c, hc⟩ := hB.1 _ (hasFiniteHomology_of_eq_empty hB _ hE)
    have hU := (hMV (ℝ × ℝ) _ _ o1 o2).1 a b c ha hb hc
    rw [← union_inter_distrib_right] at hU
    exact ⟨hU.choose, hU.choose_spec.1⟩
  · rw [sectorEndRegion, if_neg hj]
    exact hasFiniteHomology_of_convex hB ((convex_halfSpace_gt isLinearMap_snd (-100)).inter
      ((convex_Ioo 0 50).prod (convex_Iio 90)))

lemma hasFiniteHomology_sectorEndFarRegion_inter (hB : AlternatingRankSumBasicProperties) (i : Fin 6) (j : Fin 3) : HasFiniteHomology ↥(sectorEndFarRegion i j ∩ intervalZeroFifty ×ˢ Iio 90) := by
  by_cases hj : j = sectorEndIndex i
  · rw [sectorEndFarRegion, if_pos hj]
    exact hasFiniteHomology_of_convex hB ((convex_halfSpace_gt isLinearMap_snd 79).inter
      ((convex_Ioo 0 50).prod (convex_Iio 90)))
  · rw [sectorEndFarRegion, if_neg hj]
    exact hasFiniteHomology_of_convex hB ((convex_halfSpace_gt isLinearMap_snd (-100)).inter
      ((convex_Ioo 0 50).prod (convex_Iio 90)))

lemma isRotationInvariant_isOpen_hasFiniteHomology_radialRegion {g : GluingData} (hg : g.IsAdmissible) (hBF : RadialRegionFiniteHomology) (hB : AlternatingRankSumBasicProperties) (hMV : AlternatingRankSumOpenUnionFormula) (i : Fin 6) :
    IsRotationInvariant (g.radialRegion (sectorVerticalFace i) intervalZeroFifty (sectorEndRegion i)) ∧ IsOpen (g.radialRegion (sectorVerticalFace i) intervalZeroFifty (sectorEndRegion i)) ∧
      HasFiniteHomology ↥(g.radialRegion (sectorVerticalFace i) intervalZeroFifty (sectorEndRegion i)) := by
  refine hBF g hg (sectorVerticalFace i) intervalZeroFifty (sectorEndRegion i) isOpen_Ioo (convex_Ioo 0 50)
    (fun x hx => ⟨by linarith [hx.1], hx.2⟩) (fun j => ?_) (fun j z hz => ?_)
    (fun j ρ _ r hr => ?_) (hasFiniteHomology_sectorEndRegion_inter hB hMV i)
  · unfold sectorEndRegion; split_ifs
    · exact (isOpen_endRadialSet i).union (isOpen_lt continuous_const continuous_snd)
    · exact isOpen_lt continuous_const continuous_snd
  · unfold sectorEndRegion at hz; split_ifs at hz
    · rcases hz with h | h
      · linarith [(fst_lt_and_snd_mem_of_mem_endRadialSet i h).2.1]
      · exact lt_trans (by norm_num) h
    · exact hz
  · unfold sectorEndRegion; split_ifs
    · exact Or.inr (show (79 : ℝ) < r by linarith)
    · show (-100 : ℝ) < r; linarith

lemma isOpen_radialRegion_sectorEndFarRegion {g : GluingData} (hg : g.IsAdmissible) (hBF : RadialRegionFiniteHomology) (hB : AlternatingRankSumBasicProperties) (i : Fin 6) :
    IsOpen (g.radialRegion (sectorVerticalFace i) intervalZeroFifty (sectorEndFarRegion i)) := by
  refine (hBF g hg (sectorVerticalFace i) intervalZeroFifty (sectorEndFarRegion i) isOpen_Ioo (convex_Ioo 0 50)
    (fun x hx => ⟨by linarith [hx.1], hx.2⟩) (fun j => ?_) (fun j z hz => ?_)
    (fun j ρ _ r hr => ?_) (hasFiniteHomology_sectorEndFarRegion_inter hB i)).2.1
  · unfold sectorEndFarRegion; split_ifs <;> exact isOpen_lt continuous_const continuous_snd
  · unfold sectorEndFarRegion at hz; split_ifs at hz
    · exact lt_trans (by norm_num) hz
    · exact hz
  · unfold sectorEndFarRegion; split_ifs
    · show (79 : ℝ) < r; linarith
    · show (-100 : ℝ) < r; linarith

lemma radialRegion_sectorEndRegion_eq_union {g : GluingData} (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (hR : g.FromNormalizedProperties) (i : Fin 6) :
    g.radialRegion (sectorVerticalFace i) intervalZeroFifty (sectorEndRegion i) = sectorBox g i ∪ g.radialRegion (sectorVerticalFace i) intervalZeroFifty (sectorEndFarRegion i) := by
  ext p
  constructor
  · rintro ⟨hp, hI, hQ⟩
    have h0 := hQ (sectorEndIndex i)
    simp only [sectorEndRegion] at h0
    rcases h0 with h | h
    · left
      exact ⟨hR.fst_ne_zero_of_mem_normalizedTubeDomain _ p hp, hp.1, hp.2.1, h.1, h.2.1, h.2.2⟩
    · right
      refine ⟨hp, hI, fun j => ?_⟩
      have := hQ j
      unfold sectorEndRegion at this; unfold sectorEndFarRegion
      split_ifs with hj
      · subst hj; exact h
      · rw [if_neg hj] at this; exact this
  · rintro (hp | ⟨hp, hI, hQ⟩)
    · obtain ⟨hd, far, l50, e1, e2⟩ := mem_normalizedTubeDomain_and_bounds_of_mem_sectorBox hS hN hp
      refine ⟨hd, ⟨hp.2.2.2.1, l50⟩, fun j => ?_⟩
      unfold sectorEndRegion; split_ifs with hj
      · subst hj; exact Or.inl ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
      · show (-100 : ℝ) < _; linarith [far j hj]
    · refine ⟨hp, hI, fun j => ?_⟩
      have := hQ j
      unfold sectorEndFarRegion at this; unfold sectorEndRegion
      split_ifs with hj
      · rw [if_pos hj] at this; exact Or.inr this
      · rw [if_neg hj] at this; exact this

lemma sectorBox_inter_radialRegion_sectorEndFarRegion_eq_empty {g : GluingData} (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (i : Fin 6) :
    sectorBox g i ∩ g.radialRegion (sectorVerticalFace i) intervalZeroFifty (sectorEndFarRegion i) = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hp, -, -, hQ⟩
  have h := hQ (sectorEndIndex i)
  simp only [sectorEndFarRegion] at h
  linarith [(mem_normalizedTubeDomain_and_bounds_of_mem_sectorBox hS hN hp).2.2.2.2, show (79 : ℝ) < g.neighborOffset (sectorVerticalFace i) (sectorEndIndex i) p.2 from h]

lemma hasFiniteHomology_sectorBox {g : GluingData} (hg : g.IsAdmissible) (hBF : RadialRegionFiniteHomology) (hB : AlternatingRankSumBasicProperties) (hMV : AlternatingRankSumOpenUnionFormula)
    (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (hR : g.FromNormalizedProperties) (i : Fin 6) : HasFiniteHomology ↥(sectorBox g i) := by
  obtain ⟨-, -, hF⟩ := isRotationInvariant_isOpen_hasFiniteHomology_radialRegion hg hBF hB hMV i
  rw [radialRegion_sectorEndRegion_eq_union hS hN hR i] at hF
  exact ((hMV ComplexTwoSpace _ _ (isOpen_sectorBox g i) (isOpen_radialRegion_sectorEndFarRegion hg hBF hB i)).2.1 hF
    (hasFiniteHomology_of_eq_empty hB _ (sectorBox_inter_radialRegion_sectorEndFarRegion_eq_empty hS hN i))).1

end MonopoleEquations.SectorBoxDecomposition
