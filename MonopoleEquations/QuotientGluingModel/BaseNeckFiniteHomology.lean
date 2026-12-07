import MonopoleEquations.QuotientGluingModel.SlitSquareHomology

open Set

noncomputable section
namespace MonopoleEquations
namespace RadialRegionHomology
open FourManifoldQuotient MonopoleEquations.BubbleGluing

theorem sphericalBubbling_neckFiniteHomology [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] [Fact BubbleGluing.TubeStripPropertiesHold]
    [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.NormalizationPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] : BubbleGluing.NeckFiniteHomology := by
  intro g hg D
  have hS := (Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg
  have Nbr := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  have Nrm := (Fact.out : BubbleGluing.NormalizationPropertiesHold) g hg
  have hs : 0 < g.heightUnit := by
    have := ((Fact.out : BubbleGluing.ParameterBoundsHold) g hg).depth_ge
    unfold GluingData.heightUnit; linarith
  choose m hm using exists_isLogRadialChart_neighborOffset g hs D
  have hQo := isOpen_neckConditions D
  have hQ100 : ∀ j, ∀ z ∈ neckConditions D j, -100 < z.2 := fun j z hz => hz.2.1
  have hQ80 : ∀ {I : Set ℝ}, I ⊆ Ioo (-1) 1 → ∀ j, ∀ ρ ∈ I, ∀ r, 80 ≤ r → (ρ, r) ∈ neckConditions D j :=
    fun hI j ρ hρ r hr => mem_neckConditions_of_le D j (abs_lt.2 ⟨(hI hρ).1, (hI hρ).2⟩) r hr
  have hI50 : ∀ {I : Set ℝ}, I ⊆ Ioo (-1) 1 → I ⊆ Ioo (-50) 50 := fun hI ρ hρ =>
    ⟨by linarith [(hI hρ).1], by linarith [(hI hρ).2]⟩
  have hNeck : g.neckRegion D = g.radialRegion D (Ioo (-1) 1) (neckConditions D) := rfl
  obtain ⟨hRot, hOpen⟩ := isRotationInvariant_and_isOpen_radialRegion hs Nbr Nrm D isOpen_Ioo (hI50 subset_rfl) hQo hQ100 (hQ80 subset_rfl)
  have n31 : (30 : ℝ) < ‖((31 : ℝ), (0 : ℝ))‖ := by norm_num [Prod.norm_def]
  have other : ∀ p : ComplexTwoSpace, |g.scaledLogNorm p.1| < 1 → ∀ i, 80 ≤ g.neighborOffset D i p.2 →
      -1 < neighborLogRadius D i (g.scaledLogNorm p.1) (g.neighborOffset D i p.2) ∧ 30 < ‖logCellCoords D i (g.scaledLogNorm p.1) (g.neighborOffset D i p.2)‖ := by
    intro p h1 i hi
    refine ⟨by linarith [neighborLogRadius_pos D i h1 hi], ?_⟩
    cases h : isTorusEnd D i
    · linarith [lt_norm_logCellCoords D i h h1 hi]
    · rw [logCellCoords_of_isTorusEnd D i h]; exact n31
  refine ⟨⟨hNeck ▸ hRot, hNeck ▸ hOpen, ?_, ?_⟩, fun j hJ => ?_⟩
  · rintro p ⟨hd, ⟨h1, h2⟩, hq⟩
    refine ⟨Nrm.fst_ne_zero_of_mem_normalizedTubeDomain D p hd, hd.1, hd.2.1, h1, h2, fun j => ⟨by linarith [(hq j).1], ?_⟩⟩
    cases h : isTorusEnd D j
    · linarith [(hq j).2.2 h]
    · rw [logCellCoords_of_isTorusEnd D j h]; exact n31
  · have hsplit : g.neckRegion D \ {p | g.scaledLogNorm p.1 = 0} =
        g.radialRegion D (Ioo (-1) 0) (neckConditions D) ∪ g.radialRegion D (Ioo 0 1) (neckConditions D) := by
      ext p
      constructor
      · rintro ⟨⟨hd, ⟨h1, h2⟩, hq⟩, h0⟩
        rcases lt_or_gt_of_ne (show g.scaledLogNorm p.1 ≠ 0 from h0) with h | h
        · exact Or.inl ⟨hd, ⟨h1, h⟩, hq⟩
        · exact Or.inr ⟨hd, ⟨h, h2⟩, hq⟩
      · rintro (⟨hd, ⟨h1, h2⟩, hq⟩ | ⟨hd, ⟨h1, h2⟩, hq⟩)
        · exact ⟨⟨hd, ⟨h1, by linarith⟩, hq⟩, fun h => by
            have : g.scaledLogNorm p.1 = 0 := h
            linarith⟩
        · exact ⟨⟨hd, ⟨by linarith, h2⟩, hq⟩, fun h => by
            have : g.scaledLogNorm p.1 = 0 := h
            linarith⟩
    have sN : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo le_rfl (by norm_num)
    have sP : Ioo (0 : ℝ) 1 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
    have bN := radialRegionFiniteHomology g hg D (Ioo (-1) 0) (neckConditions D) isOpen_Ioo (convex_Ioo _ _) (hI50 sN) hQo
      hQ100 (hQ80 sN) (fun j => by
        obtain ⟨c, a, b, h⟩ := exists_linear_cellCondition_iff_of_neg D j
        exact hasFiniteHomology_neckConditions_inter_of_linear D j (-1) 0 le_rfl (by norm_num) (by norm_num) c a b h)
    have bP := radialRegionFiniteHomology g hg D (Ioo 0 1) (neckConditions D) isOpen_Ioo (convex_Ioo _ _) (hI50 sP) hQo
      hQ100 (hQ80 sP) (fun j => by
        obtain ⟨c, a, b, h⟩ := exists_linear_cellCondition_iff_of_pos D j
        exact hasFiniteHomology_neckConditions_inter_of_linear D j 0 1 (by norm_num) le_rfl (by norm_num) c a b h)
    rw [hsplit]
    refine hasFiniteHomology_union_of_disjoint_isOpen bN.2.1 bP.2.1 ?_ bN.2.2 bP.2.2
    rw [Set.disjoint_left]
    rintro p ⟨-, h1, -⟩ ⟨-, h2, -⟩
    linarith [h1.2, h2.1]
  · obtain ⟨σ, hσ, hlin⟩ := exists_neighborLogRadius_eq_add_mul_of_isTorusEnd D j hJ
    have hJeq : g.torusEndNeighborhood D j = radialDataSet g.heightUnit (Ioo (-1) 1) (shearedSquare σ) 1 (g.neighborOffset D j) := by
      ext p
      constructor
      · rintro ⟨hd, h1, h2⟩
        rw [hlin] at h2
        have hb := neg_two_lt_and_lt_two_of_abs_add_mul_lt_one hσ h1 h2
        exact ⟨Nrm.fst_ne_zero_of_mem_normalizedTubeDomain D p hd, abs_lt.1 h1, ⟨hd.1, hd.2.1⟩, by linarith [hb.2], h1, h2⟩
      · rintro ⟨h0, hI, hw, h90, h1, h2⟩
        have hb := neg_two_lt_and_lt_two_of_abs_add_mul_lt_one hσ h1 h2
        have hI' : -1 < g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 < 1 := hI
        refine ⟨Nbr.mem_normalizedTubeDomain_of_bounds D p h0 hw.1 hw.2 (abs_lt.2 ⟨by linarith [hI'.1], by linarith [hI'.2]⟩)
          (fun i => ?_), h1, by rw [hlin]; exact h2⟩
        by_cases hij : i = j
        · subst hij; linarith [hb.1]
        · by_contra hc
          exact hij (hS.eq_of_neighborOffset_lt D i j p.2 hw.1 hw.2 (by linarith) (by linarith [hb.2]))
    have hQbo : IsOpen (shearedSquare σ) := by
      show IsOpen ({z : ℝ × ℝ | |z.1| < 1} ∩ {z | |z.2 + σ * z.1| < 1})
      exact (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt ((continuous_snd.add (continuous_const.mul continuous_fst)).abs) continuous_const)
    refine ⟨hJeq ▸ isRotationInvariant_radialDataSet, hJeq ▸ isOpen_radialDataSet (hm j) g.heightUnit isOpen_Ioo hQbo, ?_, ?_⟩
    · rintro p ⟨hd, h1, h2⟩
      refine ⟨Nrm.fst_ne_zero_of_mem_normalizedTubeDomain D p hd, hd.1, hd.2.1, (abs_lt.1 h1).1, (abs_lt.1 h1).2, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij
        exact ⟨(abs_lt.1 h2).1, by rw [logCellCoords_of_isTorusEnd D i hJ]; exact n31⟩
      · have h2' := h2
        rw [hlin] at h2'
        have hb := neg_two_lt_and_lt_two_of_abs_add_mul_lt_one hσ h1 h2'
        have hi : 100 ≤ g.neighborOffset D i p.2 := by
          by_contra hc
          exact hij (hS.eq_of_neighborOffset_lt D i j p.2 hd.1 hd.2.1 (not_le.1 hc) (by linarith [hb.2]))
        exact other p h1 i (by linarith)
    · have hJ' : g.torusEndNeighborhood D j \ {p | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset D j p.2 = 0} =
          radialDataSet g.heightUnit (Ioo (-1) 1) (shearedSquare σ \ {((0 : ℝ), (0 : ℝ))}) 1 (g.neighborOffset D j) := by
        rw [hJeq]
        ext p
        constructor
        · rintro ⟨⟨h0, hI, hw, h90, hq⟩, hn⟩
          exact ⟨h0, hI, hw, h90, hq, fun e => hn ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
        · rintro ⟨h0, hI, hw, h90, hq, hn⟩
          exact ⟨⟨h0, hI, hw, h90, hq⟩, fun ⟨e1, e2⟩ => hn (Prod.ext e1 e2)⟩
      have hsq : (shearedSquare σ \ {((0 : ℝ), (0 : ℝ))}) ∩ Ioo (-1) 1 ×ˢ Iio 90 = shearedSquare σ \ {((0 : ℝ), (0 : ℝ))} := by
        refine inter_eq_left.2 fun z hz => ⟨abs_lt.1 hz.1.1, ?_⟩
        show z.2 < 90
        linarith [(neg_two_lt_and_lt_two_of_abs_add_mul_lt_one hσ hz.1.1 hz.1.2).2]
      rw [hJ']
      exact (hm j).hasFiniteHomology_radialDataSet hs.ne' (Ioo (-1) 1) _ (by rw [hsq]; exact hasFiniteHomology_shearedSquare_diff_origin σ)

end RadialRegionHomology

namespace BubbleGluing
open FourManifoldQuotient

theorem radialRegionFiniteHomology_holds [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] [Fact BubbleGluing.TubeStripPropertiesHold]
    [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.NormalizationPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] : BubbleGluing.RadialRegionFiniteHomology := RadialRegionHomology.radialRegionFiniteHomology

instance instFactBaseFiniteHomology
    [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] [Fact BubbleGluing.TubeStripPropertiesHold]
    [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.NormalizationPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] : Fact BubbleGluing.RadialRegionFiniteHomology := ⟨radialRegionFiniteHomology_holds⟩

theorem neckFiniteHomology_holds [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] [Fact BubbleGluing.TubeStripPropertiesHold]
    [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.NormalizationPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] : BubbleGluing.NeckFiniteHomology := RadialRegionHomology.sphericalBubbling_neckFiniteHomology

instance instFactNeckFiniteHomology
    [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] [Fact BubbleGluing.TubeStripPropertiesHold]
    [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.NormalizationPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] : Fact BubbleGluing.NeckFiniteHomology := ⟨neckFiniteHomology_holds⟩

end BubbleGluing
end MonopoleEquations
