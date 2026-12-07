import MonopoleEquations.QuotientGluingModel.VerticalGluedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.VerticalMidRegion

theorem inv_conj_circle (ϑ : Circle) : (conj (ϑ : ℂ))⁻¹ = ϑ := by
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]

theorem one_sub_conj_addOne_div_subOne (w : ℂ) (h : conj w - 1 ≠ 0) :
    1 - conj ((w + 1) / (w - 1)) = -2 / (conj w - 1) := by
  rw [map_div₀, map_add, map_sub, map_one]
  field_simp; ring

theorem conjFractionalLinear_eq (w : ℂ) : conjFractionalLinear w = (3 - conj w) / (1 + conj w) := rfl

theorem norm_div_le_of_norm_le_mul (a b : ℂ) (m : ℝ) (hb : 0 < ‖b‖) (h : ‖a‖ ≤ m * ‖b‖) : ‖a / b‖ ≤ m := by
  rw [norm_div, div_le_iff₀ hb]; exact h

theorem verticalDeckFoldedPair_tubeNearZeroNegOne [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] (g : GluingData) (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (hS : g.NormalizedTubeChartProperties)
    (hN : g.TubeNeighborProperties) (hb : BasicCutoffProperties) (C : FixedCurveCollar g) {X : Type} [TopologicalSpace X]
    [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (M : QuotientModel g C X) (w : ℂ) (hw : w ∈ midFaceBaseRegion) (ϑ : Circle) :
    M.VerticalDeckFoldedPair (tubeNearZeroNegOne (Real.exp (-g.depth / 2)) w ϑ) (tubeNearZeroNegOne (Real.exp (-g.depth / 2)) (conjFractionalLinear w) (-ϑ)) π := by
  have h1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hw
  have h2 := add_one_ne_zero_of_mem_midFaceBaseRegion hw
  have hW := conj_mem_midFaceBaseRegion hw
  have hW1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hW
  have hW2 := add_one_ne_zero_of_mem_midFaceBaseRegion hW
  have hϑ := Circle.coe_ne_zero ϑ
  have hϑn := Circle.norm_coe ϑ
  have he : (Real.exp (-g.depth / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exp_neg_depth_div_two_pos g).ne'
  have hfn := norm_addOne_div_subOne_sub_one_ge hw
  have hf0 : (w + 1) / (w - 1) ≠ 0 := div_ne_zero h2 h1
  have hf1 := ne_one_of_norm_sub_one_ge hfn
  obtain ⟨l0, l1, l2⟩ := neg_three_le_logNorm_addOne_div_subOne hw
  have hr : neckProfileAtZero ((w + 1) / (w - 1)) = 0 := neckProfileAtZero_eq_zero_of_logNorm_ge g hP _ l2 l0
  have hpn : ‖((ϑ : ℂ), (w + 1) / (w - 1)).1‖ = 1 := hϑn
  have hmem := normalizedTubeChart_mem_offFixedPiece g hg hS hN C M .verticalDeck (by decide) (by decide) ((ϑ : ℂ), (w + 1) / (w - 1))
    hpn hf0 hf1 (neighborOffset_ge_of_scaledLogNorm_ge g .verticalDeck (by simp) _ (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l0) (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l1) (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l2))
  have hν : (ϑ : ℂ) * (Real.exp (-g.depth / 2) : ℂ) ≠ 0 := mul_ne_zero hϑ he
  have e1 : g.normalizedTubeChart .verticalDeck ((ϑ : ℂ), (w + 1) / (w - 1)) = tubeNearZeroNegOne (Real.exp (-g.depth / 2)) w ϑ := by
    show tubeChart g.params .verticalDeck (g.fromNormalized .verticalDeck _) = _
    rw [fromNormalized_vertical_of_neckProfileAtZero_eq_zero g .verticalDeck (by simp) _ _ hr, tubeChart_verticalDeck_eq_coordChange g.params _ _ (cutoffNearOne_eq_zero_of_norm_sub_one_ge g hg hb _ hfn) hν hf0 hf1, oneAddDivOneSub_addOne_div_subOne h1]
    unfold tubeNearZeroNegOne
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have hgn := norm_negTwo_div_subOne_sub_one_ge hW
  obtain ⟨m0, m2⟩ := neg_three_le_logNorm_negTwo_div_subOne hW
  have hr' : neckProfileAtZero (-2 / (conj w - 1)) = 0 := neckProfileAtZero_eq_zero_of_logNorm_ge g hP _ m2 m0
  have hg0 : -2 / (conj w - 1) ≠ 0 := div_ne_zero (by norm_num) hW1
  have hν' : -(ϑ : ℂ) * (Real.exp (-g.depth / 2) : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hϑ) he
  have e2 : g.normalizedTubeChart .verticalDeck (verticalFoldingMap ((ϑ : ℂ), (w + 1) / (w - 1))) =
      tubeNearZeroNegOne (Real.exp (-g.depth / 2)) (conjFractionalLinear w) (-ϑ) := by
    show tubeChart g.params .verticalDeck (g.fromNormalized .verticalDeck _) = _
    simp only [verticalFoldingMap, inv_conj_circle]
    rw [one_sub_conj_addOne_div_subOne w hW1, fromNormalized_vertical_of_neckProfileAtZero_eq_zero g .verticalDeck (by simp) _ _ hr',
      tubeChart_verticalDeck_eq_coordChange g.params _ _ (cutoffNearOne_eq_zero_of_norm_sub_one_ge g hg hb _ hgn) hν' hg0 (ne_one_of_norm_sub_one_ge hgn), oneAddDivOneSub_negTwo_div_subOne hW1]
    unfold tubeNearZeroNegOne
    rw [conjFractionalLinear_eq, Circle.coe_neg]
    have hW2' : 1 + conj w ≠ 0 := by rw [add_comm]; exact hW2
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only
    · ring
    · field_simp; ring
  exact ⟨⟨_, hmem.1, hpn, e1 ▸ hmem.2, e1.symm, e2.symm⟩, rfl⟩

theorem verticalInvFoldedPair_tubeAtInfinityAdd [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] (g : GluingData) (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (hS : g.NormalizedTubeChartProperties)
    (hN : g.TubeNeighborProperties) (hb : BasicCutoffProperties) (C : FixedCurveCollar g) {X : Type} [TopologicalSpace X]
    [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (M : QuotientModel g C X) (w : ℂ) (hw : w ∈ midFaceBaseRegion) (ϑ : Circle) :
    M.VerticalInvFoldedPair (tubeAtInfinityAdd (Real.exp (-g.depth / 2)) w ϑ) (tubeAtInfinityAdd (Real.exp (-g.depth / 2)) (conjFractionalLinear w) (-ϑ)) π := by
  have h1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hw
  have h2 := add_one_ne_zero_of_mem_midFaceBaseRegion hw
  have hW := conj_mem_midFaceBaseRegion hw
  have hW1 := sub_one_ne_zero_of_mem_midFaceBaseRegion hW
  have hW2 := add_one_ne_zero_of_mem_midFaceBaseRegion hW
  have hϑ := Circle.coe_ne_zero ϑ
  have hϑn := Circle.norm_coe ϑ
  have hε := exp_neg_depth_div_two_le g hP
  have hε0 := exp_neg_depth_div_two_pos g
  have he : (Real.exp (-g.depth / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  have hen : ‖(Real.exp (-g.depth / 2) : ℂ)‖ = Real.exp (-g.depth / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  have hfn := norm_addOne_div_subOne_sub_one_ge hw
  have hf0 : (w + 1) / (w - 1) ≠ 0 := div_ne_zero h2 h1
  have hf1 := ne_one_of_norm_sub_one_ge hfn
  obtain ⟨l0, l1, l2⟩ := neg_three_le_logNorm_addOne_div_subOne hw
  have hr : neckProfileAtZero ((w + 1) / (w - 1)) = 0 := neckProfileAtZero_eq_zero_of_logNorm_ge g hP _ l2 l0
  have hpn : ‖(-(ϑ : ℂ)⁻¹, (w + 1) / (w - 1)).1‖ = 1 := by simp [hϑn]
  have hmem := normalizedTubeChart_mem_offFixedPiece g hg hS hN C M .verticalInv (by decide) (by decide) (-(ϑ : ℂ)⁻¹, (w + 1) / (w - 1))
    hpn hf0 hf1 (neighborOffset_ge_of_scaledLogNorm_ge g .verticalInv (by simp) _ (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l0) (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l1) (neg_one_le_scaledLogNorm_of_logNorm_ge g hP _ l2))
  have hν : -(ϑ : ℂ)⁻¹ * (Real.exp (-g.depth / 2) : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hϑ)) he
  have hνn : ‖-(ϑ : ℂ)⁻¹ * (Real.exp (-g.depth / 2) : ℂ)‖ ≤ 1 / 100 := by
    rw [norm_mul, hen]; simp [hϑn]; linarith
  have hw5 := norm_sub_one_le_of_mem_midFaceBaseRegion hw
  have hw5' := norm_add_one_le_of_mem_midFaceBaseRegion hw
  have e1 : g.normalizedTubeChart .verticalInv (-(ϑ : ℂ)⁻¹, (w + 1) / (w - 1)) = tubeAtInfinityAdd (Real.exp (-g.depth / 2)) w ϑ := by
    show tubeChart g.params .verticalInv (g.fromNormalized .verticalInv _) = _
    rw [fromNormalized_vertical_of_neckProfileAtZero_eq_zero g .verticalInv (by simp) _ _ hr]
    rw [tubeChart_verticalInv_eq_coordChange g.params _ _ (cutoffNearOne_eq_zero_of_norm_sub_one_ge g hg hb _ hfn) hν hf0 hf1
      (neg_two_sub_mul_ne_zero _ _ hνn (by rw [oneAddDivOneSub_addOne_div_subOne h1, show -w + 1 = -(w - 1) by ring, norm_neg]; linarith))
      (neg_two_sub_mul_ne_zero _ _ hνn (by rw [oneAddDivOneSub_addOne_div_subOne h1, show -w - 1 = -(w + 1) by ring, norm_neg]; linarith)),
      oneAddDivOneSub_addOne_div_subOne h1]
    unfold tubeAtInfinityAdd
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hgn := norm_negTwo_div_subOne_sub_one_ge hW
  obtain ⟨m0, m2⟩ := neg_three_le_logNorm_negTwo_div_subOne hW
  have hr' : neckProfileAtZero (-2 / (conj w - 1)) = 0 := neckProfileAtZero_eq_zero_of_logNorm_ge g hP _ m2 m0
  have hg0 : -2 / (conj w - 1) ≠ 0 := div_ne_zero (by norm_num) hW1
  have hν' : (ϑ : ℂ)⁻¹ * (Real.exp (-g.depth / 2) : ℂ) ≠ 0 := mul_ne_zero (inv_ne_zero hϑ) he
  have hνn' : ‖(ϑ : ℂ)⁻¹ * (Real.exp (-g.depth / 2) : ℂ)‖ ≤ 1 / 100 := by
    rw [norm_mul, hen]; simp [hϑn]; linarith
  have hv5 := norm_sub_one_le_of_mem_midFaceBaseRegion hW
  have hvp : 0 < ‖conj w + 1‖ := norm_pos_iff.2 hW2
  have hvh := (norm_bounds_of_mem_midFaceBaseRegion hW).2.2
  have hc1 : ‖oneAddDivOneSub (-2 / (conj w - 1)) + 1‖ ≤ 20 := by
    rw [oneAddDivOneSub_negTwo_div_subOne hW1, show (conj w - 3) / (conj w + 1) + 1 = (2 * (conj w - 1)) / (conj w + 1) by
      field_simp; ring]
    apply norm_div_le_of_norm_le_mul _ _ _ hvp
    rw [norm_mul]; norm_num; nlinarith
  have hc2 : ‖oneAddDivOneSub (-2 / (conj w - 1)) - 1‖ ≤ 20 := by
    rw [oneAddDivOneSub_negTwo_div_subOne hW1, show (conj w - 3) / (conj w + 1) - 1 = (-4) / (conj w + 1) by field_simp; ring]
    apply norm_div_le_of_norm_le_mul _ _ _ hvp
    norm_num; nlinarith
  have hfirst : -(conj (-(ϑ : ℂ)⁻¹))⁻¹ = (ϑ : ℂ)⁻¹ := by
    rw [map_neg, map_inv₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv, inv_neg, neg_neg]
  have e2 : g.normalizedTubeChart .verticalInv (verticalFoldingMap (-(ϑ : ℂ)⁻¹, (w + 1) / (w - 1))) =
      tubeAtInfinityAdd (Real.exp (-g.depth / 2)) (conjFractionalLinear w) (-ϑ) := by
    show tubeChart g.params .verticalInv (g.fromNormalized .verticalInv _) = _
    simp only [verticalFoldingMap]
    rw [hfirst, one_sub_conj_addOne_div_subOne w hW1, fromNormalized_vertical_of_neckProfileAtZero_eq_zero g .verticalInv (by simp) _ _ hr',
      tubeChart_verticalInv_eq_coordChange g.params _ _ (cutoffNearOne_eq_zero_of_norm_sub_one_ge g hg hb _ hgn) hν' hg0 (ne_one_of_norm_sub_one_ge hgn) (neg_two_sub_mul_ne_zero _ _ hνn' hc1)
        (neg_two_sub_mul_ne_zero _ _ hνn' hc2), oneAddDivOneSub_negTwo_div_subOne hW1]
    unfold tubeAtInfinityAdd
    rw [conjFractionalLinear_eq, Circle.coe_neg]
    have hW2' : 1 + conj w ≠ 0 := by rw [add_comm]; exact hW2
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  exact ⟨⟨_, hmem.1, hpn, e1 ▸ hmem.2, e1.symm, e2.symm⟩, rfl⟩

end MonopoleEquations.VerticalMidRegion
