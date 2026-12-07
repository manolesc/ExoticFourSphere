import MonopoleEquations.QuotientGluingModel.UnitCirclePoints
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RealBasePointBounds
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

omit [TopologicalSpace X] [ChartedSpace RealFourSpace X] in
lemma mem_tubeStrip_one_of_scaledLogNorm_eq_zero (hmt : MiddleDomainPropertiesHold) (hg : g.IsAdmissible) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hM : g.normalizedTubeChart D p ∈ g.middleDomain) (hl : g.scaledLogNorm p.1 = 0) : p ∈ g.tubeStrip D 1 := by
  have h := ((hmt g hg).mem_middleDomain_iff_mem_tubeStrip D p (by rw [hl]; norm_num)).1 ⟨hp, hM⟩
  obtain ⟨a, b, c, d, -, f⟩ := h
  exact ⟨a, b, c, d, by rw [hl]; norm_num, f⟩

lemma horizontalDeckPeriodMap_neg_I_circlePointHalfDepth (hn : NumericalBounds g) (θ : ℝ) : g.horizontalDeckPeriodMap (-I, circlePointHalfDepth g θ) =
    (exp (-π * (g.twists.areaTwist (g.areaCoord (-(g.depth / 2))) - g.twists.areaTwist (g.areaCoord 0) : ℝ) * Complex.I) / conj 1, circlePointNegHalfDepth g θ) := by
  rw [areaCoord_neg_half_depth, areaCoord_zero, areaTwist_neg_half, areaTwist_zero, map_one, div_one]
  refine Prod.ext ?_ ?_
  · show -(-I) = _
    rw [show (-(π : ℂ) * ((-(1 / 2) - 0 : ℝ) : ℂ) * I) = (π / 2 : ℂ) * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I, neg_neg]
  · show (g.expNegDepth : ℂ) * circlePointHalfDepth g θ = circlePointNegHalfDepth g θ
    rw [GluingData.expNegDepth, Complex.ofReal_exp, circlePointHalfDepth, circlePointNegHalfDepth, ← Complex.exp_add]
    rw [show ((-g.depth : ℝ) : ℂ) + (((g.depth / 2 : ℝ) : ℂ) + ((θ - 2 * π : ℝ) : ℂ) * I) =
      (((-(g.depth / 2) : ℝ) : ℂ) + (θ : ℂ) * I) - 2 * π * I by push_cast; ring, exp_sub_two_pi_mul_I]

theorem exists_foldedPair_foldedPair_gluedPair_cancel [ClosedFourManifold X] (hmem : TubeCoordMembership) (hoff : OffFixedPieceCharacterization) (hM : ClosedPieceMapCompatible) (hnb : NeighborPropertiesHold) (hnr : NormalizationPropertiesHold)
    (hmt : MiddleDomainPropertiesHold) (hJ : TubeChartsCompatibleAtCrossings) (hB : BasicCutoffProperties) (hpp : ParameterBoundsHold) (hg : g.IsAdmissible) (M : QuotientModel g C X) :
    ∃ p p15 p45 d1 d2 d3, M.HorizontalDeckFoldedPair p45 p d1 ∧ M.HorizontalDeckFoldedPair p p15 d2 ∧ M.VerticalGluedPair p45 p15 d3 ∧ d1 + d2 - d3 = 0 := by
  have hn := numericalBounds_of_isAdmissible hpp hg
  obtain ⟨θ, hθ1, hθ2, hgam⟩ := exists_angularTwist_eq_half (g := g)
  have hgam' : g.twists.angularTwist (θ - 2 * π) = -(1 / 2) := by
    have := g.twists.angularTwist_add_two_pi (θ - 2 * π); rw [sub_add_cancel] at this; linarith
  have hl0 : g.scaledLogNorm (unitCirclePoint θ) = 0 := scaledLogNorm_of_norm_eq_one _ (norm_unitCirclePoint θ)
  have hlx : 0 ≤ g.scaledLogNorm (localCoordAtOne (unitCirclePoint θ)) := scaledLogNorm_nonneg_of_one_le_norm hn _ (one_le_norm_localCoordAtOne_unitCirclePoint θ hθ1 hθ2)
  have hpY := horizontalDeck_tubeChart_mem_offFixedPiece hmem hoff hg M 1 0 θ (by simp) (unitCirclePoint_ne_one θ hθ1 hθ2)
    (by
      show ∀ j, cutLevel .horizontalDeck j ≤ g.neighborOffset .horizontalDeck j (unitCirclePoint θ)
      intro j; fin_cases j <;> simp [cutLevel, GluingData.neighborOffset, hl0] <;> linarith)
    (by rw [areaCoord_zero, hgam, show (2 : ℝ) * 0 + 1 / 2 = 1 / 2 by norm_num]; exact not_exists_int_eq_half)
  have hR := three_le_exp_half_depth hn
  have hs45 := sub_one_le_norm_circlePointHalfDepth_sub_one hn θ
  have hl45 := scaledLogNorm_circlePointHalfDepth hn θ
  have hlx45 : 0 ≤ g.scaledLogNorm (localCoordAtOne (circlePointHalfDepth g θ)) := scaledLogNorm_nonneg_of_one_le_norm hn _ (one_le_norm_localCoordAtOne_circlePointHalfDepth hn θ)
  have h45ne : circlePointHalfDepth g θ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hs45; linarith
  have h45Y := horizontalDeck_tubeChart_mem_offFixedPiece hmem hoff hg M (-I) (g.depth / 2) (θ - 2 * π) (by simp) h45ne
    (by
      show ∀ j, cutLevel .horizontalDeck j ≤ g.neighborOffset .horizontalDeck j (circlePointHalfDepth g θ)
      intro j; fin_cases j <;> simp [cutLevel, GluingData.neighborOffset, hl45] <;> linarith)
    (by
      rw [areaCoord_half_depth, hgam', show (2 : ℝ) * (1 / 2) + -(1 / 2) = 1 / 2 by norm_num]
      exact not_exists_int_eq_half)
  obtain ⟨P, hP, hPe, hPl, hPn⟩ := exists_neighbor_tubeChart_eq_of_neighborOffset_eq_zero hnb hnr hn hg (-I, circlePointHalfDepth g θ) h45Y.1 1
    (by simp [GluingData.neighborOffset, hl45]) (by simp [GluingData.neighborOffset, hl45])
  change P ∈ g.normalizedTubeDomain .verticalInvDeck at hP
  change g.normalizedTubeChart .verticalInvDeck P = _ at hPe
  have hS : P ∈ g.tubeStrip .verticalInvDeck 1 :=
    mem_tubeStrip_one_of_scaledLogNorm_eq_zero hmt hg .verticalInvDeck P hP (by rw [hPe]; exact middlePieceAwayFromCorners_subset_middleDomain hM hg M h45Y.2.1) hPl
  obtain ⟨-, hJe⟩ := (hJ g hg).2.2 P hS (-I, circlePointHalfDepth g θ) h45Y.1 hPe
  have hc1 : g.params.cutoffNearOne (unitCirclePoint θ) = 0 := cutoffNearOne_eq_zero_of_half_le_norm_sub_one hB hn _ (by linarith [one_le_norm_unitCirclePoint_sub_one θ hθ1 hθ2])
  have hc2 : g.params.cutoffNearOne (circlePointHalfDepth g θ) = 0 := cutoffNearOne_eq_zero_of_half_le_norm_sub_one hB hn _ (by linarith)
  have hc3 : g.params.cutoffNearOne (circlePointNegHalfDepth g θ) = 0 := cutoffNearOne_eq_zero_of_half_le_norm_sub_one hB hn _ (half_le_norm_circlePointNegHalfDepth_sub_one hn θ)
  refine ⟨g.normalizedTubeChart .horizontalDeck (1, unitCirclePoint θ),
    g.normalizedTubeChart .horizontalDeck (exp (-π * (g.twists.areaTwist (g.areaCoord (-(g.depth / 2))) - g.twists.areaTwist (g.areaCoord 0) : ℝ) * Complex.I) / conj 1,
      circlePointNegHalfDepth g θ), g.normalizedTubeChart .horizontalDeck (-I, circlePointHalfDepth g θ),
    arg ((g.normalizedTubeChart .horizontalDeck (1, unitCirclePoint θ)).1 / (g.normalizedTubeChart .horizontalDeck (-I, circlePointHalfDepth g θ)).1),
    arg ((g.normalizedTubeChart .horizontalDeck (exp (-π * (g.twists.areaTwist (g.areaCoord (-(g.depth / 2))) - g.twists.areaTwist (g.areaCoord 0) : ℝ) * Complex.I) /
      conj 1, circlePointNegHalfDepth g θ)).1 / (g.normalizedTubeChart .horizontalDeck (1, unitCirclePoint θ)).1), 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨-I, g.depth / 2, 0, θ - 2 * π, by simp, ?_, ?_, ?_, ?_, h45Y.1, h45Y.2, rfl, ?_⟩, rfl⟩
    · rw [hgam', areaCoord_half_depth]; norm_num
    · rw [areaCoord_half_depth]
    · rw [areaCoord_half_depth, hgam']; norm_num
    · rw [areaCoord_zero, areaCoord_half_depth, hgam']; norm_num
    · congr 1
      refine Prod.ext ?_ ?_
      · show (1 : ℂ) = _
        rw [areaCoord_zero, areaCoord_half_depth, areaTwist_zero, areaTwist_half, map_neg, Complex.conj_I, neg_neg,
          show (-(π : ℂ) * ((0 - 1 / 2 : ℝ) : ℂ) * I) = (π / 2 : ℂ) * I by push_cast; ring,
          Complex.exp_pi_div_two_mul_I, div_self Complex.I_ne_zero]
      · show unitCirclePoint θ = _
        rw [unitCirclePoint, show (((0 : ℝ) : ℂ) + ((θ - 2 * π : ℝ) : ℂ) * I) =
          (((0 : ℝ) : ℂ) + (θ : ℂ) * I) - 2 * π * I by push_cast; ring, exp_sub_two_pi_mul_I]
  · refine ⟨⟨1, 0, -(g.depth / 2), θ, by simp, ?_, ?_, ?_, ?_, hpY.1, hpY.2, rfl, rfl⟩, rfl⟩
    · rw [hgam, areaCoord_zero]; norm_num
    · rw [areaCoord_zero]; norm_num
    · rw [areaCoord_zero, hgam]; norm_num
    · rw [areaCoord_neg_half_depth, areaCoord_zero, hgam]; norm_num
  · refine ⟨⟨P, hP, hPn, h45Y.2, hPe.symm, ?_⟩, rfl⟩
    rw [hJe, horizontalDeckPeriodMap_neg_I_circlePointHalfDepth hn]
  · have e1 : (g.normalizedTubeChart .horizontalDeck (1, unitCirclePoint θ)).1 = unitCirclePoint θ := normalizedTubeChart_horizontalDeck_fst_of_cutoff_eq_zero _ hc1
    have e2 : (g.normalizedTubeChart .horizontalDeck (-I, circlePointHalfDepth g θ)).1 = circlePointHalfDepth g θ := normalizedTubeChart_horizontalDeck_fst_of_cutoff_eq_zero _ hc2
    have e3 : (g.normalizedTubeChart .horizontalDeck (exp (-π * (g.twists.areaTwist (g.areaCoord (-(g.depth / 2))) - g.twists.areaTwist (g.areaCoord 0) : ℝ) *
        Complex.I) / conj 1, circlePointNegHalfDepth g θ)).1 = circlePointNegHalfDepth g θ := normalizedTubeChart_horizontalDeck_fst_of_cutoff_eq_zero _ hc3
    rw [e1, e2, e3, unitCirclePoint_div_circlePointHalfDepth, circlePointNegHalfDepth_div_unitCirclePoint, arg_exp_ofReal]; ring

end MonopoleEquations.RealBasePointBounds
