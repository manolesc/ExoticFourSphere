import MonopoleEquations.QuotientGluingModel.ExpLogBasePoint
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RealBasePointBounds
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem exists_horizontal_pairs_offset_sum_eq_zero [ClosedFourManifold X] (hmem : TubeCoordMembership) (hoff : OffFixedPieceCharacterization) (hM : ClosedPieceMapCompatible) (hnb : NeighborPropertiesHold) (hnr : NormalizationPropertiesHold)
    (hmt : MiddleDomainPropertiesHold) (hJ : TubeChartsCompatibleAtCrossings) (hB : BasicCutoffProperties) (hpp : ParameterBoundsHold) (hg : g.IsAdmissible) (M : QuotientModel g C X) :
    ∃ c1 c2 e1 e2 d d1 d2 d3, M.HorizontalDeckFoldedPair c1 c2 d ∧ M.HorizontalGluedPair c1 e1 d1 ∧ M.HorizontalGluedPair c2 e2 d2 ∧
      M.HorizontalNegFoldedPair e2 e1 d3 ∧ d + d2 + d3 - d1 = 0 := by
  have hn := numericalBounds_of_isAdmissible hpp hg
  have hsm := hg.1.isSmall
  have hq := expNegDepth_lt hn
  have hq0 := expNegDepth_pos (g := g)
  have hqc : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hl1 := abs_le.1 (abs_scaledLogNorm_basePointOfExpNegDepth_le hn)
  have hl2 := abs_le.1 (abs_scaledLogNorm_inv_basePoint_le hn)
  have hX1 := localCoordAtOne_basePointOfExpNegDepth hn
  have hX2 := localCoordAtOne_inv_basePointOfExpNegDepth hn
  have hlq := scaledLogNorm_expNegDepth hn
  have hlnq := scaledLogNorm_neg_expNegDepth hn
  have hS := areaCoord_log_basePoint_pos_and_le hn
  have hc1 := horizontalDeck_tubeChart_mem_offFixedPiece hmem hoff hg M 1 (Real.log (basePointOfExpNegDepth g)) 0 (by simp)
    (by change expLogBasePoint g ≠ 1; rw [expLogBasePoint_eq hn]; exact basePoint_ne_one hn)
    (by
      change ∀ j, cutLevel .horizontalDeck j ≤ g.neighborOffset .horizontalDeck j (expLogBasePoint g)
      rw [expLogBasePoint_eq hn]; intro j; fin_cases j <;> simp [cutLevel, GluingData.neighborOffset, hX1, hlq] <;> linarith)
    (by rw [angularTwist_zero]; exact not_exists_int_eq_of_abs_lt_one _ (by linarith) (by rw [abs_lt]; constructor <;> linarith))
  change (1, expLogBasePoint g) ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck (1, expLogBasePoint g) ∈ M.offFixedPieceAwayFromCorners at hc1
  have hc2 := horizontalDeck_tubeChart_mem_offFixedPiece hmem hoff hg M 1 (-Real.log (basePointOfExpNegDepth g)) 0 (by simp)
    (by change expNegLogBasePoint g ≠ 1; rw [expNegLogBasePoint_eq hn]; exact inv_basePoint_ne_one hn)
    (by
      change ∀ j, cutLevel .horizontalDeck j ≤ g.neighborOffset .horizontalDeck j (expNegLogBasePoint g)
      rw [expNegLogBasePoint_eq hn]; intro j; fin_cases j <;> simp [cutLevel, GluingData.neighborOffset, hX2, hlnq, -Complex.ofReal_inv] <;> linarith)
    (by rw [angularTwist_zero, g.areaCoord_neg]; exact not_exists_int_eq_of_abs_lt_one _ (by linarith) (by rw [abs_lt]; constructor <;> linarith))
  change (1, expNegLogBasePoint g) ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck (1, expNegLogBasePoint g) ∈ M.offFixedPieceAwayFromCorners at hc2
  obtain ⟨p14, hp14, hp14e, hp14l, hp14n⟩ := exists_neighbor_tubeChart_eq_of_neighborOffset_eq_zero hnb hnr hn hg (1, expLogBasePoint g) hc1.1 2
    (by simp [GluingData.neighborOffset, expLogBasePoint_eq hn, hX1, hlq]) (by simp [GluingData.neighborOffset, expLogBasePoint_eq hn, hX1, hlq])
  change p14 ∈ g.normalizedTubeDomain .horizontal at hp14
  change g.normalizedTubeChart .horizontal p14 = _ at hp14e
  obtain ⟨p14', hp14', hp14e', hp14l', hp14n'⟩ := exists_neighbor_tubeChart_eq_of_neighborOffset_eq_zero hnb hnr hn hg (1, expNegLogBasePoint g) hc2.1 2
    (by simp [GluingData.neighborOffset, expNegLogBasePoint_eq hn, hX2, hlnq, -Complex.ofReal_inv]) (by simp [GluingData.neighborOffset, expNegLogBasePoint_eq hn, hX2, hlnq, -Complex.ofReal_inv])
  change p14' ∈ g.normalizedTubeDomain .horizontal at hp14'
  change g.normalizedTubeChart .horizontal p14' = _ at hp14e'
  have hS14 := mem_tubeStrip_one_of_scaledLogNorm_eq_zero hmt hg .horizontal p14 hp14 (by rw [hp14e]; exact middlePieceAwayFromCorners_subset_middleDomain hM hg M hc1.2.1) hp14l
  have hS14' := mem_tubeStrip_one_of_scaledLogNorm_eq_zero hmt hg .horizontal p14' hp14' (by rw [hp14e']; exact middlePieceAwayFromCorners_subset_middleDomain hM hg M hc2.2.1) hp14l'
  have hl50 : g.scaledLogNorm ((1 : ℂ), expLogBasePoint g).1 < 50 := by
    rw [show ((1 : ℂ), expLogBasePoint g).1 = 1 from rfl, scaledLogNorm_of_norm_eq_one _ norm_one]; norm_num
  have hl50' : g.scaledLogNorm ((1 : ℂ), expNegLogBasePoint g).1 < 50 := by
    rw [show ((1 : ℂ), expNegLogBasePoint g).1 = 1 from rfl, scaledLogNorm_of_norm_eq_one _ norm_one]; norm_num
  obtain ⟨r1, hr1, hr1e, hr1a, hr1b⟩ := (hJ g hg).2.1 p14 hS14 (1, expLogBasePoint g) hc1.1 hp14e hl50
  obtain ⟨r2, hr2, hr2e, hr2a, hr2b⟩ := (hJ g hg).2.1 p14' hS14' (1, expNegLogBasePoint g) hc2.1 hp14e' hl50'
  have hr1eq : r1 = (1, (((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ)) := by
    refine Prod.ext ?_ ?_
    · rw [hr1a]; simp
    · have : localCoordAtOne r1.2 = ((-g.expNegDepth : ℝ) : ℂ) := by
        rw [hr1b]; simp only [expLogBasePoint_eq hn, hX1, Complex.conj_ofReal]; push_cast; field_simp
      rw [eq_div_of_localCoordAtOne_eq_real _ _ this (by linarith) (by rw [abs_lt]; constructor <;> linarith), inv_basePoint_eq_div]
  have hr2eq : r2 = (1, ((basePointOfExpNegDepth g : ℝ) : ℂ)) := by
    refine Prod.ext ?_ ?_
    · rw [hr2a]; simp
    · have : localCoordAtOne r2.2 = ((g.expNegDepth : ℝ) : ℂ) := by
        rw [hr2b]; simp only [expNegLogBasePoint_eq hn, hX2, map_neg, Complex.conj_ofReal]; field_simp
      rw [eq_div_of_localCoordAtOne_eq_real _ _ this (by linarith) (by rw [abs_lt]; constructor <;> linarith), basePoint_eq_div]
  rw [hr1eq] at hr1 hr1e
  rw [hr2eq] at hr2 hr2e
  have he2Y := horizontalNeg_tubeChart_mem_offFixedPiece hmem hoff hg M (1, ((basePointOfExpNegDepth g : ℝ) : ℂ)) (by simp) (basePoint_ne_zero hn) (basePoint_ne_one hn)
    (by show ‖((basePointOfExpNegDepth g : ℝ) : ℂ)‖ ≠ 1; rw [norm_basePointOfExpNegDepth hn]; linarith [one_lt_basePointOfExpNegDepth hn])
    (by intro j; fin_cases j <;> simp [cutLevel, GluingData.neighborOffset, hX1, hlq] <;> linarith)
  have hne := (hnr g hg)
  have n1 : g.fromNormalized .horizontalDeck (1, expLogBasePoint g) = (((-(g.expNegDepth * g.expNegDepth) : ℝ) : ℂ), ((basePointOfExpNegDepth g : ℝ) : ℂ)) := by
    rw [expLogBasePoint_eq hn, hne.fromNormalized_horizontalDeck_of_norm_sub_one_le _ (by show ‖((basePointOfExpNegDepth g : ℝ) : ℂ) - 1‖ ≤ cutoffRadius; unfold cutoffRadius; linarith [norm_basePoint_sub_one_le hn])]
    refine Prod.ext ?_ rfl
    show -(1 * (g.expNegDepth : ℂ) ^ 3 / localCoordAtOne (basePointOfExpNegDepth g : ℂ)) = _
    rw [hX1]; push_cast; field_simp
  have n2 : g.fromNormalized .horizontalDeck (1, expNegLogBasePoint g) = (((g.expNegDepth * g.expNegDepth : ℝ) : ℂ), (((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ)) := by
    rw [expNegLogBasePoint_eq hn, hne.fromNormalized_horizontalDeck_of_norm_sub_one_le _ (by show ‖(((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ) - 1‖ ≤ cutoffRadius; unfold cutoffRadius; linarith [norm_inv_basePoint_sub_one_le hn])]
    refine Prod.ext ?_ rfl
    show -(1 * (g.expNegDepth : ℂ) ^ 3 / localCoordAtOne (((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ)) = _
    rw [hX2]; push_cast; field_simp
  have n3 : g.fromNormalized .horizontalNeg (1, (((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ)) = (((g.expNegDepth * -g.expNegDepth : ℝ) : ℂ), (((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ)) := by
    rw [hne.fromNormalized_horizontalNeg_of_norm_sub_one_le _ (by show ‖(((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ) - 1‖ ≤ cutoffRadius / 2; unfold cutoffRadius; linarith [norm_inv_basePoint_sub_one_le hn])]
    refine Prod.ext ?_ rfl
    show 1 * (g.expNegDepth : ℂ) * localCoordAtOne (((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ) = _
    rw [hX2]; push_cast; ring
  have n4 : g.fromNormalized .horizontalNeg (1, ((basePointOfExpNegDepth g : ℝ) : ℂ)) = (((g.expNegDepth * g.expNegDepth : ℝ) : ℂ), ((basePointOfExpNegDepth g : ℝ) : ℂ)) := by
    rw [hne.fromNormalized_horizontalNeg_of_norm_sub_one_le _ (by show ‖((basePointOfExpNegDepth g : ℝ) : ℂ) - 1‖ ≤ cutoffRadius / 2; unfold cutoffRadius; linarith [norm_basePoint_sub_one_le hn])]
    refine Prod.ext ?_ rfl
    show 1 * (g.expNegDepth : ℂ) * localCoordAtOne ((basePointOfExpNegDepth g : ℝ) : ℂ) = _
    rw [hX1]; push_cast; ring
  obtain ⟨ra, hra, xa⟩ := exists_normalizedTubeChart_horizontalDeck_fst_eq hB hsm (1, expLogBasePoint g) hc1.1 _ _ n1
  obtain ⟨rb, hrb, xb⟩ := exists_normalizedTubeChart_horizontalDeck_fst_eq hB hsm (1, expNegLogBasePoint g) hc2.1 _ _ n2
  obtain ⟨rc, hrc, xe1⟩ := exists_normalizedTubeChart_horizontalNeg_fst_eq hB hsm _ hr1 _ _ n3
  obtain ⟨rd, hrd, xe2⟩ := exists_normalizedTubeChart_horizontalNeg_fst_eq hB hsm _ hr2 _ _ n4
  have hbt : g.twists.radialTwist (logNorm ((basePointOfExpNegDepth g : ℝ) : ℂ)) = 0 :=
    g.twists.radialTwist_eq_zero _ (by show |Real.log ‖((basePointOfExpNegDepth g : ℝ) : ℂ)‖| ≤ 1; rw [norm_basePointOfExpNegDepth hn]; exact abs_log_basePointOfExpNegDepth_le hn)
  have hA := mul_one_sub_pos_of_abs_le _ _ (basePointOfExpNegDepth_pos hn) hra
  have hB' := mul_one_sub_pos_of_abs_le _ _ (inv_pos.2 (basePointOfExpNegDepth_pos hn)) hrb
  have hC := mul_one_sub_pos_of_abs_le _ _ (inv_pos.2 (basePointOfExpNegDepth_pos hn)) hrc
  have hD := mul_one_sub_pos_of_abs_le _ _ (basePointOfExpNegDepth_pos hn) hrd
  refine ⟨g.normalizedTubeChart .horizontalDeck (1, expLogBasePoint g), g.normalizedTubeChart .horizontalDeck (1, expNegLogBasePoint g), g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p14), g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p14'),
    arg ((g.normalizedTubeChart .horizontalDeck (1, expNegLogBasePoint g)).1 / (g.normalizedTubeChart .horizontalDeck (1, expLogBasePoint g)).1),
    π + arg (-(g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p14)).1 / (g.normalizedTubeChart .horizontalDeck (1, expLogBasePoint g)).1),
    π + arg (-(g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p14')).1 / (g.normalizedTubeChart .horizontalDeck (1, expNegLogBasePoint g)).1),
    -2 * g.twists.radialTwist (logNorm ((basePointOfExpNegDepth g : ℝ) : ℂ)) + arg ((g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p14)).1 / (g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p14')).1 *
      exp (((2 * g.twists.radialTwist (logNorm ((basePointOfExpNegDepth g : ℝ) : ℂ)) : ℝ) : ℂ) * I)), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨1, Real.log (basePointOfExpNegDepth g), -Real.log (basePointOfExpNegDepth g), 0, by simp, ?_, ?_, ?_, ?_, hc1.1, hc1.2, rfl, ?_⟩, rfl⟩
    · rw [angularTwist_zero]; linarith
    · linarith
    · rw [angularTwist_zero]; linarith
    · rw [g.areaCoord_neg, angularTwist_zero]; ring
    · rw [(areaTwist_areaCoord_log_basePoint_eq_zero hn).1, (areaTwist_areaCoord_log_basePoint_eq_zero hn).2]
      congr 1
      refine Prod.ext ?_ rfl
      simp
  · exact ⟨⟨p14, hp14, hp14n, hc1.2, hp14e.symm, rfl⟩, rfl⟩
  · exact ⟨⟨p14', hp14', hp14n', hc2.2, hp14e'.symm, rfl⟩, rfl⟩
  · refine ⟨(1, ((basePointOfExpNegDepth g : ℝ) : ℂ)), hr2, by simp, ?_, by rw [hr2e]; exact he2Y.2, hr2e, ?_, rfl⟩
    · show 1 < ‖((basePointOfExpNegDepth g : ℝ) : ℂ)‖
      rw [norm_basePointOfExpNegDepth hn]; exact one_lt_basePointOfExpNegDepth hn
    · rw [hr1e]
      congr 1
      refine Prod.ext ?_ ?_ <;> simp [horizontalNegFoldingMap]
  · rw [hr1e, hr2e, xa, xb, xe1, xe2, hbt]
    have h1 : arg ((((basePointOfExpNegDepth g)⁻¹ * (1 - rb) : ℝ) : ℂ) / ((basePointOfExpNegDepth g * (1 - ra) : ℝ) : ℂ)) = 0 :=
      arg_eq_zero_of_eq_nonneg_real _ (((basePointOfExpNegDepth g)⁻¹ * (1 - rb)) / (basePointOfExpNegDepth g * (1 - ra))) (by rw [ofReal_div]) (div_pos hB' hA).le
    have h2 : arg (-((-(basePointOfExpNegDepth g * (1 - rd))⁻¹ : ℝ) : ℂ) / ((((basePointOfExpNegDepth g)⁻¹ * (1 - rb) : ℝ) : ℂ))) = 0 :=
      arg_eq_zero_of_eq_nonneg_real _ ((basePointOfExpNegDepth g * (1 - rd))⁻¹ / ((basePointOfExpNegDepth g)⁻¹ * (1 - rb))) (by push_cast; ring)
        (div_pos (inv_pos.2 hD) hB').le
    have h3 : arg ((((-((basePointOfExpNegDepth g)⁻¹ * (1 - rc))⁻¹ : ℝ) : ℂ) / ((-(basePointOfExpNegDepth g * (1 - rd))⁻¹ : ℝ) : ℂ)) *
        exp (((2 * (0 : ℝ) : ℝ) : ℂ) * I)) = 0 :=
      arg_eq_zero_of_eq_nonneg_real _ (((basePointOfExpNegDepth g)⁻¹ * (1 - rc))⁻¹ / (basePointOfExpNegDepth g * (1 - rd))⁻¹)
        (by rw [show (((2 * (0 : ℝ) : ℝ) : ℂ) * I) = 0 by simp, Complex.exp_zero, mul_one]
            push_cast; ring)
        (div_pos (inv_pos.2 hC) (inv_pos.2 hD)).le
    have h4 : arg (-((-((basePointOfExpNegDepth g)⁻¹ * (1 - rc))⁻¹ : ℝ) : ℂ) / ((basePointOfExpNegDepth g * (1 - ra) : ℝ) : ℂ)) = 0 :=
      arg_eq_zero_of_eq_nonneg_real _ (((basePointOfExpNegDepth g)⁻¹ * (1 - rc))⁻¹ / (basePointOfExpNegDepth g * (1 - ra))) (by push_cast; ring)
        (div_pos (inv_pos.2 hC) hA).le
    rw [h1, h2, h3, h4]; ring

end MonopoleEquations.RealBasePointBounds
