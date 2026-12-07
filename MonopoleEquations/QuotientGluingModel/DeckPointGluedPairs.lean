import MonopoleEquations.QuotientGluingModel.ContinuityOfDeckTubePoints
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Metric
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

theorem eq_of_localCoordAtOne_eq_of_ne_zero {a b : ℂ} (h : localCoordAtOne a = localCoordAtOne b) (ha : localCoordAtOne a ≠ 0) : a = b := by
  have ha1 : a + 1 ≠ 0 := fun h1 => ha (by unfold localCoordAtOne; rw [h1, div_zero])
  have hb1 : b + 1 ≠ 0 := fun h1 => ha (by rw [h]; unfold localCoordAtOne; rw [h1, div_zero])
  unfold localCoordAtOne at h
  rw [div_eq_div_iff ha1 hb1] at h
  linear_combination h / 4

theorem norm_eq_one_of_scaledLogNorm_eq_zero {g : GluingData} (hP : g.CutoffProfileProperties) {x : ℂ} (hx : x ≠ 0) (h : g.scaledLogNorm x = 0) : ‖x‖ = 1 := by
  have hr := heightUnit_pos hP
  unfold GluingData.scaledLogNorm logNorm at h
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · rcases Real.log_eq_zero.1 h with h | h | h
    · exact absurd (norm_eq_zero.1 h) hx
    · exact h
    · linarith [norm_nonneg x]
  · linarith

theorem mem_tubeStrip_one_of_mem_middleDomain {g : GluingData} (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hd : p ∈ g.normalizedTubeDomain D)
    (hmt : g.normalizedTubeChart D p ∈ g.middleDomain) (hl : g.scaledLogNorm p.1 = 0) : p ∈ g.tubeStrip D 1 := by
  have h := (hM.mem_middleDomain_iff_mem_tubeStrip D p (by rw [hl]; norm_num)).1 ⟨hd, hmt⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [hl]; norm_num, h.2.2.2.2.2⟩

theorem exists_neighbor_of_neighborOffset_eq_zero {g : GluingData} (hN : g.TubeNeighborProperties) {p : ComplexTwoSpace} (hd : p ∈ g.normalizedTubeDomain .horizontalDeck) (j : Fin 3)
    (he : g.neighborOffset .horizontalDeck j p.2 = 0) :
    ∃ p' ∈ g.normalizedTubeDomain (neighbor .horizontalDeck j), g.normalizedTubeChart (neighbor .horizontalDeck j) p' = g.normalizedTubeChart .horizontalDeck p ∧ g.scaledLogNorm p'.1 = 0 := by
  obtain ⟨p', hp', heq⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontalDeck j p hd (by rw [he]; norm_num)
  refine ⟨p', hp', heq, ?_⟩
  have hne : TubeFace.horizontalDeck ≠ neighbor .horizontalDeck j := by fin_cases j <;> decide
  obtain ⟨i, hi, hl, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalDeck (neighbor .horizontalDeck j) hne p hd p' hp' heq.symm
  have hij : i = j := by fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hi; decide)
  subst hij
  rw [hl]; simp only [neighborLogRadius]; exact he

section
variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [Fact TubeCoordMembership] [Fact CoverCoordsPropertiesHold] [Fact BasicCutoffProperties] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact BubbleGluing.TubeChartsCompatibleAtCrossings]
  [Fact BubbleGluing.NormalizationPropertiesHold]

theorem areaTwist_areaCoord_zero : g.twists.areaTwist (g.areaCoord 0) = 0 := by rw [areaCoord_zero]; exact g.twists.areaTwist_eq_zero 0 (by norm_num)

theorem scaledLogNorm_mul_I_of_abs_eq_expNegDepth (hP : g.CutoffProfileProperties) {τ : ℝ} (hτ : |τ| = g.expNegDepth) : g.scaledLogNorm ((τ : ℂ) * I) = -1000 := by
  rw [← scaledLogNorm_expNegDepth hP]; unfold GluingData.scaledLogNorm logNorm
  rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hτ, Complex.norm_real,
    Real.norm_of_nonneg (expNegDepth_pos g).le]

theorem horizontalGluedPair_deckPoint_bubbleFacePoint (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (M : QuotientModel g C X) {v : ℝ} {j : ℤ}
    (hpt : horizontalDeckPoint C v j ∈ g.tubeStrip .horizontalDeck 1 ∧ horizontalDeckPoint C v j ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C v j) ∈ g.middlePieceAwayFromCorners)
    (ha : collarMapReAlongCurve C v - j * g.depth = 0) {τ : ℝ} (hτ : |τ| = g.expNegDepth) (hX : localCoordAtOne (exp ((v : ℂ) * I)) = τ * I)
    (hY : g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C v j) ∈ M.offFixedPiece) :
    M.HorizontalGluedPair (g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C v j)) (g.normalizedTubeChart .horizontalNeg (bubbleFacePoint C τ))
      (π + arg (-(g.normalizedTubeChart .horizontalNeg (bubbleFacePoint C τ)).1 / (g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C v j)).1)) := by
  have hN := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  have hM := (Fact.out : BubbleGluing.MiddleDomainPropertiesHold) g hg
  have hNr := (Fact.out : BubbleGluing.NormalizationPropertiesHold) g hg
  have hp2 : (horizontalDeckPoint C v j).2 = exp ((v : ℂ) * I) := by
    show exp (((collarMapReAlongCurve C v - j * g.depth : ℝ) : ℂ) + (v : ℂ) * I) = _
    rw [ha]; simp
  have her : g.neighborOffset .horizontalDeck 2 (horizontalDeckPoint C v j).2 = 0 := by
    simp only [GluingData.neighborOffset, Matrix.cons_val]
    rw [hp2, hX, scaledLogNorm_mul_I_of_abs_eq_expNegDepth hP hτ]; norm_num
  obtain ⟨p', hp', heq, hl⟩ := exists_neighbor_of_neighborOffset_eq_zero hN hpt.2.1 2 her
  change p' ∈ g.normalizedTubeDomain .horizontal at hp'
  change g.normalizedTubeChart .horizontal p' = _ at heq
  have hmt := (closedPieceMap_eq_tube_halfI_of_hasCoverCoords hg M (hasCoverCoords_horizontalDeckPoint C hpt.1)).1
  have hstrip := mem_tubeStrip_one_of_mem_middleDomain hM hp' (heq ▸ hmt) hl
  have hlr : g.scaledLogNorm (horizontalDeckPoint C v j).1 < 50 := by
    rw [scaledLogNorm_horizontalDeckPoint_fst]; have := scaledLogNorm_expCollarHeightHalf_pos_and_lt_one C hP; linarith
  obtain ⟨r, -, hreq, hr1, hr2⟩ := ((Fact.out : BubbleGluing.TubeChartsCompatibleAtCrossings) g hg).2.1 p' hstrip _ hpt.2.1 heq hlr
  have hτ0 : τ ≠ 0 := fun h => by rw [h, abs_zero] at hτ; exact (expNegDepth_pos g).ne' hτ.symm
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ0
  have hr_eq : r = bubbleFacePoint C τ := by
    apply Prod.ext
    · rw [hr1]
      show conj (expCollarHeightHalf C * exp (((-(π * g.twists.areaTwist (g.areaCoord (collarMapReAlongCurve C v - j * g.depth)))) : ℝ) * I)) = expCollarHeightHalf C
      rw [ha, areaTwist_areaCoord_zero]; simp [conj_expCollarHeightHalf]
    · apply eq_of_localCoordAtOne_eq_of_ne_zero
      · rw [hr2, hp2, hX]; show _ = localCoordAtOne (g.horizontalNegBaseCoord (τ * I)); rw [localCoordAtOne_horizontalNegBaseCoord g hτ0]
        rw [map_mul, conj_ofReal, conj_I]
        field_simp [I_ne_zero]
      · rw [hr2, hp2, hX, map_mul, conj_ofReal, conj_I]
        have : (g.expNegDepth : ℂ) ≠ 0 := ofReal_ne_zero.2 (expNegDepth_pos g).ne'
        simp [hτ', this, I_ne_zero]
  refine ⟨⟨p', hp', norm_eq_one_of_scaledLogNorm_eq_zero hP (hNr.fst_ne_zero_of_mem_normalizedTubeDomain .horizontal p' hp') hl, ⟨hpt.2.2, hY.2⟩, heq.symm, ?_⟩, rfl⟩
  rw [hreq, hr_eq]

theorem horizontalDeckPeriodMap_horizontalDeckPoint_three : g.horizontalDeckPeriodMap (horizontalDeckPoint C 3 (-1)) = horizontalDeckPoint C 3 0 := by
  apply Prod.ext
  · show -(expCollarHeightHalf C * exp (((-(π * g.twists.areaTwist (g.areaCoord (collarMapReAlongCurve C 3 - ((-1 : ℤ) : ℝ) * g.depth)))) : ℝ) * I)) =
      expCollarHeightHalf C * exp (((-(π * g.twists.areaTwist (g.areaCoord (collarMapReAlongCurve C 3 - ((0 : ℤ) : ℝ) * g.depth)))) : ℝ) * I)
    have e : g.areaCoord (collarMapReAlongCurve C 3 - ((-1 : ℤ) : ℝ) * g.depth) = g.areaCoord (collarMapReAlongCurve C 3 - ((0 : ℤ) : ℝ) * g.depth) + 1 := by
      rw [← g.areaCoord_add_depth]; congr 1; push_cast; ring
    rw [e, g.twists.areaTwist_add_one]
    have : exp (((-(π * (g.twists.areaTwist (g.areaCoord (collarMapReAlongCurve C 3 - ((0 : ℤ) : ℝ) * g.depth)) + 1))) : ℝ) * I) =
        -exp (((-(π * g.twists.areaTwist (g.areaCoord (collarMapReAlongCurve C 3 - ((0 : ℤ) : ℝ) * g.depth)))) : ℝ) * I) := by
      rw [show (((-(π * (g.twists.areaTwist (g.areaCoord (collarMapReAlongCurve C 3 - ((0 : ℤ) : ℝ) * g.depth)) + 1))) : ℝ) : ℂ) * I =
        (((-(π * g.twists.areaTwist (g.areaCoord (collarMapReAlongCurve C 3 - ((0 : ℤ) : ℝ) * g.depth)))) : ℝ) : ℂ) * I + (-(π : ℂ) * I) by
          push_cast; ring, Complex.exp_add]
      rw [show -(π : ℂ) * I = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
    rw [this]; ring
  · show (g.expNegDepth : ℂ) * exp (((collarMapReAlongCurve C 3 - ((-1 : ℤ) : ℝ) * g.depth : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I) =
      exp (((collarMapReAlongCurve C 3 - ((0 : ℤ) : ℝ) * g.depth : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I)
    unfold GluingData.expNegDepth; rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

theorem verticalGluedPair_horizontalDeckPoint_three (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (M : QuotientModel g C X)
    (hY : g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C 3 (-1)) ∈ M.offFixedPiece) :
    M.VerticalGluedPair (g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C 3 (-1))) (g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C 3 0)) 0 ∧
      ∃ r : ℝ, 0 < r ∧ (g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C 3 0)).1 = (r : ℂ) * (g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C 3 (-1))).1 := by
  have hN := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  have hM := (Fact.out : BubbleGluing.MiddleDomainPropertiesHold) g hg
  have hNr := (Fact.out : BubbleGluing.NormalizationPropertiesHold) g hg
  have hv := angleExpNegDepth_lt_one hP; have := Real.pi_gt_three
  obtain ⟨hs2, hd2, hpc2⟩ := horizontalDeckPoint_neg_one_mem_tubeStrip C hg hP (v := 3) le_rfl (by linarith)
  have hsg : collarMapReAlongCurve C 3 = -(g.depth / 2) := collarMapReAlongCurve_eq_neg_half_depth C (by norm_num) (by linarith)
  have her : g.neighborOffset .horizontalDeck 1 (horizontalDeckPoint C 3 (-1)).2 = 0 := by
    simp only [GluingData.neighborOffset, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [scaledLogNorm_horizontalDeckPoint_snd, hsg]; unfold GluingData.heightUnit; have := hP.depth_ge; field_simp; push_cast; ring
  obtain ⟨p', hp', heq, hl⟩ := exists_neighbor_of_neighborOffset_eq_zero hN hd2 1 her
  change p' ∈ g.normalizedTubeDomain .verticalInvDeck at hp'
  change g.normalizedTubeChart .verticalInvDeck p' = _ at heq
  have hmt := (closedPieceMap_eq_tube_halfI_of_hasCoverCoords hg M (hasCoverCoords_horizontalDeckPoint C hs2)).1
  have hstrip := mem_tubeStrip_one_of_mem_middleDomain hM hp' (heq ▸ hmt) hl
  obtain ⟨-, hW⟩ := ((Fact.out : BubbleGluing.TubeChartsCompatibleAtCrossings) g hg).2.2 p' hstrip _ hd2 heq
  rw [horizontalDeckPeriodMap_horizontalDeckPoint_three] at hW
  have hp0 := hNr.fst_ne_zero_of_mem_normalizedTubeDomain .verticalInvDeck p' hp'
  refine ⟨⟨⟨p', hp', norm_eq_one_of_scaledLogNorm_eq_zero hP hp0 hl, ⟨hpc2, hY.2⟩, heq.symm, hW.symm⟩, rfl⟩, ?_⟩
  refine ⟨Real.exp (-g.depth / 2 - neckProfileAtZero (verticalGluingMap p').2) * Real.exp (-g.depth / 2 - neckProfileAtInfinity p'.2), by positivity, ?_⟩
  rw [← hW, ← heq]
  show (verticalGluingMap p').1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (verticalGluingMap p').2) : ℝ) : ℂ) =
    _ * (-(p'.1 * ((Real.exp (-g.depth / 2 - neckProfileAtInfinity p'.2) : ℝ) : ℂ)))⁻¹
  have h2 : ((Real.exp (-g.depth / 2 - neckProfileAtInfinity p'.2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  show -p'.1⁻¹ * _ = _
  push_cast
  field_simp
end

end MonopoleEquations.BubbleCollarCurves
