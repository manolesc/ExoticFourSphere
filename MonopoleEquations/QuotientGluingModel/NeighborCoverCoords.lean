import MonopoleEquations.QuotientGluingModel.OppositeTubeLabels
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ChartInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem scaledLogNorm_eq_neighborLogRadius_of_chart_eq (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hne : D ≠ D') (j : Fin 3)
    (huniq : ∀ i, neighbor D i = D' → i = j) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain D')
    (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' p') : g.scaledLogNorm p'.1 = neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) := by
  obtain ⟨i, hi, h, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' he
  rw [← huniq i hi.symm]; exact h

theorem neighborOffset_horizontalDeck_zero (w : ℂ) : g.neighborOffset .horizontalDeck 0 w = g.scaledLogNorm w + 500 := by simp [GluingData.neighborOffset]
theorem neighborOffset_horizontalDeck_one (w : ℂ) : g.neighborOffset .horizontalDeck 1 w = 500 - g.scaledLogNorm w := by simp [GluingData.neighborOffset]
theorem neighborOffset_horizontalDeck_two (w : ℂ) : g.neighborOffset .horizontalDeck 2 w = g.scaledLogNorm (localCoordAtOne w) + 1000 := by simp [GluingData.neighborOffset]
theorem neighborOffset_horizontalNeg_two (w : ℂ) : g.neighborOffset .horizontalNeg 2 w = g.scaledLogNorm (localCoordAtOne w) + 1000 := by simp [GluingData.neighborOffset]

theorem two_mul_conj_add_sq_ne_zero_of_lt_scaledLogNorm (hP : g.CutoffProfileProperties) {ζ : ℂ} (h : -1001 < g.scaledLogNorm ζ) : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
  intro e
  have hq := expNegDepth_pos g
  have hn : 2 * ‖ζ‖ = g.expNegDepth ^ 2 := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left e)
    simpa [norm_mul, abs_of_pos hq] using this
  have hpos : 0 < ‖ζ‖ := by nlinarith
  have hle : logNorm ζ ≤ -2 * g.depth := by
    unfold logNorm
    have h1 : Real.log ‖ζ‖ ≤ Real.log (g.expNegDepth ^ 2) := Real.log_le_log hpos (by nlinarith)
    rw [Real.log_pow, GluingData.expNegDepth, Real.log_exp] at h1; push_cast at h1; linarith
  have hr := hundred_le_heightUnit g hP
  have : -1001 * g.heightUnit < logNorm ζ := by rw [GluingData.scaledLogNorm, lt_div_iff₀ (by linarith)] at h; linarith
  unfold GluingData.heightUnit at this hr; linarith [hP.depth_ge]

theorem hasCoverCoords_horizontalGluing_of_horizontalDeck (hP : g.CutoffProfileProperties) (hN : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties)
    (hJ2 : ∀ p ∈ g.tubeStrip .horizontal 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .horizontalDeck p' → g.scaledLogNorm p'.1 < 50 →
      ∃ r ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .horizontalNeg r ∧ r.1 = conj p'.1 ∧
        localCoordAtOne r.2 = -g.expNegDepth ^ 2 / conj (localCoordAtOne p'.2))
    {y : ComplexTwoSpace} {a b : LabeledPiece × ComplexTwoSpace} {p : ComplexTwoSpace} (ha : a.1 = (.middle, true)) (hp : p ∈ g.tubeStrip .horizontalDeck 1) {j : ℤ}
    (hpa : g.normalizedTubeChart .horizontalDeck p = a.2) (hp2 : p.2 = exp (y.2 - j * g.depth))
    (hy1 : y.1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I))
    (hG : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) a b) : g.HasCoverCoords y b := by
  obtain ⟨-, hbM, hb2, ham, hbm, q, hq, q', hq', hqa, hqb, hlr, rfl⟩ := hG
  have hqS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hq (by rw [hqa]; exact ham) hlr
  have hpd := (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1
  have key := scaledLogNorm_eq_neighborLogRadius_of_chart_eq g hN (D := .horizontalDeck) (D' := .horizontal) (by decide) 2 (by decide) hpd hq (hpa.trans hqa.symm)
  simp only [neighborOffset_horizontalDeck_two] at key
  change g.scaledLogNorm q.1 = g.scaledLogNorm (localCoordAtOne p.2) + 1000 at key
  have hq1 := scaledLogNorm_bounds_of_mem_tubeStrip g hqS
  have hlg := logNorm_lt_mul_of_scaledLogNorm_lt g hP (c := -999) (by linarith) (by norm_num)
  obtain ⟨hζ0, hζs⟩ := ne_zero_and_norm_lt_of_logNorm_lt (z := localCoordAtOne p.2) (by linarith)
  have hnear := norm_sub_one_le_of_norm_localCoordAtOne_le (w := p.2) (by linarith) hζ0
  have hn1 : ‖p.2 - 1‖ < 1 / 4 := by linarith
  have hden := two_mul_conj_add_sq_ne_zero_of_lt_scaledLogNorm g hP (ζ := localCoordAtOne p.2) (by linarith)
  obtain ⟨r, hr, hrb, hr1, hr2⟩ := hJ2 q hqS p hpd (hqa.trans hpa.symm) (by linarith [(scaledLogNorm_bounds_of_mem_tubeStrip g hp).2])
  have hp0 : p.2 ≠ 0 := hp.2.1
  have hXb : localCoordAtOne (g.horizontalNegBaseCoord (localCoordAtOne p.2)) = -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne p.2) := localCoordAtOne_horizontalNegBaseCoord g hζ0 hden
  have hX0 : -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne p.2) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (ofReal_expNegDepth_ne_zero g))) (by simpa using hζ0)
  have hr2' : r.2 = g.horizontalNegBaseCoord (localCoordAtOne p.2) := by
    apply localCoordAtOne_inj (by rw [hr2, hXb])
    · exact add_one_ne_zero_of_localCoordAtOne_ne_zero (by rw [hr2]; exact hX0)
    · exact add_one_ne_zero_of_localCoordAtOne_ne_zero (by rw [hXb]; exact hX0)
  obtain ⟨n, hnn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hp2.symm.trans (Complex.exp_log hp0).symm)
  have hz : y.2 - g.torusLattice j n = Complex.log p.2 := by
    unfold GluingData.torusLattice; linear_combination hnn
  have hrS : r ∈ g.tubeStrip .horizontalNeg 1 := by
    refine mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hr (by rw [← hrb, hqb]; exact hbm) ?_
    rw [hr1, scaledLogNorm_conj]; exact (scaledLogNorm_bounds_of_mem_tubeStrip g hp).2
  have hbe : g.twists.areaTwist (g.areaCoord (logNorm p.2)) = 0 := areaTwist_areaCoord_eq_zero_of_abs_lt_one g (abs_logNorm_lt_one_of_norm_sub_one_lt hn1)
  right
  refine ⟨?_, r, hrS, j, n, by rw [← hrb, hqb], ?_, ?_, ?_⟩
  · exact Prod.ext hbM (by rw [hb2, ha]; rfl)
  · rw [hz]; exact norm_log_lt_one_of_norm_sub_one_lt hn1
  · rw [hz, Complex.exp_log hp0]; exact hr2'
  · rw [hy1, hbe, hr1]; simp

theorem hasCoverCoords_verticalGluing_of_horizontalDeck (hP : g.CutoffProfileProperties) (hM : g.MiddleDomainProperties)
    (hJ3 : ∀ p ∈ g.tubeStrip .verticalInvDeck 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalDeck p' →
      g.horizontalDeckPeriodMap p' ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .vertical (verticalGluingMap p) = g.normalizedTubeChart .horizontalDeck (g.horizontalDeckPeriodMap p'))
    {y : ComplexTwoSpace} {a b : LabeledPiece × ComplexTwoSpace} {p : ComplexTwoSpace} (ha : a.1 = (.middle, true)) (hp : p ∈ g.tubeStrip .horizontalDeck 1) {j : ℤ}
    (hpa : g.normalizedTubeChart .horizontalDeck p = a.2) (hp2 : p.2 = exp (y.2 - j * g.depth))
    (hy1 : y.1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I))
    (hG : g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) a b) : g.HasCoverCoords y b := by
  obtain ⟨-, hbM, hb2, ham, hbm, q, hq, q', hq', hqa, hqb, hlr, rfl⟩ := hG
  have hqS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hq (by rw [hqa]; exact ham) hlr
  have hpd := (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1
  obtain ⟨hper, hpb⟩ := hJ3 q hqS p hpd (hqa.trans hpa.symm)
  have hp0 : p.2 ≠ 0 := hp.2.1
  have hperS : g.horizontalDeckPeriodMap p ∈ g.tubeStrip .horizontalDeck 1 := by
    refine mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hper (by rw [← hpb, hqb]; exact hbm) ?_
    simp only [GluingData.horizontalDeckPeriodMap]; rw [scaledLogNorm_neg]; exact (scaledLogNorm_bounds_of_mem_tubeStrip g hp).2
  have hlg : logNorm ((g.expNegDepth : ℂ) * p.2) = logNorm p.2 + (-1 : ℤ) * g.depth := by
    rw [logNorm_mul (ofReal_expNegDepth_ne_zero g) hp0, logNorm_expNegDepth]; push_cast; ring
  left
  refine ⟨?_, g.horizontalDeckPeriodMap p, hperS, j + 1, by rw [← hpb, hqb], ?_, ?_⟩
  · exact Prod.ext hbM (by rw [hb2, ha]; rfl)
  · simp only [GluingData.horizontalDeckPeriodMap, GluingData.expNegDepth]; rw [hp2]; push_cast
    rw [← Complex.exp_add]; congr 1; ring
  · simp only [GluingData.horizontalDeckPeriodMap]
    rw [hlg, areaCoord_add_int_mul_depth, show g.areaCoord (logNorm p.2) + ((-1 : ℤ) : ℝ) = g.areaCoord (logNorm p.2) + ((-1 : ℤ) : ℝ) from rfl,
      areaTwist_add_int, exp_pi_mul_add_int_mul_I, hy1]
    simp

end MonopoleEquations.ChartInjectivity
