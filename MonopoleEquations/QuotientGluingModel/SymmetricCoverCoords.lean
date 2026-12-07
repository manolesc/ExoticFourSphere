import MonopoleEquations.QuotientGluingModel.NeighborCoverCoords
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ChartInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem hasCoverCoords_verticalGluing_symm_of_horizontalDeck (hP : g.CutoffProfileProperties) (hN : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties) (hW2 : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap)
    (hJ3 : ∀ p ∈ g.tubeStrip .verticalInvDeck 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalDeck p' →
      g.horizontalDeckPeriodMap p' ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .vertical (verticalGluingMap p) = g.normalizedTubeChart .horizontalDeck (g.horizontalDeckPeriodMap p'))
    (hF1 : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff)
    {y : ComplexTwoSpace} {a b : LabeledPiece × ComplexTwoSpace} {p : ComplexTwoSpace} (ha : a.1 = (.middle, true)) (hp : p ∈ g.tubeStrip .horizontalDeck 1) {j : ℤ}
    (hpa : g.normalizedTubeChart .horizontalDeck p = a.2) (hp2 : p.2 = exp (y.2 - j * g.depth))
    (hy1 : y.1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I))
    (hG : g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) b a) : g.HasCoverCoords y b := by
  have hG0 := hG
  obtain ⟨hbM, -, ha2, hbm, ham, q, hq, q', hq', hqb, hqa, hlr, rfl⟩ := hG
  have hqS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hq (by rw [hqb]; exact hbm) hlr
  have hq'lr := (hW2.2 q hqS).1
  have hpd := (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1
  have key := scaledLogNorm_eq_neighborLogRadius_of_chart_eq g hN (D := .horizontalDeck) (D' := .vertical) (by decide) 0 (by decide) hpd hq'
    (hpa.trans hqa.symm)
  simp only [neighborOffset_horizontalDeck_zero] at key
  change g.scaledLogNorm (verticalGluingMap q).1 = g.scaledLogNorm p.2 + 500 at key
  have hq1 := scaledLogNorm_bounds_of_mem_tubeStrip g hqS
  have hp0 : p.2 ≠ 0 := hp.2.1
  have hp1 : p.1 ≠ 0 := hp.1
  have hq0 := ofReal_expNegDepth_ne_zero g
  obtain ⟨pt, hpt⟩ : ∃ pt : ComplexTwoSpace, pt = (-p.1, p.2 / (g.expNegDepth : ℂ)) := ⟨_, rfl⟩
  have hpt1 : pt.1 = -p.1 := by rw [hpt]
  have hpt2 : pt.2 = p.2 / (g.expNegDepth : ℂ) := by rw [hpt]
  have hlrpt : g.scaledLogNorm pt.2 = g.scaledLogNorm p.2 + 1000 := by
    rw [hpt2, div_eq_mul_inv, scaledLogNorm_mul g hp0 (inv_ne_zero hq0), scaledLogNorm_inv, scaledLogNorm_expNegDepth g hP]; ring
  have hbig : 3 ≤ ‖pt.2‖ := by
    have := mul_le_logNorm_of_lt_scaledLogNorm g hP (c := 499) (z := pt.2) (by linarith) (by norm_num)
    exact le_of_lt (three_lt_norm_of_two_lt_logNorm (by linarith))
  have hXlr : 0 ≤ g.scaledLogNorm (localCoordAtOne pt.2) := div_nonneg (logNorm_localCoordAtOne_nonneg_of_three_le_norm hbig) (by linarith [hundred_le_heightUnit g hP])
  have hptS : pt ∈ g.tubeStrip .horizontalDeck 1 := by
    refine ⟨by rw [hpt1]; exact neg_ne_zero.2 hp1, by rw [hpt2]; exact div_ne_zero hp0 hq0, ?_, ?_, ?_, ?_⟩
    · intro h1
      have : g.scaledLogNorm pt.2 = 0 := by rw [h1]; simp [GluingData.scaledLogNorm, logNorm]
      linarith
    · rw [hpt1, scaledLogNorm_neg]; exact (scaledLogNorm_bounds_of_mem_tubeStrip g hp).1
    · rw [hpt1, scaledLogNorm_neg]; exact (scaledLogNorm_bounds_of_mem_tubeStrip g hp).2
    · intro jj
      refine ⟨?_, by norm_num [logCellCoords]⟩
      fin_cases jj
      · show -1 < g.neighborOffset .horizontalDeck 0 pt.2; rw [neighborOffset_horizontalDeck_zero]; linarith
      · show -1 < g.neighborOffset .horizontalDeck 1 pt.2; rw [neighborOffset_horizontalDeck_one]; linarith
      · show -1 < g.neighborOffset .horizontalDeck 2 pt.2; rw [neighborOffset_horizontalDeck_two]; linarith
  have hptd := mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hptS
  obtain ⟨qt, hqt, hqte⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontalDeck 1 pt hptd.1 (by rw [neighborOffset_horizontalDeck_one]; linarith)
  change qt ∈ g.normalizedTubeDomain .verticalInvDeck at hqt
  change g.normalizedTubeChart .verticalInvDeck qt = g.normalizedTubeChart .horizontalDeck pt at hqte
  have key2 := scaledLogNorm_eq_neighborLogRadius_of_chart_eq g hN (D := .horizontalDeck) (D' := .verticalInvDeck) (by decide) 1 (by decide) hptd.1 hqt hqte.symm
  simp only [neighborOffset_horizontalDeck_one] at key2
  change g.scaledLogNorm qt.1 = 500 - g.scaledLogNorm pt.2 at key2
  have hqtS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hqt (by rw [hqte]; exact hptd.2) (by linarith)
  obtain ⟨-, hqa'⟩ := hJ3 qt hqtS pt hptd.1 hqte
  have hper : g.horizontalDeckPeriodMap pt = p := by
    apply Prod.ext
    · simp [GluingData.horizontalDeckPeriodMap, hpt1]
    · simp only [GluingData.horizontalDeckPeriodMap]; rw [hpt2]; field_simp
  rw [hper, hpa] at hqa'
  have hG' : g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) ((.middle, true), g.normalizedTubeChart .verticalInvDeck qt) a :=
    ⟨rfl, by rw [ha], by rw [ha]; rfl, by rw [hqte]; exact hptd.2, ham, qt, hqt, verticalGluingMap qt,
      (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM (hW2.1.mapsTo hqtS)).1, rfl, hqa', (scaledLogNorm_bounds_of_mem_tubeStrip g hqtS).2, rfl⟩
  have hra : IdentityRel g.pieceDomain a a := identityRel_self_of_mem_middleDomain g (by rw [ha]) ham
  obtain ⟨-, hbb⟩ := hF1.rel_of_fold_of_rel a a b _ (Or.inr (Or.inr hG0)) (Or.inr (Or.inr hG')) hra
  subst hbb
  have hlg : logNorm pt.2 = logNorm p.2 + ((1 : ℤ) : ℝ) * g.depth := by
    rw [hpt2, div_eq_mul_inv, logNorm_mul hp0 (inv_ne_zero hq0), logNorm_inv, logNorm_expNegDepth]; push_cast; ring
  left
  refine ⟨rfl, pt, hptS, j - 1, hqte.symm, ?_, ?_⟩
  · rw [hpt2, hp2]; simp only [GluingData.expNegDepth]; push_cast
    rw [← Complex.exp_sub]; congr 1; ring
  · rw [hlg, areaCoord_add_int_mul_depth, areaTwist_add_int, exp_pi_mul_add_int_mul_I, hy1, hpt1]
    simp

theorem hasCoverCoords_horizontalGluing_symm_of_horizontalNeg (hP : g.CutoffProfileProperties) (hN : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties) (hW1 : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
    (hJ2 : ∀ p ∈ g.tubeStrip .horizontal 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .horizontalDeck p' → g.scaledLogNorm p'.1 < 50 →
      ∃ r ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .horizontalNeg r ∧ r.1 = conj p'.1 ∧
        localCoordAtOne r.2 = -g.expNegDepth ^ 2 / conj (localCoordAtOne p'.2))
    (hF1 : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff)
    {y : ComplexTwoSpace} {a b : LabeledPiece × ComplexTwoSpace} {p : ComplexTwoSpace} (ha : a.1 = (.middle, false)) (hp : p ∈ g.tubeStrip .horizontalNeg 1) {j k : ℤ}
    (hpa : g.normalizedTubeChart .horizontalNeg p = a.2) (hn : ‖y.2 - g.torusLattice j k‖ < 1)
    (hp2 : p.2 = g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k)))) (hy1 : y.1 = conj p.1)
    (hG : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) b a) : g.HasCoverCoords y b := by
  have hG0 := hG
  obtain ⟨hbM, -, ha2, hbm, ham, q, hq, q', hq', hqb, hqa, hlr, rfl⟩ := hG
  have hqS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hq (by rw [hqb]; exact hbm) hlr
  have hq'lr := (hW1.2 q hqS).1
  have hpd := (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1
  have key := scaledLogNorm_eq_neighborLogRadius_of_chart_eq g hN (D := .horizontalNeg) (D' := .horizontalNegDeck) (by decide) 2 (by decide) hpd hq'
    (hpa.trans hqa.symm)
  simp only [neighborOffset_horizontalNeg_two] at key
  change g.scaledLogNorm (horizontalGluingMap q).1 = g.scaledLogNorm (localCoordAtOne p.2) + 1000 at key
  have hq1 := scaledLogNorm_bounds_of_mem_tubeStrip g hqS
  obtain ⟨z, hz⟩ : ∃ z, z = y.2 - g.torusLattice j k := ⟨_, rfl⟩
  rw [← hz] at hn hp2
  have hp0 : p.2 ≠ 0 := hp.2.1
  have hq0 := ofReal_expNegDepth_ne_zero g
  have hζ0 : localCoordAtOne (exp z) ≠ 0 := by
    intro h0; rw [h0, horizontalNegBaseCoord_zero] at hp2
    have : localCoordAtOne p.2 = 0 := by rw [hp2]; simp [localCoordAtOne]
    rw [this, scaledLogNorm_zero] at key; linarith
  have hden := two_mul_conj_add_sq_ne_zero_of_baseCoord_ne_zero g (hp2 ▸ hp0)
  have hXp : localCoordAtOne p.2 = -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne (exp z)) := by rw [hp2]; exact localCoordAtOne_horizontalNegBaseCoord g hζ0 hden
  have hX0 : -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne (exp z)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hq0)) (by simpa using hζ0)
  have hlrX : g.scaledLogNorm (localCoordAtOne p.2) = -2000 - g.scaledLogNorm (localCoordAtOne (exp z)) := by
    rw [hXp, neg_div, scaledLogNorm_neg, div_eq_mul_inv,
      scaledLogNorm_mul g (pow_ne_zero _ hq0) (inv_ne_zero (by simpa using hζ0)), scaledLogNorm_inv, scaledLogNorm_conj, pow_two,
      scaledLogNorm_mul g hq0 hq0, scaledLogNorm_expNegDepth g hP]; ring
  have hw0 : exp z ≠ 0 := Complex.exp_ne_zero z
  have hw1 : exp z ≠ 1 := by intro h1; apply hζ0; rw [h1]; simp [localCoordAtOne]
  have hlgw : logNorm (exp z) = z.re := by simp [logNorm, Complex.norm_exp]
  have hre : |z.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hn
  have hr0 := hundred_le_heightUnit g hP
  have hlrw : |g.scaledLogNorm (exp z)| < 1 := by
    have h0r : (0 : ℝ) < g.heightUnit := by linarith
    rw [GluingData.scaledLogNorm, hlgw, abs_div, abs_of_pos h0r, div_lt_one h0r]; linarith
  rw [abs_lt] at hlrw
  obtain ⟨pt, hpt⟩ : ∃ pt : ComplexTwoSpace, pt = (conj p.1, exp z) := ⟨_, rfl⟩
  have hpt1 : pt.1 = conj p.1 := by rw [hpt]
  have hpt2 : pt.2 = exp z := by rw [hpt]
  have hptS : pt ∈ g.tubeStrip .horizontalDeck 1 := by
    refine ⟨by rw [hpt1]; simpa using hp.1, by rw [hpt2]; exact hw0, by rw [hpt2]; exact hw1, ?_, ?_, ?_⟩
    · rw [hpt1, scaledLogNorm_conj]; exact (scaledLogNorm_bounds_of_mem_tubeStrip g hp).1
    · rw [hpt1, scaledLogNorm_conj]; exact (scaledLogNorm_bounds_of_mem_tubeStrip g hp).2
    · intro jj
      refine ⟨?_, by norm_num [logCellCoords]⟩
      fin_cases jj
      · show -1 < g.neighborOffset .horizontalDeck 0 pt.2; rw [neighborOffset_horizontalDeck_zero, hpt2]; linarith
      · show -1 < g.neighborOffset .horizontalDeck 1 pt.2; rw [neighborOffset_horizontalDeck_one, hpt2]; linarith
      · show -1 < g.neighborOffset .horizontalDeck 2 pt.2; rw [neighborOffset_horizontalDeck_two, hpt2]; linarith
  have hptd := mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hptS
  obtain ⟨qt, hqt, hqte⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontalDeck 2 pt hptd.1 (by rw [neighborOffset_horizontalDeck_two, hpt2]; linarith)
  change qt ∈ g.normalizedTubeDomain .horizontal at hqt
  change g.normalizedTubeChart .horizontal qt = g.normalizedTubeChart .horizontalDeck pt at hqte
  have key2 := scaledLogNorm_eq_neighborLogRadius_of_chart_eq g hN (D := .horizontalDeck) (D' := .horizontal) (by decide) 2 (by decide) hptd.1 hqt hqte.symm
  simp only [neighborOffset_horizontalDeck_two] at key2
  change g.scaledLogNorm qt.1 = g.scaledLogNorm (localCoordAtOne pt.2) + 1000 at key2
  rw [hpt2] at key2
  have hqtS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hqt (by rw [hqte]; exact hptd.2) (by linarith)
  obtain ⟨r, hr, hrb, hr1, hr2⟩ := hJ2 qt hqtS pt hptd.1 hqte
    (by rw [hpt1, scaledLogNorm_conj]; linarith [(scaledLogNorm_bounds_of_mem_tubeStrip g hp).2])
  have hrp : r = p := by
    rw [hpt1] at hr1; rw [hpt2] at hr2
    apply Prod.ext
    · rw [hr1]; simp
    · apply localCoordAtOne_inj (by rw [hr2, hXp])
      · exact add_one_ne_zero_of_localCoordAtOne_ne_zero (by rw [hr2]; exact hX0)
      · exact add_one_ne_zero_of_localCoordAtOne_ne_zero (by rw [hXp]; exact hX0)
  rw [hrp, hpa] at hrb
  have hG' : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) ((.middle, true), g.normalizedTubeChart .horizontal qt) a :=
    ⟨rfl, by rw [ha], by rw [ha]; rfl, by rw [hqte]; exact hptd.2, ham, qt, hqt, horizontalGluingMap qt,
      (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM (hW1.1.mapsTo hqtS)).1, rfl, hrb, (scaledLogNorm_bounds_of_mem_tubeStrip g hqtS).2, rfl⟩
  have hra : IdentityRel g.pieceDomain a a := identityRel_self_of_mem_middleDomain g (by rw [ha]) ham
  obtain ⟨-, hbb⟩ := hF1.rel_of_fold_of_rel a a b _ (Or.inr (Or.inl hG0)) (Or.inr (Or.inl hG')) hra
  subst hbb
  left
  refine ⟨rfl, pt, hptS, j, hqte.symm, ?_, ?_⟩
  · rw [hpt2, hz, exp_sub_torusLattice]
  · rw [hpt2, hlgw, areaTwist_areaCoord_eq_zero_of_abs_lt_one g hre, hy1, hpt1]; simp

end MonopoleEquations.ChartInjectivity
