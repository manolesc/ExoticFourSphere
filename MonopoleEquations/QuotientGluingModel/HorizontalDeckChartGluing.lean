import MonopoleEquations.QuotientGluingModel.VerticalGluingMapChart
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartGluing
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

lemma two_mul_exp_le_exp_of_add_one_le {a b : ℝ} (h : a + 1 ≤ b) : 2 * Real.exp a ≤ Real.exp b := by
  have h1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  calc 2 * Real.exp a ≤ Real.exp 1 * Real.exp a := by gcongr
    _ = Real.exp (1 + a) := (Real.exp_add _ _).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)

lemma expNegDepth_div_norm_lt_of_mem_tubeStrip (hA : g.CutoffProfileProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    g.expNegDepth / ‖p.1‖ < Real.exp (-g.depth + g.heightUnit) := by
  obtain ⟨a, -⟩ := norm_fst_bounds_of_mem_tubeStrip g hA hp
  have hpos : 0 < ‖p.1‖ := lt_trans (Real.exp_pos _) a
  rw [div_lt_iff₀ hpos]
  calc g.expNegDepth = Real.exp (-g.depth + g.heightUnit) * Real.exp (-g.heightUnit) := by
          rw [← Real.exp_add]; unfold GluingData.expNegDepth; ring_nf
    _ < Real.exp (-g.depth + g.heightUnit) * ‖p.1‖ := by gcongr

lemma mem_setOfLogRadiusGe_of_mem_middleDomain {u : ComplexTwoSpace} (h : u ∈ g.middleDomain) : u ∈ g.setOfLogRadiusGe (-50) :=
  ⟨h.1, fun D p hp hu => by linarith [h.2.1 D p hp hu]⟩

theorem exists_horizontalNeg_chart_horizontalGluingMap_of_horizontalDeck (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hB : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties) :
    ∀ p ∈ g.tubeStrip .horizontal 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .horizontalDeck p' → g.scaledLogNorm p'.1 < 50 →
      ∃ r ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .horizontalNeg r ∧ r.1 = conj p'.1 ∧
        localCoordAtOne r.2 = -g.expNegDepth ^ 2 / conj (localCoordAtOne p'.2) := by
  intro p hp p' hp' he hl
  obtain ⟨hpD, hMt⟩ := mem_domain_and_middleDomain_of_mem_tubeStrip g hM hp
  have hp1 : p.1 ≠ 0 := hp.1
  have hp'1 : p'.1 ≠ 0 := hN.fst_ne_zero_of_mem_normalizedTubeDomain .horizontalDeck p' hp'
  have hq0 : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast (expNegDepth_pos g).ne'
  have hcp1 : conj p.1 ≠ 0 := (map_ne_zero _).2 hp1
  have hdel := hA.tubeRadius_bounds
  have hL := hA.depth_ge
  have hr0 : g.heightUnit = g.depth / 1000 := rfl
  have hc := (hO.1.tubeOverlapsAtCorners .horizontal .horizontalDeck (by decide) _ hpD.2.2 _ hp'.2.2).1 he
  have hc' : IsNodeCorner g.params (g.fromNormalized .horizontal p) (g.fromNormalized .horizontalDeck p') := by simpa [IsCornerGluing] using hc
  obtain ⟨c1, c2, c3, c4⟩ := hc'
  have h2eq : (g.fromNormalized .horizontalDeck p').2 = p'.2 := rfl
  rw [h2eq] at c2 c3
  have hnear := hN.fromNormalized_horizontalDeck_of_norm_sub_one_le p' (by unfold cutoffRadius; linarith)
  rw [hnear] at c4
  simp only [GluingData.fromNormalized] at c1 c3 c4
  have hX'0 : localCoordAtOne p'.2 ≠ 0 := by
    intro h; rw [h, neg_zero] at c3; exact mul_ne_zero hp1 hq0 c3
  have hXp : localCoordAtOne p.2 = p'.1 * g.expNegDepth ^ 3 / localCoordAtOne p'.2 := by linear_combination c4
  have hXp0 : localCoordAtOne p.2 ≠ 0 := by
    rw [hXp]; exact div_ne_zero (mul_ne_zero hp'1 (pow_ne_zero _ hq0)) hX'0
  have hrel : relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck p') < Real.exp (-g.depth / 100) := by
    by_contra hcon
    have := hM.lt_scaledLogNorm_of_le_relativeNormalSize .horizontalDeck p' hp' (by rw [← he]; exact mem_setOfLogRadiusGe_of_mem_middleDomain g hMt) (not_lt.1 hcon)
    linarith
  rw [hnear] at hrel
  simp only [relativeNormalSize] at hrel
  have hXpn : ‖localCoordAtOne p.2‖ < Real.exp (-g.depth / 100) := by
    calc ‖localCoordAtOne p.2‖ = ‖-(p'.1 * ↑g.expNegDepth ^ 3 / localCoordAtOne p'.2)‖ := by rw [hXp, norm_neg]
      _ ≤ ‖-(p'.1 * ↑g.expNegDepth ^ 3 / localCoordAtOne p'.2)‖ * max 1 ‖p'.2‖ :=
          le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)
      _ < _ := hrel
  set X : ℂ := (g.expNegDepth : ℂ) / conj p.1 with hXdef
  have hXn : ‖X‖ = g.expNegDepth / ‖p.1‖ := by
    rw [hXdef, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expNegDepth_pos g)]
  have hXs : ‖X‖ < Real.exp (-g.depth + g.heightUnit) := by rw [hXn]; exact expNegDepth_div_norm_lt_of_mem_tubeStrip g hA hp
  have hXs' : ‖X‖ ≤ 1 / 1000 := by rw [hXn]; exact (expNegDepth_mul_norm_le_and_div_le_of_mem_tubeStrip g hA hp).2
  have hX0 : X ≠ 0 := div_ne_zero hq0 hcp1
  have h2X : (2 : ℂ) - X ≠ 0 := by
    intro h; have : X = 2 := by linear_combination -h
    rw [this] at hXs'; norm_num at hXs'
  have h2X' : (2 : ℂ) + X ≠ 0 := by
    intro h; have : X = -2 := by linear_combination h
    rw [this] at hXs'; norm_num at hXs'
  set w : ℂ := (2 + X) / (2 - X) with hwdef
  have hXXw : localCoordAtOne w = X := by
    have : w + 1 ≠ 0 := by
      rw [hwdef]; intro h; field_simp at h
      have : (4 : ℂ) = 0 := by linear_combination h
      norm_num at this
    simp only [localCoordAtOne]; rw [div_eq_iff this, hwdef]; field_simp; ring
  have hw1 : w - 1 = 2 * X / (2 - X) := by rw [hwdef]; field_simp; ring
  have hn2X : 1 ≤ ‖(2 : ℂ) - X‖ := by
    have := norm_sub_norm_le (2 : ℂ) X; simp at this; linarith
  have hw1n : ‖w - 1‖ ≤ 2 * ‖X‖ := by
    rw [hw1, norm_div, norm_mul]; simp
    exact div_le_of_le_mul₀ (by linarith) (by positivity) (by nlinarith [norm_nonneg X])
  have hw1c : ‖w - 1‖ < g.params.cutoffRadius := by
    have : 2 * Real.exp (-g.depth + g.heightUnit) ≤ Real.exp (-g.depth / 1000) := two_mul_exp_le_exp_of_add_one_le (by rw [hr0]; linarith)
    linarith [hdel.1, hdel.2.2.2, show g.params.cutoffRadius ^ 4 / 1000 < g.params.cutoffRadius by
      have h0 := hdel.2.1; have h1 := hdel.2.2.1
      have : g.params.cutoffRadius ^ 4 ≤ g.params.cutoffRadius := by
        calc g.params.cutoffRadius ^ 4 = g.params.cutoffRadius * g.params.cutoffRadius ^ 3 := by ring
          _ ≤ g.params.cutoffRadius * 1 := by gcongr; exact pow_le_one₀ h0.le (by linarith)
          _ = g.params.cutoffRadius := mul_one _
      linarith]
  have hw1e : ‖w - 1‖ ≤ cutoffRadius / 2 := by unfold cutoffRadius; linarith
  have hwn : ‖w‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' w 1
    simp at this; linarith
  have hw0 : w ≠ 0 := by rw [hwdef]; exact div_ne_zero h2X' h2X
  have hw1' : w ≠ 1 := by
    intro h; rw [h, sub_self] at hw1
    have : 2 * X / (2 - X) = 0 := hw1.symm
    rcases div_eq_zero_iff.1 this with h' | h'
    · exact hX0 (by linear_combination h' / 2)
    · exact h2X h'
  set R1 : ℂ := -localCoordAtOne (conj p.2) with hR1
  have hR1c : R1 = -conj (localCoordAtOne p.2) := by rw [hR1, localCoordAtOne_conj]
  have hR10 : R1 ≠ 0 := by rw [hR1c]; exact neg_ne_zero.2 ((map_ne_zero _).2 hXp0)
  let r : ComplexTwoSpace := (R1 / (g.expNegDepth * X), w)
  have hnr : g.fromNormalized .horizontalNeg r = (R1, w) := by
    rw [hN.fromNormalized_horizontalNeg_of_norm_sub_one_le r hw1e]
    simp only [r, hXXw]; congr 1; field_simp
  have hrD : r ∈ g.normalizedTubeDomain .horizontalNeg := by
    refine ⟨hw0, hw1', ?_⟩
    rw [hnr]
    refine ⟨hR10, ?_, hw0, hw1'⟩
    show ‖R1‖ * max 1 ‖w‖ < tubeRadius g.params
    have : max 1 ‖w‖ ≤ 2 := max_le (by norm_num) hwn
    have hR1n : ‖R1‖ = ‖localCoordAtOne p.2‖ := by rw [hR1c, norm_neg, Complex.norm_conj]
    have h2 : 2 * Real.exp (-g.depth / 100) ≤ Real.exp (-g.depth / 1000) := two_mul_exp_le_exp_of_add_one_le (by linarith)
    calc ‖R1‖ * max 1 ‖w‖ ≤ ‖localCoordAtOne p.2‖ * 2 := by rw [hR1n]; gcongr
      _ < Real.exp (-g.depth / 100) * 2 := by gcongr
      _ < tubeRadius g.params := by linarith [hdel.2.2.2]
  have hW := horizontalGluingMap_mem_normalizedTubeDomain g hB hp
  refine ⟨r, hrD, ?_, ?_, ?_⟩
  · apply (hO.1.tubeOverlapsAtCorners .horizontalNegDeck .horizontalNeg (by decide) _ hW.2.2 _ hrD.2.2).2
    left
    show IsNodeCorner g.params (g.fromNormalized .horizontalNegDeck (horizontalGluingMap p)) (g.fromNormalized .horizontalNeg r)
    rw [hnr, hN.fromNormalized_horizontalGluingMap p hp1]
    simp only [GluingData.normalizedHorizontalGluingMap, GluingData.fromNormalized]
    refine ⟨?_, hw1c, ?_, ?_⟩
    · rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
      have := c1; simpa [GluingData.fromNormalized] using this
    · rw [hXXw, hXdef, map_mul, Complex.conj_ofReal]; field_simp
    · rfl
  · show R1 / (g.expNegDepth * X) = conj p'.1
    rw [hR1c, hXp, hXdef]
    have hc3 : localCoordAtOne p'.2 = -(p.1 * g.expNegDepth) := by linear_combination c3
    rw [hc3]
    simp only [map_div₀, map_mul, map_neg, map_pow, Complex.conj_ofReal]
    field_simp
  · show localCoordAtOne w = _
    rw [hXXw, hXdef]
    have hc3 : localCoordAtOne p'.2 = -(p.1 * g.expNegDepth) := by linear_combination c3
    rw [hc3, map_neg, map_mul, Complex.conj_ofReal]
    field_simp

end MonopoleEquations.TubeChartGluing
