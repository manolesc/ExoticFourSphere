import MonopoleEquations.QuotientGluingModel.VerticalDeckChartGluing
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartGluing
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

lemma scaledLogNorm_neg_inv (z : ℂ) : g.scaledLogNorm (-z⁻¹) = - g.scaledLogNorm z := by
  rw [scaledLogNorm_def, scaledLogNorm_def, norm_neg, norm_inv, Real.log_inv, neg_div]

lemma scaledLogNorm_neg (z : ℂ) : g.scaledLogNorm (-z) = g.scaledLogNorm z := by rw [scaledLogNorm_def, scaledLogNorm_def, norm_neg]

lemma transitionAtZero_one_sub_inv (f : ℂ) (hf : f ≠ 0) : transitionAtZero (1 - f⁻¹) = localCoordAtOne f := by
  rcases eq_or_ne (f + 1) 0 with h | h
  · have : f = -1 := by linear_combination h
    subst this; norm_num [transitionAtZero, localCoordAtOne]
  · have h2 : (2 : ℂ) - (1 - f⁻¹) ≠ 0 := by
      intro h'; apply h; field_simp at h'; linear_combination h'
    simp only [transitionAtZero, localCoordAtOne]; rw [div_eq_div_iff h2 h]; field_simp; ring

lemma transitionAtInfinity_one_sub_inv (f : ℂ) (hf : f ≠ 0) : transitionAtInfinity (1 - f⁻¹) = -transitionAtZero f := by
  rcases eq_or_ne (2 - f) 0 with h | h
  · have : f = 2 := by linear_combination -h
    subst this; norm_num [transitionAtZero, transitionAtInfinity]
  · have h2 : 2 * (1 - f⁻¹) - 1 ≠ 0 := by
      intro h'; apply h; field_simp at h'; linear_combination -h'
    have h3 : -2 + f ≠ 0 := by intro h'; apply h; linear_combination -h'
    have h4 : f - 2 ≠ 0 := by intro h'; apply h; linear_combination -h'
    simp only [transitionAtZero, transitionAtInfinity]; rw [eq_neg_iff_add_eq_zero, div_add_div _ _ h2 h, div_eq_zero_iff]
    left; field_simp; ring

lemma localCoordAtOne_one_sub_inv (f : ℂ) (hf : f ≠ 0) : localCoordAtOne (1 - f⁻¹) = -transitionAtInfinity f := by
  rcases eq_or_ne (2 * f - 1) 0 with h | h
  · have : f = 1 / 2 := by linear_combination h / 2
    subst this; norm_num [localCoordAtOne, transitionAtInfinity]
  · have h2 : (1 - f⁻¹) + 1 ≠ 0 := by
      intro h'; apply h; field_simp at h'; linear_combination h'
    have h3 : -1 + f * 2 ≠ 0 := by intro h'; apply h; linear_combination h'
    have h4 : -1 + 2 * f ≠ 0 := by intro h'; apply h; linear_combination h'
    simp only [localCoordAtOne, transitionAtInfinity]; rw [eq_neg_iff_add_eq_zero, div_add_div _ _ h2 h, div_eq_zero_iff]
    left; field_simp; ring

lemma verticalGluingMap_mem_normalizedTubeDomain_of_mem_tubeStrip (hB : g.TubeNeighborProperties) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .verticalInvDeck 1) : verticalGluingMap p ∈ g.normalizedTubeDomain .vertical := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  apply hB.mem_normalizedTubeDomain_of_bounds .vertical (verticalGluingMap p)
  · simp [verticalGluingMap, h1]
  · simp only [verticalGluingMap]; intro h; apply h3
    have : p.2⁻¹ = 1 := by linear_combination -h
    exact inv_eq_one.1 this
  · simp only [verticalGluingMap]; intro h; apply h2
    have : p.2⁻¹ = 0 := by linear_combination -h
    exact inv_eq_zero.1 this
  · simp only [verticalGluingMap]; rw [scaledLogNorm_neg_inv, abs_neg, abs_lt]; constructor <;> linarith
  · intro j
    have a0 := (h6 0).1; have a1 := (h6 1).1; have a2 := (h6 2).1
    simp [neighborLogRadius, GluingData.neighborOffset] at a0 a1 a2
    simp only [verticalGluingMap]
    fin_cases j <;> simp [GluingData.neighborOffset, transitionAtZero_one_sub_inv _ h2, transitionAtInfinity_one_sub_inv _ h2, localCoordAtOne_one_sub_inv _ h2, scaledLogNorm_neg] <;> linarith

theorem normalizedTubeChart_verticalGluingMap_eq_horizontalDeckPeriodMap (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hB : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties) :
    ∀ p ∈ g.tubeStrip .verticalInvDeck 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalDeck p' →
      g.horizontalDeckPeriodMap p' ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .vertical (verticalGluingMap p) = g.normalizedTubeChart .horizontalDeck (g.horizontalDeckPeriodMap p') := by
  intro p hp p' hp' he
  have hpD := (mem_domain_and_middleDomain_of_mem_tubeStrip g hM hp).1
  have hp1 : p.1 ≠ 0 := hp.1
  have hp2 : p.2 ≠ 0 := hp.2.1
  have hp3 : p.2 ≠ 1 := hp.2.2.1
  have hq0 : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast (expNegDepth_pos g).ne'
  have hc := (hO.1.tubeOverlapsAtCorners .verticalInvDeck .horizontalDeck (by decide) _ hpD.2.2 _ hp'.2.2).1 he
  have hc' : IsCornerInfinityZero (g.fromNormalized .horizontalDeck p') (g.fromNormalized .verticalInvDeck p) := by simpa [IsCornerGluing] using hc
  obtain ⟨e1, e2, e3, e4⟩ := hp'.2.2
  obtain ⟨c1, c2⟩ := hc'
  simp only [GluingData.fromNormalized] at c1 c2 e1 e2 e3 e4
  have hdel := hA.tubeRadius_bounds
  have hdel1 : tubeRadius g.params < 1 / 100 := by
    have : g.params.cutoffRadius ^ 4 ≤ 1 := by
      have := pow_le_one₀ (n := 4) hdel.2.1.le (by linarith [hdel.2.2.1]); exact this
    linarith [hdel.1]
  have hv0n : ‖transitionAtZero p.2‖ < tubeRadius g.params := by
    rw [c2, norm_neg, norm_mul]
    calc _ ≤ ‖p'.1 * ↑g.expNegDepth ^ 3 / cutoffOneSubAtThreePoints p'.2‖ * max 1 ‖p'.2‖ := by gcongr; exact le_max_right _ _
      _ < _ := e2
  have hv00 : transitionAtZero p.2 ≠ 0 := by rw [c2]; exact neg_ne_zero.2 (mul_ne_zero e1 e3)
  have hr45 : neckProfileAtInfinity p.2 = 0 := neckProfileAtInfinity_eq_zero g hA (norm_le_of_norm_transitionAtZero_le hv00 (by linarith))
  rw [hr45, sub_zero] at c1
  obtain ⟨n1, n2⟩ := norm_fst_bounds_of_mem_tubeStrip g hA hp
  have hL := hA.depth_ge
  have hr : g.heightUnit = g.depth / 1000 := rfl
  have hpos : 0 < ‖p.1‖ := norm_pos_iff.2 hp1
  have hE : ‖((Real.exp (-g.depth / 2) : ℝ) : ℂ)‖ = Real.exp (-g.depth / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hw : ‖p'.2‖⁻¹ = ‖p.1‖ * Real.exp (-g.depth / 2) := by
    rw [← norm_inv, ← neg_neg (p'.2)⁻¹, ← c1, norm_neg, norm_mul, hE]
  have hsm : ‖p.1‖ * Real.exp (-g.depth / 2) ≤ 1 / 1000 := by
    calc ‖p.1‖ * Real.exp (-g.depth / 2) ≤ Real.exp g.heightUnit * Real.exp (-g.depth / 2) := by gcongr
      _ = Real.exp (g.heightUnit + -g.depth / 2) := (Real.exp_add _ _).symm
      _ ≤ 1 / (1 + 999) := exp_le_one_div_of_le_neg (by norm_num) (by rw [hr]; linarith)
      _ = 1 / 1000 := by norm_num
  have hw0 : 0 < ‖p'.2‖ := norm_pos_iff.2 e3
  have hbig : 1000 ≤ ‖p'.2‖ := by
    have : ‖p'.2‖⁻¹ ≤ 1 / 1000 := by rw [hw]; exact hsm
    rw [inv_le_comm₀ hw0 (by norm_num)] at this; simpa using this
  have hqw : ‖(g.expNegDepth : ℂ) * p'.2‖ ≤ 1 / 100 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expNegDepth_pos g)]
    have h' : ‖p'.2‖ = (‖p.1‖ * Real.exp (-g.depth / 2))⁻¹ := by rw [← hw, inv_inv]
    rw [h', ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : g.expNegDepth = Real.exp (-g.depth / 2 + g.heightUnit) * Real.exp (-g.heightUnit) * Real.exp (-g.depth / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; unfold GluingData.expNegDepth; ring_nf
    rw [this]
    have : Real.exp (-g.depth / 2 + g.heightUnit) ≤ 1 / 100 := by
      calc _ ≤ 1 / (1 + 99) := exp_le_one_div_of_le_neg (by norm_num) (by rw [hr]; linarith)
        _ = 1 / 100 := by norm_num
    have := Real.exp_pos (-g.depth / 2)
    have := Real.exp_pos (-g.depth / 2 + g.heightUnit)
    calc Real.exp (-g.depth / 2 + g.heightUnit) * Real.exp (-g.heightUnit) * Real.exp (-g.depth / 2)
        ≤ 1 / 100 * ‖p.1‖ * Real.exp (-g.depth / 2) := by gcongr
      _ = _ := by ring
  have hpp1 : cutoffOneSubAtThreePoints p'.2 = -p'.2 := hA.cutoffOneSub_eq_neg_of_le_norm _ (by unfold cutoffRadius; rw [show ((1:ℝ)/100)⁻¹ = 100 by norm_num]; linarith)
  have hqw0 : (g.expNegDepth : ℂ) * p'.2 ≠ 0 := mul_ne_zero hq0 e3
  have hpp2 : cutoffOneSubAtThreePoints ((g.expNegDepth : ℂ) * p'.2) = 1 := hA.cutoffOneSub_eq_one_of_norm_le _ hqw0 (by unfold cutoffRadius; exact hqw)
  have hqw1 : (g.expNegDepth : ℂ) * p'.2 ≠ 1 := by
    intro h; rw [h] at hqw; norm_num at hqw
  have hper : g.horizontalDeckPeriodMap p' ∈ g.normalizedTubeDomain .horizontalDeck := by
    refine ⟨hqw0, hqw1, ?_⟩
    refine ⟨?_, ?_, hqw0, hqw1⟩
    · simp only [GluingData.horizontalDeckPeriodMap, GluingData.fromNormalized, hpp2, div_one]
      exact mul_ne_zero (neg_ne_zero.2 (hN.fst_ne_zero_of_mem_normalizedTubeDomain .horizontalDeck p' hp')) (pow_ne_zero _ hq0)
    · simp only [GluingData.horizontalDeckPeriodMap, GluingData.fromNormalized, hpp2, div_one]
      rw [max_eq_left (by linarith), mul_one, norm_mul, norm_neg]
      rw [hpp1, max_eq_right (by linarith)] at e2
      have : ‖p'.1 * ↑g.expNegDepth ^ 3 / -p'.2‖ * ‖p'.2‖ = ‖p'.1‖ * ‖(g.expNegDepth : ℂ) ^ 3‖ := by
        rw [norm_div, norm_neg, norm_mul]; field_simp
      linarith
  refine ⟨hper, ?_⟩
  have hW := verticalGluingMap_mem_normalizedTubeDomain_of_mem_tubeStrip g hB hp
  apply (hO.1.tubeOverlapsAtCorners .vertical .horizontalDeck (by decide) _ hW.2.2 _ hper.2.2).2
  right
  show IsCornerZeroInfinity (g.fromNormalized .horizontalDeck (g.horizontalDeckPeriodMap p')) (g.fromNormalized .vertical (verticalGluingMap p))
  rw [hN.fromNormalized_verticalGluingMap p hp1 hp2 hp3]
  simp only [GluingData.horizontalDeckPeriodMap, GluingData.fromNormalized, GluingData.normalizedVerticalGluingMap, hpp2, div_one, hr45, sub_zero]
  constructor
  · rw [transitionAtInfinity_one_sub_inv _ hp2, c2, hpp1]; field_simp
  · rw [c1]; field_simp

end MonopoleEquations.TubeChartGluing
