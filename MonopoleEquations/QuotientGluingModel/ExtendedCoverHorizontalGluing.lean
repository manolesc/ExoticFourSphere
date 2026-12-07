import MonopoleEquations.QuotientGluingModel.ExtendedCoverCoords
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExtendedCoverCharts
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem neighborOffset_horizontalDeck_one (w : ℂ) : g.neighborOffset .horizontalDeck 1 w = 500 - g.scaledLogNorm w := by simp [GluingData.neighborOffset]
theorem neighborOffset_horizontalDeck_two (w : ℂ) : g.neighborOffset .horizontalDeck 2 w = g.scaledLogNorm (localCoordAtOne w) + 1000 := by simp [GluingData.neighborOffset]

theorem scaledLogNorm_expNegDepth_mul (hL : g.depth ≠ 0) {z : ℂ} (hz : z ≠ 0) : g.scaledLogNorm ((g.expNegDepth : ℂ) * z) = g.scaledLogNorm z - 1000 := by
  rw [scaledLogNorm_eq, scaledLogNorm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expNegDepth_pos g),
    Real.log_mul (expNegDepth_pos g).ne' (norm_ne_zero_iff.mpr hz), GluingData.expNegDepth, Real.log_exp]
  field_simp; ring

theorem pairGluingSymm_horizontalDeckPeriodMap (hX : MemMiddleDomainIffTubeCoords) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties)
    (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap) (hJ : TubeChartsCompatibleAtCrossings) (hg : g.IsAdmissible) (hL0 : g.depth ≠ 0)
    {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hpM : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain) (hp' : p' ∈ g.normalizedTubeDomain .horizontalDeck)
    (hp'M : g.normalizedTubeChart .horizontalDeck p' ∈ g.middleDomain) (he : p' = g.horizontalDeckPeriodMap p) (b : Bool) :
    g.PairGluingSymm ((.middle, b), g.normalizedTubeChart .horizontalDeck p) ((.middle, b), g.normalizedTubeChart .horizontalDeck p') := by
  obtain ⟨-, h6, h7, -⟩ := scaledLogNorm_bounds_of_mem_middleDomain_horizontalDeck g hX hg hp hpM
  obtain ⟨-, h6', -, -⟩ := scaledLogNorm_bounds_of_mem_middleDomain_horizontalDeck g hX hg hp' hp'M
  rw [he] at h6'
  simp only [GluingData.horizontalDeckPeriodMap] at h6'
  rw [scaledLogNorm_expNegDepth_mul g hL0 hp.1] at h6'
  have hlt : g.neighborOffset .horizontalDeck 1 p.2 < 100 := by rw [neighborOffset_horizontalDeck_one]; linarith
  obtain ⟨r, hr, hre⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontalDeck 1 p hp hlt
  change r ∈ g.normalizedTubeDomain .verticalInvDeck at hr
  change g.normalizedTubeChart .verticalInvDeck r = g.normalizedTubeChart .horizontalDeck p at hre
  obtain ⟨j, hj, hlr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalDeck .verticalInvDeck (by decide) p hp r hr hre.symm
  have hj1 : j = 1 := by fin_cases j <;> simp [neighbor] at hj ⊢
  subst hj1
  have hlr' : g.scaledLogNorm r.1 = 500 - g.scaledLogNorm p.2 := by rw [hlr]; simp [neighborLogRadius, GluingData.neighborOffset]
  have hrS : r ∈ g.tubeStrip .verticalInvDeck 1 :=
    mem_tubeStrip_one_of_scaledLogNorm_lt_one g ((hM.mem_middleDomain_iff_mem_tubeStrip .verticalInvDeck r (by linarith)).1 ⟨hr, hre ▸ hpM⟩) (by linarith)
  obtain ⟨-, hJ3⟩ := (hJ g hg).2.2 r hrS p hp hre
  have hmS : verticalGluingMap r ∈ g.tubeStrip .vertical 1 := hW.2.1.1 hrS
  have hmd := (mem_middleDomain_of_mem_tubeStrip g hM hmS).1
  left; right
  refine ⟨rfl, rfl, by simp, hpM, hp'M, r, hr, verticalGluingMap r, hmd, hre, ?_, by linarith, rfl⟩
  rw [hJ3, he]

theorem localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by simp [localCoordAtOne, map_div₀, map_ofNat]

theorem norm_expNegDepth_div_conj_lt_cutoffRadius (hP : g.CutoffProfileProperties) {R : ℂ} (hR : R ≠ 0) (hl : -1 < g.scaledLogNorm R) :
    ‖(g.expNegDepth : ℂ) / conj R‖ < g.params.cutoffRadius / 4 := by
  have hL := hP.depth_ge
  obtain ⟨hd, hc0, hc1, hed⟩ := hP.tubeRadius_bounds
  rw [neg_div] at hed
  have hRn : 0 < ‖R‖ := norm_pos_iff.mpr hR
  have hlog : -(g.depth / 1000) < Real.log ‖R‖ := by
    rw [scaledLogNorm_eq, lt_div_iff₀ (by positivity)] at hl; linarith
  have hR' : Real.exp (-(g.depth / 1000)) < ‖R‖ := by
    rw [← Real.exp_log hRn]; exact Real.exp_lt_exp.mpr hlog
  have e : g.expNegDepth = Real.exp (-(999 / 1000 * g.depth)) * Real.exp (-(g.depth / 1000)) := by
    rw [GluingData.expNegDepth, ← Real.exp_add]; congr 1; ring
  have h4 : 4 * Real.exp (-(999 / 1000 * g.depth)) ≤ Real.exp (-(g.depth / 1000)) := by
    have : Real.exp (-(g.depth / 1000)) =
        Real.exp (-(999 / 1000 * g.depth)) * Real.exp (998 / 1000 * g.depth) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have := Real.add_one_le_exp (998 / 1000 * g.depth)
    have := Real.exp_pos (-(999 / 1000 * g.depth))
    nlinarith
  have hc4 : g.params.cutoffRadius ^ 4 ≤ g.params.cutoffRadius := by
    have h := pow_le_pow_of_le_one hc0.le (by linarith) (show 1 ≤ 4 by norm_num)
    simpa using h
  have hε : Real.exp (-(999 / 1000 * g.depth)) < g.params.cutoffRadius / 4 := by linarith
  have hεp := Real.exp_pos (-(999 / 1000 * g.depth))
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expNegDepth_pos g), Complex.norm_conj,
    div_lt_iff₀ hRn, e]
  nlinarith [mul_lt_mul_of_pos_left hR' hεp, mul_lt_mul_of_pos_right hε hRn]

theorem norm_two_add_div_two_sub_sub_one_lt {X : ℂ} {c : ℝ} (hc : c < 1) (h : ‖X‖ < c / 4) : ‖(2 + X) / (2 - X) - 1‖ < c / 2 := by
  have hn : (1 : ℝ) ≤ ‖2 - X‖ := by
    have := norm_sub_norm_le (2 : ℂ) X
    norm_num at this; linarith
  have h2 : 2 - X ≠ 0 := by intro e; rw [e, norm_zero] at hn; norm_num at hn
  rw [show (2 + X) / (2 - X) - 1 = 2 * X / (2 - X) by field_simp; ring, norm_div, norm_mul,
    div_lt_iff₀ (by linarith)]
  norm_num
  nlinarith [norm_nonneg X]

theorem normalizedTubeChart_horizontalGluingMap_eq (hP : g.CutoffProfileProperties) (hNr : g.FromNormalizedProperties) (hg : g.IsAdmissible) {p p' r : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNeg) (hr : r ∈ g.normalizedTubeDomain .horizontal)
    (hm : horizontalGluingMap r ∈ g.normalizedTubeDomain .horizontalNegDeck) (hrl : -1 < g.scaledLogNorm r.1) (hre : g.normalizedTubeChart .horizontal r = g.normalizedTubeChart .horizontalDeck p)
    (h1 : p'.1 = conj p.1) (h2 : localCoordAtOne p'.2 = -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne p.2)) :
    g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap r) = g.normalizedTubeChart .horizontalNeg p' := by
  have hC := hg.1.tubeOverlapsAtCorners
  obtain ⟨hd, hc0, hc1, hed⟩ := hP.tubeRadius_bounds
  have hq : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast (expNegDepth_pos g).ne'
  obtain ⟨c1, c2, c3, c4⟩ : IsNodeCorner g.params (g.fromNormalized .horizontal r) (g.fromNormalized .horizontalDeck p) := by
    rcases (hC .horizontal .horizontalDeck (by decide) _ hr.2.2 _ hp.2.2).mp hre with h | h
    · exact h
    · exact h.elim
  have c2' : ‖p.2 - 1‖ < g.params.cutoffRadius := c2
  have e23 := hNr.fromNormalized_horizontalDeck_of_norm_sub_one_le p (by rw [cutoffRadius]; linarith)
  rw [e23] at c3 c4
  have c1' : ‖r.2 - 1‖ < g.params.cutoffRadius := c1
  have c3' : r.1 * g.expNegDepth = -localCoordAtOne p.2 := c3
  have c4' : localCoordAtOne r.2 = p.1 * g.expNegDepth ^ 3 / localCoordAtOne p.2 := by
    have : -(p.1 * g.expNegDepth ^ 3 / localCoordAtOne p.2) = -localCoordAtOne r.2 := c4
    linear_combination this
  have hR0 : r.1 ≠ 0 := hNr.fst_ne_zero_of_mem_normalizedTubeDomain _ r hr
  have hcR : conj r.1 ≠ 0 := by simpa using hR0
  have hcA : conj (localCoordAtOne p.2) = -(conj r.1 * g.expNegDepth) := by
    have := congrArg conj c3'
    simp only [map_mul, Complex.conj_ofReal, map_neg] at this
    linear_combination this
  have hXp : localCoordAtOne p'.2 = g.expNegDepth / conj r.1 := by
    rw [h2, hcA]; field_simp
  have hsm := norm_expNegDepth_div_conj_lt_cutoffRadius g hP hR0 hrl
  have hp'1 : p'.2 + 1 ≠ 0 := by
    intro e
    have : localCoordAtOne p'.2 = 0 := by simp [localCoordAtOne, e]
    rw [hXp] at this
    exact div_ne_zero hq hcR this
  have hp'e : p'.2 = (2 + g.expNegDepth / conj r.1) / (2 - g.expNegDepth / conj r.1) := by
    rw [← hXp]; exact (two_add_div_two_sub_localCoordAtOne hp'1).symm
  have hnear : ‖p'.2 - 1‖ < g.params.cutoffRadius / 2 := by rw [hp'e]; exact norm_two_add_div_two_sub_sub_one_lt (by linarith) hsm
  have e13 := hNr.fromNormalized_horizontalNeg_of_norm_sub_one_le p' (by rw [cutoffRadius]; linarith)
  refine (hC .horizontalNegDeck .horizontalNeg (by decide) _ hm.2.2 _ hp'.2.2).mpr (Or.inl ?_)
  show IsNodeCorner g.params ((-(conj r.1)⁻¹ * g.expNegDepth, conj r.2)) (g.fromNormalized .horizontalNeg p')
  rw [e13]
  refine ⟨?_, by show ‖p'.2 - 1‖ < g.params.cutoffRadius; linarith, ?_, ?_⟩
  · show ‖conj r.2 - 1‖ < g.params.cutoffRadius
    rw [show conj r.2 - 1 = conj (r.2 - 1) by simp, Complex.norm_conj]; exact c1'
  · show -(conj r.1)⁻¹ * g.expNegDepth = -localCoordAtOne p'.2
    rw [hXp]; field_simp
  · show p'.1 * g.expNegDepth * localCoordAtOne p'.2 = -localCoordAtOne (conj r.2)
    rw [localCoordAtOne_conj, c4', h1, hXp, map_div₀, map_mul, map_pow, Complex.conj_ofReal, hcA]
    field_simp

end MonopoleEquations.ExtendedCoverCharts
