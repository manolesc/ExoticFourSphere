import MonopoleEquations.QuotientGluingModel.TubeStripMembership
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartGluing
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

lemma ofReal_exp_ne_zero (t : ℝ) : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'

theorem exists_verticalInv_chart_horizontalGluingMap_of_verticalDeck (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hB : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties) :
    ∀ p ∈ g.tubeStrip .horizontal 1, ∀ p' ∈ g.normalizedTubeDomain .verticalDeck, g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .verticalDeck p' → g.scaledLogNorm p'.1 < 50 →
      ∃ r ∈ g.normalizedTubeDomain .verticalInv, g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .verticalInv r ∧ r.1 = conj p'.1 ∧
        transitionAtInfinity r.2 = -g.expNegDepth ^ 2 / conj (transitionAtInfinity p'.2) := by
  intro p hp p' hp' he hl
  have hpD := (mem_domain_and_middleDomain_of_mem_tubeStrip g hM hp).1
  have hp1 : p.1 ≠ 0 := hp.1
  have hq0 : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast (expNegDepth_pos g).ne'
  have hc := (hO.1.tubeOverlapsAtCorners .horizontal .verticalDeck (by decide) _ hpD.2.2 _ hp'.2.2).1 he
  have hc' : IsCornerZeroInfinity (g.fromNormalized .horizontal p) (g.fromNormalized .verticalDeck p') := by simpa [IsCornerGluing] using hc
  obtain ⟨c1, c2⟩ := hc'
  simp only [GluingData.fromNormalized] at c1 c2
  obtain ⟨sq1, sq2⟩ := expNegDepth_mul_norm_le_and_div_le_of_mem_tubeStrip g hA hp
  have hvi0 : transitionAtInfinity p'.2 ≠ 0 := by rw [← c1]; exact mul_ne_zero hp1 hq0
  have hvin : ‖transitionAtInfinity p'.2‖ = g.expNegDepth * ‖p.1‖ := by
    rw [← c1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expNegDepth_pos g)]; ring
  have hrV : neckProfileAtZero p'.2 = 0 := neckProfileAtZero_eq_zero g hA (three_le_norm_of_norm_transitionAtInfinity_le hvi0 (by rw [hvin]; linarith))
  rw [hrV, sub_zero] at c2
  have hp'1 : p'.1 ≠ 0 := hN.fst_ne_zero_of_mem_normalizedTubeDomain .verticalDeck p' hp'
  have hlr2 : g.scaledLogNorm p.2 = g.scaledLogNorm p'.1 - 500 := by
    rw [c2, scaledLogNorm_mul_exp g hp'1]
    have hr := heightUnit_pos g hA
    have : g.heightUnit = g.depth / 1000 := rfl
    have hL : g.depth ≠ 0 := by linarith [hA.depth_ge]
    rw [this]; field_simp; ring
  have hW := horizontalGluingMap_mem_normalizedTubeDomain g hB hp
  obtain ⟨r, hr, hre⟩ := hB.exists_normalizedTubeChart_neighbor_eq .horizontalNegDeck 0 (horizontalGluingMap p) hW (by
    simp only [horizontalGluingMap]; rw [neighborOffset_horizontalNegDeck_conj]; simp [GluingData.neighborOffset]; linarith)
  simp only [neighbor] at hr hre
  change r ∈ g.normalizedTubeDomain .verticalInv at hr
  change g.normalizedTubeChart .verticalInv r = g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) at hre
  refine ⟨r, hr, hre.symm, ?_⟩
  have hd := (hO.1.tubeOverlapsAtCorners .horizontalNegDeck .verticalInv (by decide) _ hW.2.2 _ hr.2.2).1 hre.symm
  have hd' : IsCornerZeroInfinity (g.fromNormalized .horizontalNegDeck (horizontalGluingMap p)) (g.fromNormalized .verticalInv r) := by simpa [IsCornerGluing] using hd
  rw [hN.fromNormalized_horizontalGluingMap p hp1] at hd'
  obtain ⟨d1, d2⟩ := hd'
  simp only [GluingData.normalizedHorizontalGluingMap, GluingData.fromNormalized] at d1 d2
  have hvr : transitionAtInfinity r.2 = -g.expNegDepth ^ 2 / conj (transitionAtInfinity p'.2) := by rw [← d1, ← c1]
  refine ⟨?_, hvr⟩
  have hvr0 : transitionAtInfinity r.2 ≠ 0 := by
    rw [hvr]; exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hq0)) ((map_ne_zero _).2 hvi0)
  have hvrn : ‖transitionAtInfinity r.2‖ = g.expNegDepth / ‖p.1‖ := by
    rw [← d1, norm_div, norm_neg, Complex.norm_conj, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (expNegDepth_pos g)]
    have : 0 < ‖p.1‖ := norm_pos_iff.2 hp1
    field_simp
  have hrV' : neckProfileAtZero r.2 = 0 := neckProfileAtZero_eq_zero g hA (three_le_norm_of_norm_transitionAtInfinity_le hvr0 (by rw [hvrn]; linarith))
  rw [hrV', sub_zero, c2, map_mul, Complex.conj_ofReal] at d2
  exact (mul_right_cancel₀ (ofReal_exp_ne_zero _) d2).symm

end MonopoleEquations.TubeChartGluing
