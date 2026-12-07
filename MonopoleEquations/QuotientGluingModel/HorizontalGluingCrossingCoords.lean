import MonopoleEquations.QuotientGluingModel.VerticalCornerExclusion
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem crossing_coords_of_horizontalGluingMap (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) {p p' r : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal)
    (hp' : p' ∈ g.normalizedTubeDomain .horizontalDeck) (he : g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .horizontalDeck p') (hW : horizontalGluingMap p ∈ g.normalizedTubeDomain .horizontalNegDeck)
    (hr : r ∈ g.normalizedTubeDomain .horizontalNeg) (he2 : g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .horizontalNeg r) :
    ‖p'.2 - 1‖ < g.params.cutoffRadius ∧ localCoordAtOne p'.2 ≠ 0 ∧ r.1 = conj p'.1 ∧
      localCoordAtOne r.2 = -(g.expNegDepth : ℂ) ^ 2 / conj (localCoordAtOne p'.2) := by
  have hp1 : p.1 ≠ 0 := hN.fst_ne_zero_of_mem_normalizedTubeDomain .horizontal p hp
  have hp'1 : p'.1 ≠ 0 := hN.fst_ne_zero_of_mem_normalizedTubeDomain .horizontalDeck p' hp'
  have hq0 : (g.expNegDepth : ℂ) ≠ 0 := expNegDepth_ofReal_ne_zero g
  have hcp1 : conj p.1 ≠ 0 := (map_ne_zero _).2 hp1
  have hc : g.params.cutoffRadius < 1 / 1000 := hA.tubeRadius_bounds.2.2.1
  have hc' : IsNodeCorner g.params (g.fromNormalized .horizontal p) (g.fromNormalized .horizontalDeck p') := by
    simpa [IsCornerGluing] using isCornerGluing_of_normalizedTubeChart_eq g hO (by decide) hp hp' he
  obtain ⟨c1, c2, c3, c4⟩ := hc'
  have h2eq : (g.fromNormalized .horizontalDeck p').2 = p'.2 := rfl
  rw [h2eq] at c2 c3
  have hnear := hN.fromNormalized_horizontalDeck_of_norm_sub_one_le p' (by unfold cutoffRadius; linarith)
  rw [hnear] at c4
  simp only [GluingData.fromNormalized] at c1 c3 c4
  have hX'0 : localCoordAtOne p'.2 ≠ 0 := by
    intro h; rw [h, neg_zero] at c3; exact mul_ne_zero hp1 hq0 c3
  have c3' : localCoordAtOne p'.2 = -(p.1 * g.expNegDepth) := by linear_combination c3
  have hXp : localCoordAtOne p.2 = -(p'.1 * (g.expNegDepth : ℂ) ^ 2 / p.1) := by
    have : localCoordAtOne p.2 = p'.1 * (g.expNegDepth : ℂ) ^ 3 / localCoordAtOne p'.2 := by linear_combination c4
    rw [this, c3']; field_simp
  have hd' : IsNodeCorner g.params (g.fromNormalized .horizontalNegDeck (horizontalGluingMap p)) (g.fromNormalized .horizontalNeg r) := by
    simpa [IsCornerGluing] using isCornerGluing_of_normalizedTubeChart_eq g hO (by decide) hW hr he2
  obtain ⟨d1, d2, d3, d4⟩ := hd'
  have hn : ‖(g.fromNormalized .horizontalNeg r).2‖ = ‖r.2‖ := by
    simp [GluingData.fromNormalized, Complex.norm_exp]
  have hbt : g.twists.radialTwist (logNorm r.2) = 0 := by
    refine g.twists.radialTwist_eq_zero _ ?_
    have := abs_logNorm_lt_one_of_norm_sub_one_lt (w := (g.fromNormalized .horizontalNeg r).2) (by linarith)
    unfold logNorm at this ⊢; rw [hn] at this; exact this.le
  have hr2 : (g.fromNormalized .horizontalNeg r).2 = r.2 := by simp [GluingData.fromNormalized, hbt]
  rw [hr2] at d2
  have hn13 := hN.fromNormalized_horizontalNeg_of_norm_sub_one_le r (by unfold cutoffRadius; linarith)
  rw [hn13, hN.fromNormalized_horizontalGluingMap p hp1] at d3 d4
  rw [hN.fromNormalized_horizontalGluingMap p hp1] at d1
  simp only [GluingData.normalizedHorizontalGluingMap, GluingData.fromNormalized] at d3 d4
  rw [localCoordAtOne_conj, hXp] at d4
  simp only [map_mul, map_neg, map_div₀, map_pow, Complex.conj_ofReal] at d3 d4
  have hXr : localCoordAtOne r.2 = g.expNegDepth / conj p.1 := by
    have : localCoordAtOne r.2 = (g.expNegDepth : ℂ) ^ 2 / (conj p.1 * g.expNegDepth) := by linear_combination d3
    rw [this, div_eq_div_iff (mul_ne_zero hcp1 hq0) hcp1]; ring
  refine ⟨c2, hX'0, ?_, ?_⟩
  · rw [hXr] at d4
    field_simp at d4
    exact d4
  · rw [hXr, c3']
    simp only [map_mul, map_neg, Complex.conj_ofReal]
    field_simp

end MonopoleEquations.ExtendedCoverInjectivity
