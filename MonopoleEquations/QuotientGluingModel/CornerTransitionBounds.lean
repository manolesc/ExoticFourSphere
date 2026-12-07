import MonopoleEquations.QuotientGluingModel.ExpInjectiveOnUnitBall
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

lemma localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp only [localCoordAtOne, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]

lemma one_le_norm_transitionAtZero_of_three_le_norm {f : ℂ} (hf : 3 ≤ ‖f‖) : 1 ≤ ‖transitionAtZero f‖ := by
  have h1 : 2 - f ≠ 0 := by
    intro h; have : f = 2 := by linear_combination -h
    rw [this] at hf; norm_num at hf
  have hp : 0 < ‖2 - f‖ := norm_pos_iff.2 h1
  have e1 : ‖2 - f‖ ≤ 2 + ‖f‖ := by simpa using norm_sub_le (2 : ℂ) f
  rw [transitionAtZero, norm_div, norm_mul, le_div_iff₀ hp]
  simp; nlinarith

lemma three_le_norm_of_norm_transitionAtInfinity_le {f : ℂ} (h0 : transitionAtInfinity f ≠ 0) (h : ‖transitionAtInfinity f‖ ≤ 1 / 4) : 3 ≤ ‖f‖ := by
  have h1 : 2 * f - 1 ≠ 0 := by
    intro h'; apply h0; rw [transitionAtInfinity, h', div_zero]
  have hp : 0 < ‖2 * f - 1‖ := norm_pos_iff.2 h1
  have e : ‖transitionAtInfinity f‖ = 2 / ‖2 * f - 1‖ := by rw [transitionAtInfinity, norm_div]; simp
  rw [e, div_le_iff₀ hp] at h
  have e1 : ‖2 * f - 1‖ ≤ 2 * ‖f‖ + 1 := by
    have := norm_sub_le (2 * f) 1; simpa [norm_mul] using this
  linarith

lemma norm_le_of_norm_transitionAtZero_le {f : ℂ} (h0 : transitionAtZero f ≠ 0) (h : ‖transitionAtZero f‖ ≤ 1 / 100) : ‖f‖ ≤ 1 / 10 := by
  have h1 : 2 - f ≠ 0 := by
    intro h'; apply h0; rw [transitionAtZero, h', div_zero]
  have key : f * (2 + transitionAtZero f) = 2 * transitionAtZero f := by
    rw [transitionAtZero]; field_simp; ring
  have e1 : 2 - ‖transitionAtZero f‖ ≤ ‖2 + transitionAtZero f‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-transitionAtZero f); simpa [sub_neg_eq_add] using this
  have e2 : ‖f‖ * ‖2 + transitionAtZero f‖ = 2 * ‖transitionAtZero f‖ := by
    rw [← norm_mul, key, norm_mul]; simp
  nlinarith [norm_nonneg f, norm_nonneg (transitionAtZero f)]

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

theorem tubeRadius_params_lt (hA : g.CutoffProfileProperties) : tubeRadius g.params < 1 / 1000 := by
  obtain ⟨h1, h2, h3, -⟩ := hA.tubeRadius_bounds
  have : g.params.cutoffRadius ^ 4 ≤ 1 := pow_le_one₀ h2.le (by linarith)
  linarith

theorem isCornerGluing_of_normalizedTubeChart_eq (hO : g.IsAdmissible) {D D' : TubeFace} (hne : D ≠ D') {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (hp' : p' ∈ g.normalizedTubeDomain D') (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' p') :
    IsCornerGluing g.params D D' (g.fromNormalized D p) (g.fromNormalized D' p') ∨ IsCornerGluing g.params D' D (g.fromNormalized D' p') (g.fromNormalized D p) :=
  (hO.1.tubeOverlapsAtCorners D D' hne _ hp.2.2 _ hp'.2.2).1 he

theorem norm_fromNormalized_fst_mul_max_lt_tubeRadius {D : TubeFace} (hD : D = .horizontalNeg ∨ D = .horizontalDeck ∨ D = .horizontal ∨ D = .horizontalNegDeck) {p : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) :
    ‖(g.fromNormalized D p).1‖ * max 1 ‖(g.fromNormalized D p).2‖ < tubeRadius g.params := by
  have h := hp.2.2
  rcases hD with rfl | rfl | rfl | rfl <;> exact h.2.1

theorem norm_fromNormalized_fst_lt_tubeRadius {D : TubeFace} (hD : D = .horizontalNeg ∨ D = .horizontalDeck ∨ D = .horizontal ∨ D = .horizontalNegDeck) {p : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) : ‖(g.fromNormalized D p).1‖ < tubeRadius g.params :=
  lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)) (norm_fromNormalized_fst_mul_max_lt_tubeRadius g hD hp)

theorem norm_fromNormalized_fst_mul_snd_lt_tubeRadius {D : TubeFace} (hD : D = .horizontalNeg ∨ D = .horizontalDeck ∨ D = .horizontal ∨ D = .horizontalNegDeck) {p : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) : ‖(g.fromNormalized D p).1 * (g.fromNormalized D p).2‖ < tubeRadius g.params := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)) (norm_fromNormalized_fst_mul_max_lt_tubeRadius g hD hp)

lemma fromNormalized_snd_of_vertical {D : TubeFace} (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv ∨ D = .verticalInvDeck) (p : ComplexTwoSpace) :
    (g.fromNormalized D p).2 = p.2 := by
  rcases hD with rfl | rfl | rfl | rfl <;> rfl

theorem false_of_norm_transitionAtInfinity_lt_of_one_sub_inv {δ : ℝ} {w : ℂ} (hw : w ≠ 0) (hd : δ ≤ 1 / 1000) (h1 : ‖transitionAtInfinity w‖ < δ)
    (h2 : ‖transitionAtInfinity (1 - w⁻¹)‖ < δ) : False := by
  rw [transitionAtInfinity_one_sub_inv w hw, norm_neg] at h2
  rcases eq_or_ne (transitionAtInfinity w) 0 with h0 | h0
  · have : 2 * w - 1 = 0 := by
      rw [transitionAtInfinity, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · norm_num at h0
      · exact h0
    have hw2 : w = 1 / 2 := by linear_combination this / 2
    subst hw2
    norm_num [transitionAtZero] at h2
    linarith
  · have := one_le_norm_transitionAtZero_of_three_le_norm (three_le_norm_of_norm_transitionAtInfinity_le h0 (by linarith))
    linarith

theorem false_of_norm_transitionAtZero_lt_of_one_sub_conj {δ : ℝ} {w : ℂ} (hw : w ≠ 0) (hd : δ ≤ 1 / 1000) (h1 : ‖transitionAtZero w‖ < δ)
    (h2 : ‖transitionAtZero (1 - conj w)‖ < δ) : False := by
  rcases eq_or_ne (transitionAtZero w) 0 with h0 | h0
  · have : 2 - w = 0 := by
      rw [transitionAtZero, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact absurd (by linear_combination h0 / 2) hw
      · exact h0
    have hw2 : w = 2 := by linear_combination -this
    subst hw2
    have : conj (2 : ℂ) = 2 := map_ofNat _ 2
    rw [this] at h2
    norm_num [transitionAtZero] at h2
    linarith
  · have hs := norm_le_of_norm_transitionAtZero_le h0 (by linarith)
    set u : ℂ := 1 - conj w with hu
    have hu1 : ‖u - 1‖ ≤ 1 / 10 := by
      rw [hu, show (1 : ℂ) - conj w - 1 = -conj w by ring, norm_neg, Complex.norm_conj]; exact hs
    have e1 : 9 / 10 ≤ ‖u‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - u); simp at this
      have h' : ‖1 - u‖ = ‖u - 1‖ := norm_sub_rev _ _
      linarith
    have e2 : ‖2 - u‖ ≤ 11 / 10 := by
      have : (2 : ℂ) - u = 1 - (u - 1) := by ring
      rw [this]; have := norm_sub_le (1 : ℂ) (u - 1); simp at this; linarith
    have hne : 2 - u ≠ 0 := by
      intro h; have : u = 2 := by linear_combination -h
      rw [this] at hu1; norm_num at hu1
    have hp : 0 < ‖2 - u‖ := norm_pos_iff.2 hne
    have : 1 ≤ ‖transitionAtZero u‖ := by
      rw [transitionAtZero, norm_div, norm_mul, le_div_iff₀ hp]; simp; linarith
    linarith

end MonopoleEquations.ExtendedCoverInjectivity
