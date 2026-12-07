import MonopoleEquations.QuotientGluingModel.FaceAdjacencyLogNorm
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

lemma norm_bounds_of_three_le_norm {f : ℂ} (hf : 3 ≤ ‖f‖) : 1 ≤ ‖localCoordAtOne f‖ ∧ 1 ≤ ‖transitionAtZero f‖ ∧ 2 ≤ ‖f - 1‖ := by
  have h1 : ‖f‖ - 1 ≤ ‖f - 1‖ := by simpa using norm_sub_norm_le f 1
  have h2 : ‖f + 1‖ ≤ ‖f‖ + 1 := by simpa using norm_add_le f 1
  have h3 : ‖2 - f‖ ≤ ‖f‖ + 2 := by
    have := norm_sub_le (2 : ℂ) f; simp at this; linarith
  refine ⟨?_, ?_, by linarith⟩
  · unfold localCoordAtOne
    have hne : f + 1 ≠ 0 := by
      intro h; rw [show f = -1 by linear_combination h] at hf; norm_num at hf
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hne), norm_mul]; simp; linarith
  · unfold transitionAtZero
    have hne : (2 : ℂ) - f ≠ 0 := by
      intro h; rw [show f = 2 by linear_combination -h] at hf; norm_num at hf
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hne), norm_mul]; simp; linarith

lemma three_le_norm_of_norm_transitionAtInfinity_lt {f : ℂ} (h0 : transitionAtInfinity f ≠ 0) (h : ‖transitionAtInfinity f‖ < 1 / 10) : 3 ≤ ‖f‖ := by
  unfold transitionAtInfinity at h0 h
  have hne : 2 * f - 1 ≠ 0 := by intro e; rw [e] at h0; simp at h0
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hne)] at h
  have h2 : ‖2 * f - 1‖ ≤ 2 * ‖f‖ + 1 := by
    have := norm_sub_le (2 * f) 1; rw [norm_mul] at this; simp at this; linarith
  simp at h; linarith

lemma norm_bounds_of_norm_le_quarter {f : ℂ} (hf : ‖f‖ ≤ 1 / 4) : 1 ≤ ‖localCoordAtOne f‖ ∧ 1 ≤ ‖transitionAtInfinity f‖ ∧ 1 / 2 ≤ ‖f - 1‖ := by
  have h1 : 1 - ‖f‖ ≤ ‖f - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) f; rw [norm_sub_rev] at this; simp at this; linarith
  have h2 : ‖f + 1‖ ≤ ‖f‖ + 1 := by simpa using norm_add_le f 1
  have h4 : ‖2 * f - 1‖ ≤ 2 * ‖f‖ + 1 := by
    have := norm_sub_le (2 * f) 1; rw [norm_mul] at this; simp at this; linarith
  have h5 : 1 - 2 * ‖f‖ ≤ ‖2 * f - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (2 * f); rw [norm_sub_rev, norm_mul] at this; simp at this; linarith
  refine ⟨?_, ?_, by linarith⟩
  · unfold localCoordAtOne
    have hne : f + 1 ≠ 0 := by
      intro h; rw [show f = -1 by linear_combination h] at hf; norm_num at hf
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hne), norm_mul]; simp; linarith
  · unfold transitionAtInfinity
    have hne : 2 * f - 1 ≠ 0 := by intro e; rw [e] at h5; simp at h5; linarith
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hne)]; simp; linarith

lemma norm_le_of_norm_transitionAtZero_lt {f : ℂ} (h0 : transitionAtZero f ≠ 0) (h : ‖transitionAtZero f‖ < 1 / 10) : ‖f‖ ≤ 1 / 8 := by
  unfold transitionAtZero at h0 h
  have hne : (2 : ℂ) - f ≠ 0 := by intro e; rw [e] at h0; simp at h0
  set n := 2 * f / (2 - f) with hn
  have key : f * (2 + n) = 2 * n := by rw [hn]; field_simp; ring
  have hn2 : ‖2 + n‖ ≥ 2 - ‖n‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-n); simp at this; linarith
  have : ‖f‖ * ‖2 + n‖ = 2 * ‖n‖ := by rw [← norm_mul, key, norm_mul]; simp
  nlinarith [norm_nonneg f, norm_nonneg n]

lemma norm_bounds_of_norm_sub_one_lt {f : ℂ} (hc : ‖f - 1‖ < 1 / 1000) :
    ‖localCoordAtOne f‖ ≤ 2 * ‖f - 1‖ ∧ 1 ≤ ‖transitionAtZero f‖ ∧ 1 ≤ ‖transitionAtInfinity f‖ := by
  have hA : ‖f + 1‖ ≥ 2 - ‖f - 1‖ := by
    have := norm_sub_le (f + 1) (f - 1); rw [show (f + 1) - (f - 1) = (2 : ℂ) by ring] at this
    simp at this; linarith
  have hB : ‖2 - f‖ ≤ 1 + ‖f - 1‖ := by
    have := norm_sub_le (1 : ℂ) (f - 1); rw [show (1 : ℂ) - (f - 1) = 2 - f by ring] at this
    simp at this; linarith
  have hC : ‖f‖ ≥ 1 - ‖f - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - f); rw [show (1 : ℂ) - (1 - f) = f by ring, norm_sub_rev] at this
    simp at this; linarith
  have hD : ‖2 * f - 1‖ ≤ 1 + 2 * ‖f - 1‖ := by
    have := norm_add_le (1 : ℂ) (2 * (f - 1)); rw [show (1 : ℂ) + 2 * (f - 1) = 2 * f - 1 by ring,
      norm_mul] at this; simp at this; linarith
  have hD' : ‖2 * f - 1‖ ≥ 1 - 2 * ‖f - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(2 * (f - 1))); rw [show (1 : ℂ) - -(2 * (f - 1)) = 2 * f - 1 by ring,
      norm_neg, norm_mul] at this; simp at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold localCoordAtOne
    have hp : 0 < ‖f + 1‖ := by linarith
    rw [norm_div, div_le_iff₀ hp, norm_mul]; simp; nlinarith [norm_nonneg (f - 1)]
  · unfold transitionAtZero
    have hp : 0 < ‖2 - f‖ := by
      have := norm_sub_le (2 - f) (1 - f); rw [show (2 - f) - (1 - f) = (1 : ℂ) by ring,
        norm_sub_rev 1 f] at this; simp at this; linarith
    rw [norm_div, le_div_iff₀ hp, norm_mul]; simp; linarith
  · unfold transitionAtInfinity
    have hp : 0 < ‖2 * f - 1‖ := by linarith
    rw [norm_div, le_div_iff₀ hp]; simp; linarith

lemma norm_sub_one_le_of_norm_localCoordAtOne_le {w : ℂ} (h0 : localCoordAtOne w ≠ 0) (h : ‖localCoordAtOne w‖ ≤ 1 / 10) : ‖w - 1‖ ≤ 2 * ‖localCoordAtOne w‖ := by
  unfold localCoordAtOne at h0 h ⊢
  have hne : w + 1 ≠ 0 := by intro e; rw [e] at h0; simp at h0
  set X := 2 * (w - 1) / (w + 1) with hX
  have key : (w - 1) * (2 - X) = 2 * X := by rw [hX]; field_simp; ring
  have h2 : ‖2 - X‖ ≥ 2 - ‖X‖ := by
    have := norm_sub_norm_le (2 : ℂ) X; simp at this; linarith
  have : ‖w - 1‖ * ‖2 - X‖ = 2 * ‖X‖ := by rw [← norm_mul, key, norm_mul]; simp
  nlinarith [norm_nonneg (w - 1), norm_nonneg X]

lemma transitionAtInfinity_one_div_add_half {n : ℂ} (hn : n ≠ 0) : transitionAtInfinity (1 / n + 1 / 2) = n := by
  unfold transitionAtInfinity; field_simp; ring
lemma transitionAtZero_two_mul_div_two_add {n : ℂ} (hn : 2 + n ≠ 0) : transitionAtZero (2 * n / (2 + n)) = n := by
  unfold transitionAtZero
  have : (2 : ℂ) - 2 * n / (2 + n) = 4 / (2 + n) := by field_simp; ring
  rw [this]; field_simp; ring
lemma localCoordAtOne_two_add_div_two_sub {X : ℂ} (hX : 2 - X ≠ 0) : localCoordAtOne ((2 + X) / (2 - X)) = X := by
  unfold localCoordAtOne
  have : (2 + X) / (2 - X) + 1 = 4 / (2 - X) := by field_simp; ring
  rw [this]; field_simp; ring

end MonopoleEquations.NeighborTubeCompatibility
