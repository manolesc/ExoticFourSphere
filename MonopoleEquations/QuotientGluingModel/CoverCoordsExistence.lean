import MonopoleEquations.QuotientGluingModel.ScaledLogNormConjugation
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledLogNormIdentities
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem scaledLogNorm_mul_exp_mul_mul_I (z : ℂ) (a b : ℝ) : g.scaledLogNorm (z * exp (a * b * I)) = g.scaledLogNorm z := by
  have := scaledLogNorm_mul_exp_mul_I g z (a * b); push_cast at this; exact this

theorem scaledLogNorm_zero : g.scaledLogNorm 0 = 0 := by simp [GluingData.scaledLogNorm, logNorm]

theorem localCoordAtOne_horizontalNegBaseCoord_zero : localCoordAtOne (g.horizontalNegBaseCoord 0) = 0 := by
  have hq := expNegDepth_sq_ne_zero g
  simp [GluingData.horizontalNegBaseCoord, localCoordAtOne, hq]

theorem mem_middleDomain_of_hasCoverCoords (hM : g.MiddleDomainProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasCoverCoords y a) :
    a.2 ∈ g.middleDomain ∧ y.1 ≠ 0 ∧ |g.scaledLogNorm y.1| < 1 := by
  rcases h with ⟨-, p, hp, j, ht, -, hy⟩ | ⟨-, p, hp, j, k, ht, -, -, hy⟩
  · refine ⟨ht ▸ (mem_middleDomain_of_mem_tubeStrip g hM hp).2, ?_, ?_⟩
    · rw [hy]; exact mul_ne_zero hp.1 (Complex.exp_ne_zero _)
    · rw [hy, scaledLogNorm_mul_exp_mul_mul_I]; exact abs_lt.mpr ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
  · refine ⟨ht ▸ (mem_middleDomain_of_mem_tubeStrip g hM hp).2, ?_, ?_⟩
    · rw [hy]; simpa using hp.1
    · rw [hy, scaledLogNorm_conj]; exact abs_lt.mpr ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩

theorem hasCoverCoords_add_torusLattice {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (j k : ℤ) (h : g.HasCoverCoords y a) : g.HasCoverCoords (y.1, y.2 + g.torusLattice j k) a := by
  rcases h with ⟨h1, p, hp, j', ht, h2, hy⟩ | ⟨h1, p, hp, j', k', ht, hn, h2, hy⟩
  · left
    refine ⟨h1, p, hp, j' + j, ht, ?_, hy⟩
    rw [h2]
    simp only [GluingData.torusLattice]
    rw [show y.2 + (↑j * ↑g.depth + ↑k * (2 * ↑π * I)) - ↑(j' + j) * ↑g.depth =
        (y.2 - ↑j' * ↑g.depth) + ↑k * (2 * ↑π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · right
    have e : y.2 + g.torusLattice j k - g.torusLattice (j' + j) (k' + k) = y.2 - g.torusLattice j' k' := by
      simp only [GluingData.torusLattice]; push_cast; ring
    refine ⟨h1, p, hp, j' + j, k' + k, ht, ?_, ?_, hy⟩
    · rw [e]; exact hn
    · rw [e]; exact h2

theorem exists_hasCoverCoords (hP : g.CutoffProfileProperties) {y : ComplexTwoSpace} (h1 : y.1 ≠ 0) (h2 : |g.scaledLogNorm y.1| < 1) (hZ : y.2 ∈ g.cuspComplement) :
    ∃ a, g.HasCoverCoords y a := by
  have hL := hP.depth_ge
  have hL0 : 0 < g.depth := by linarith
  obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
  set j : ℤ := round (y.2.re / g.depth) with hj
  set w := exp (y.2 - j * g.depth) with hw
  have hjr : |y.2.re - j * g.depth| ≤ g.depth / 2 := by
    have := abs_sub_round (y.2.re / g.depth)
    rw [← hj] at this
    have e : y.2.re - j * g.depth = (y.2.re / g.depth - j) * g.depth := by field_simp
    rw [e, abs_mul, abs_of_pos hL0]; nlinarith
  have hlw : g.scaledLogNorm w = (y.2.re - j * g.depth) / (g.depth / 1000) := by rw [hw, scaledLogNorm_exp]; simp
  have hlw' : |g.scaledLogNorm w| ≤ 500 := by
    rw [hlw, abs_div, abs_of_pos (by positivity : (0:ℝ) < g.depth / 1000), div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hw1, hw2⟩ := abs_le.mp hlw'
  by_cases hc : w ≠ 1 ∧ -1 < g.scaledLogNorm (localCoordAtOne w) + 1000
  · refine ⟨((.middle, true), g.normalizedTubeChart .horizontalDeck (y.1 * exp (-(π * g.twists.areaTwist (g.areaCoord (logNorm w))) * I), w)),
      Or.inl ⟨rfl, _, ?_, j, rfl, rfl, ?_⟩⟩
    · rw [mem_tubeStrip_horizontalDeck_iff]
      refine ⟨mul_ne_zero h1 (Complex.exp_ne_zero _), Complex.exp_ne_zero _, hc.1, ?_, ?_, by linarith,
        by linarith, hc.2⟩
      · have := scaledLogNorm_mul_exp_mul_I g y.1 (-(π * g.twists.areaTwist (g.areaCoord (logNorm w)))); push_cast at this; rw [this]; exact h2a
      · have := scaledLogNorm_mul_exp_mul_I g y.1 (-(π * g.twists.areaTwist (g.areaCoord (logNorm w)))); push_cast at this; rw [this]; exact h2b
    · simp only
      rw [mul_assoc, ← Complex.exp_add]
      rw [show -(↑π * ↑(g.twists.areaTwist (g.areaCoord (logNorm w)))) * I + ↑π * ↑(g.twists.areaTwist (g.areaCoord (logNorm w))) * I = 0 by ring,
        Complex.exp_zero, mul_one]
  · have hB : w = 1 ∨ g.scaledLogNorm (localCoordAtOne w) ≤ -1001 := by
      by_cases h : w = 1
      · exact Or.inl h
      · right; by_contra h'; exact hc ⟨h, by linarith⟩
    have hXw : ‖localCoordAtOne w‖ ≤ 1 / 10 ∧ w + 1 ≠ 0 ∧ (localCoordAtOne w ≠ 0 → g.scaledLogNorm (localCoordAtOne w) ≤ -1001) := by
      rcases hB with h | h
      · refine ⟨by simp [h, localCoordAtOne], by rw [h]; norm_num, fun h' => (h' (by simp [h, localCoordAtOne])).elim⟩
      · have h0 : localCoordAtOne w ≠ 0 := by intro e; rw [e, scaledLogNorm_zero] at h; norm_num at h
        refine ⟨(norm_le_exp_of_scaledLogNorm_le g hL0 h0 h).trans (exp_neg_mul_depth_le_one_div_ten g (by norm_num) hL), ?_, fun _ => h⟩
        intro e; apply h0; simp [localCoordAtOne, e]
    obtain ⟨hs, hw1', hlr⟩ := hXw
    obtain ⟨hz0, hz1⟩ := norm_log_div_lt_one_of_norm_le hs
    rw [two_add_div_two_sub_localCoordAtOne hw1'] at hz0 hz1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hz1.trans hw).symm
    have hyl : y.2 - g.torusLattice j n = log w := by
      simp only [GluingData.torusLattice]; linear_combination hn
    have hex : exp (y.2 - g.torusLattice j n) = w := by rw [hyl, hz1]
    obtain ⟨hZ1, hZ2, hZ3⟩ := hZ j n (by rw [hyl]; exact hz0)
    rw [hex] at hZ1 hZ2 hZ3
    obtain ⟨hd, hb0, hb1⟩ := horizontalNegBaseCoord_ne_zero_and_ne_one g hZ1 hZ2
    refine ⟨((.middle, false), g.normalizedTubeChart .horizontalNeg (conj y.1, g.horizontalNegBaseCoord (localCoordAtOne w))),
      Or.inr ⟨rfl, _, ?_, j, n, rfl, by rw [hyl]; exact hz0, by rw [hex], by simp⟩⟩
    apply mem_tubeStrip_horizontalNeg_of_bounds g (by simpa using h1) hb0 hb1 (by rw [scaledLogNorm_conj]; exact h2a)
      (by rw [scaledLogNorm_conj]; exact h2b) hZ3
    by_cases h0 : localCoordAtOne w = 0
    · simp only; rw [h0, localCoordAtOne_horizontalNegBaseCoord_zero, scaledLogNorm_zero]; norm_num
    · simp only; rw [localCoordAtOne_horizontalNegBaseCoord g h0 hd, scaledLogNorm_neg_expNegDepth_sq_div g hL0.ne' (by simpa using h0), scaledLogNorm_conj]
      linarith [hlr h0]

theorem exists_hasCoverCoords_of_mem_tubeStrip (hP : g.CutoffProfileProperties) (b : Bool) :
    (∀ p ∈ g.tubeStrip .horizontalDeck 1, b = true → ∃ y, g.HasCoverCoords y ((.middle, b), g.normalizedTubeChart .horizontalDeck p)) ∧
    ∀ p ∈ g.tubeStrip .horizontalNeg 1, b = false → ∃ y, g.HasCoverCoords y ((.middle, b), g.normalizedTubeChart .horizontalNeg p) := by
  refine ⟨fun p hp hb => ?_, fun p hp hb => ?_⟩
  · subst hb
    refine ⟨(p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I), log p.2), Or.inl ⟨rfl, p, hp, 0, rfl, ?_, rfl⟩⟩
    simp [Complex.exp_log hp.2.1]
  · subst hb
    have hL := hP.depth_ge
    set X := localCoordAtOne p.2 with hX
    set ζ : ℂ := -(g.expNegDepth : ℂ) ^ 2 / conj X with hζ
    have hs : ‖ζ‖ ≤ 1 / 10 := norm_neg_expNegDepth_sq_div_conj_le g hL (by have := neg_one_lt_scaledLogNorm_localCoordAtOne_add g hp; rw [← hX] at this; linarith)
    obtain ⟨hz0, hz1⟩ := norm_log_div_lt_one_of_norm_le hs
    have hζ2 : ζ ≠ 2 := by intro e; rw [e] at hs; norm_num at hs
    refine ⟨(conj p.1, log ((2 + ζ) / (2 - ζ))), Or.inr ⟨rfl, p, hp, 0, 0, rfl, by simpa [GluingData.torusLattice] using hz0,
      ?_, by simp⟩⟩
    simp only [GluingData.torusLattice]
    simp only [Int.cast_zero, zero_mul, add_zero, sub_zero]
    rw [hz1, localCoordAtOne_two_add_div_two_sub hζ2]
    by_cases h0 : X = 0
    · have hp2 : p.2 = -1 := by
        have := h0; rw [hX, localCoordAtOne, div_eq_zero_iff] at this
        rcases this with e | e
        · exact absurd (by linear_combination e / 2) hp.2.2.1
        · linear_combination e
      have : ζ = 0 := by rw [hζ, h0]; simp
      rw [this, hp2]; simp [GluingData.horizontalNegBaseCoord, expNegDepth_sq_ne_zero g]
    · have hp1 : p.2 + 1 ≠ 0 := fun e => h0 (by rw [hX]; simp [localCoordAtOne, e])
      rw [horizontalNegBaseCoord_eq_of_conj_eq g h0 (localCoordAtOne_ne_two _) (by rw [hζ]; simp [map_div₀, conj_expNegDepth_sq]), hX, two_add_div_two_sub_localCoordAtOne hp1]

end MonopoleEquations.ScaledLogNormIdentities
