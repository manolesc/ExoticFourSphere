import MonopoleEquations.QuotientGluingModel.InverseBubblingMap
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExtendedCoverCharts
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem scaledLogNorm_mul_exp_mul_mul_I (z : ℂ) (a b : ℝ) : g.scaledLogNorm (z * exp (a * b * I)) = g.scaledLogNorm z := by
  have := scaledLogNorm_mul_exp_mul_I g z (a * b); push_cast at this; exact this

theorem scaledLogNorm_zero : g.scaledLogNorm 0 = 0 := by simp [GluingData.scaledLogNorm, logNorm]

theorem scaledLogNorm_bounds_of_mem_middleDomain_horizontalDeck (hX : MemMiddleDomainIffTubeCoords) (hg : g.IsAdmissible) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hm : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain) :
    -1 < g.scaledLogNorm p.1 ∧ -501 < g.scaledLogNorm p.2 ∧ g.scaledLogNorm p.2 < 501 ∧ -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000 := by
  obtain ⟨h1, h2⟩ := (hX g hg .horizontalDeck p hp).mp hm
  have a0 := (h2 0).1
  have a1 := (h2 1).1
  have a2 := (h2 2).1
  simp [neighborLogRadius, GluingData.neighborOffset] at a0 a1 a2
  exact ⟨h1, by linarith, by linarith, by linarith⟩

theorem scaledLogNorm_bounds_of_mem_middleDomain_horizontalNeg (hX : MemMiddleDomainIffTubeCoords) (hg : g.IsAdmissible) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hm : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain) :
    -1 < g.scaledLogNorm p.1 ∧ -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000 := by
  obtain ⟨h1, h2⟩ := (hX g hg .horizontalNeg p hp).mp hm
  have a2 := (h2 2).1
  simp [neighborLogRadius, GluingData.neighborOffset] at a2
  exact ⟨h1, by linarith⟩

theorem mem_middleDomain_horizontalDeck_of_scaledLogNorm_bounds (hX : MemMiddleDomainIffTubeCoords) (hg : g.IsAdmissible) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (h1 : -1 < g.scaledLogNorm p.1)
    (h6 : -501 < g.scaledLogNorm p.2) (h7 : g.scaledLogNorm p.2 < 501) (h8 : -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000) :
    g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain := by
  refine (hX g hg .horizontalDeck p hp).mpr ⟨h1, fun j => ⟨?_, ?_⟩⟩
  · fin_cases j <;> simp [neighborLogRadius, GluingData.neighborOffset] <;> linarith
  · simp only [logCellCoords]; exact thirty_lt_norm_of_thirty_lt_abs_fst (by norm_num)

theorem mem_middleDomain_horizontalNeg_of_scaledLogNorm_bounds (hX : MemMiddleDomainIffTubeCoords) (hg : g.IsAdmissible) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (h4 : -1 < g.scaledLogNorm p.1)
    (h6 : |g.scaledLogNorm p.2| < 250) (h8 : -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000) : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain := by
  obtain ⟨h6a, h6b⟩ := abs_lt.mp h6
  refine (hX g hg .horizontalNeg p hp).mpr ⟨h4, fun j => ⟨?_, ?_⟩⟩
  · fin_cases j <;> simp [neighborLogRadius, GluingData.neighborOffset] <;> linarith
  · fin_cases j
    · simp only [logCellCoords]; exact thirty_lt_norm_of_thirty_lt_abs_fst (by simp [GluingData.neighborOffset]; exact lt_abs.mpr (Or.inr (by linarith)))
    · simp only [logCellCoords]; exact thirty_lt_norm_of_thirty_lt_abs_fst (by simp [GluingData.neighborOffset]; exact lt_abs.mpr (Or.inr (by linarith)))
    · simp only [logCellCoords]; exact thirty_lt_norm_of_thirty_lt_abs_fst (by norm_num)

theorem hasExtendedCoverCoords_of_hasCoverCoords (hM : g.MiddleDomainProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasCoverCoords y a) : g.HasExtendedCoverCoords y a := by
  rcases h with ⟨h1, p, hp, j, ht, h2, hy⟩ | ⟨h1, p, hp, j, k, ht, hn, h2, hy⟩
  · obtain ⟨hd, hm⟩ := mem_middleDomain_of_mem_tubeStrip g hM hp
    exact ⟨by rw [← ht]; exact hm, Or.inl ⟨h1, p, hd, j, ht, h2, hy⟩⟩
  · obtain ⟨hd, hm⟩ := mem_middleDomain_of_mem_tubeStrip g hM hp
    exact ⟨by rw [← ht]; exact hm, Or.inr ⟨h1, p, hd, j, k, ht, hn, h2, hy⟩⟩

theorem hasCoverCoords_of_hasExtendedCoverCoords (hM : g.MiddleDomainProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) (hl : g.scaledLogNorm y.1 < 1) : g.HasCoverCoords y a := by
  obtain ⟨hm, h⟩ := h
  rcases h with ⟨h1, p, hp, j, ht, h2, hy⟩ | ⟨h1, p, hp, j, k, ht, hn, h2, hy⟩
  · have hl' : g.scaledLogNorm p.1 < 1 := by rw [hy, scaledLogNorm_mul_exp_mul_mul_I] at hl; exact hl
    have hs := (hM.mem_middleDomain_iff_mem_tubeStrip .horizontalDeck p (by linarith)).1 ⟨hp, by rw [ht]; exact hm⟩
    exact Or.inl ⟨h1, p, mem_tubeStrip_one_of_scaledLogNorm_lt_one g hs hl', j, ht, h2, hy⟩
  · have hl' : g.scaledLogNorm p.1 < 1 := by rw [hy, scaledLogNorm_conj] at hl; exact hl
    have hs := (hM.mem_middleDomain_iff_mem_tubeStrip .horizontalNeg p (by linarith)).1 ⟨hp, by rw [ht]; exact hm⟩
    exact Or.inr ⟨h1, p, mem_tubeStrip_one_of_scaledLogNorm_lt_one g hs hl', j, k, ht, hn, h2, hy⟩

theorem fst_ne_zero_and_neg_one_lt_of_hasExtendedCoverCoords (hX : MemMiddleDomainIffTubeCoords) (hg : g.IsAdmissible) (hN : g.FromNormalizedProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) :
    y.1 ≠ 0 ∧ -1 < g.scaledLogNorm y.1 := by
  obtain ⟨hm, h⟩ := h
  rcases h with ⟨h1, p, hp, j, ht, h2, hy⟩ | ⟨h1, p, hp, j, k, ht, hn, h2, hy⟩
  · have := (scaledLogNorm_bounds_of_mem_middleDomain_horizontalDeck g hX hg hp (by rw [ht]; exact hm)).1
    refine ⟨?_, ?_⟩
    · rw [hy]; exact mul_ne_zero (hN.fst_ne_zero_of_mem_normalizedTubeDomain _ p hp) (Complex.exp_ne_zero _)
    · rw [hy, scaledLogNorm_mul_exp_mul_mul_I]; exact this
  · have := (scaledLogNorm_bounds_of_mem_middleDomain_horizontalNeg g hX hg hp (by rw [ht]; exact hm)).1
    refine ⟨?_, ?_⟩
    · rw [hy]; simpa using hN.fst_ne_zero_of_mem_normalizedTubeDomain _ p hp
    · rw [hy, scaledLogNorm_conj]; exact this

theorem hasExtendedCoverCoords_add_torusLattice {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (j k : ℤ) (h : g.HasExtendedCoverCoords y a) : g.HasExtendedCoverCoords (y.1, y.2 + g.torusLattice j k) a := by
  obtain ⟨hm, h⟩ := h
  refine ⟨hm, ?_⟩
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

theorem exists_hasExtendedCoverCoords_of_mem_middleDomain (hX : MemMiddleDomainIffTubeCoords) (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) :
    (∀ p ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain → ∃ y, g.HasExtendedCoverCoords y ((.middle, true), g.normalizedTubeChart .horizontalDeck p)) ∧
    ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain → ∃ y, g.HasExtendedCoverCoords y ((.middle, false), g.normalizedTubeChart .horizontalNeg p) := by
  refine ⟨fun p hp hm => ?_, fun p hp hm => ?_⟩
  · refine ⟨(p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I), log p.2), hm,
      Or.inl ⟨rfl, p, hp, 0, rfl, ?_, rfl⟩⟩
    simp [Complex.exp_log hp.1]
  · have hL := hP.depth_ge
    set X := localCoordAtOne p.2 with hXd
    set ζ : ℂ := -(g.expNegDepth : ℂ) ^ 2 / conj X with hζ
    have hs : ‖ζ‖ ≤ 1 / 10 :=
      norm_neg_expNegDepth_sq_div_conj_le g hL (by have := (scaledLogNorm_bounds_of_mem_middleDomain_horizontalNeg g hX hg hp hm).2; rw [← hXd] at this; linarith)
    obtain ⟨hz0, hz1⟩ := norm_log_two_add_div_two_sub_lt_one hs
    have hζ2 : ζ ≠ 2 := by intro e; rw [e] at hs; norm_num at hs
    refine ⟨(conj p.1, log ((2 + ζ) / (2 - ζ))), hm, Or.inr ⟨rfl, p, hp, 0, 0, rfl,
      by simpa [GluingData.torusLattice] using hz0, ?_, by simp⟩⟩
    simp only [GluingData.torusLattice]
    simp only [Int.cast_zero, zero_mul, add_zero, sub_zero]
    rw [hz1, localCoordAtOne_two_add_div_two_sub hζ2]
    by_cases h0 : X = 0
    · have hp2 : p.2 = -1 := by
        have := h0; rw [hXd, localCoordAtOne, div_eq_zero_iff] at this
        rcases this with e | e
        · exact absurd (by linear_combination e / 2) hp.2.1
        · linear_combination e
      have : ζ = 0 := by rw [hζ, h0]; simp
      rw [this, hp2]; simp [GluingData.horizontalNegBaseCoord, expNegDepth_sq_ne_zero g]
    · have hp1 : p.2 + 1 ≠ 0 := fun e => h0 (by rw [hXd]; simp [localCoordAtOne, e])
      rw [horizontalNegBaseCoord_eq_of_conj_eq g h0 (localCoordAtOne_ne_two _) (by rw [hζ]; simp [map_div₀, conj_expNegDepth_sq]), hXd, two_add_div_two_sub_localCoordAtOne hp1]

end MonopoleEquations.ExtendedCoverCharts
