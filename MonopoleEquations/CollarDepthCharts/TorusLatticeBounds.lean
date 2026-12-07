import MonopoleEquations.CollarDepthCharts.CollarChartCoordinates
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

theorem int_eq_of_abs_sub_mul_lt {L t a b : ℝ} {j j' : ℤ} (hL : 0 < L) (h1 : |t - j * L| < a) (h2 : |t - j' * L| < b)
    (hab : a + b ≤ L) : j = j' := by
  have h3 : |((j : ℝ) - j') * L| < L := by
    have : ((j : ℝ) - j') * L = (t - j' * L) - (t - j * L) := by ring
    rw [this]; exact (abs_sub _ _).trans_lt (by linarith)
  rw [abs_mul, abs_of_pos hL] at h3
  have h4 : |((j : ℝ) - j')| < 1 := by
    by_contra h; push Not at h; nlinarith
  rw [abs_lt] at h4
  have h5 : ((j - j' : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h6 : (-1 : ℝ) < ((j - j' : ℤ) : ℝ) := by push_cast; linarith
  have h7 : j - j' < 1 := by exact_mod_cast h5
  have h8 : -1 < j - j' := by exact_mod_cast h6
  omega

theorem exp_sub_torusLattice (g : GluingData) (z : ℂ) (j k : ℤ) : Complex.exp (z - g.torusLattice j k) = Complex.exp (z - j * g.depth) := by
  have : z - g.torusLattice j k = (z - j * g.depth) - k * (2 * π * Complex.I) := by simp [GluingData.torusLattice]; ring
  rw [this, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem re_sub_torusLattice (g : GluingData) (z : ℂ) (j k : ℤ) : (z - g.torusLattice j k).re = z.re - j * g.depth := by
  simp [GluingData.torusLattice]

theorem abs_re_sub_lt_of_norm_sub_torusLattice_lt {g : GluingData} {z : ℂ} {j k : ℤ} (h : ‖z - g.torusLattice j k‖ < 1) : |z.re - j * g.depth| < 1 := by
  rw [← re_sub_torusLattice g z j k]; exact (Complex.abs_re_le_norm _).trans_lt h

theorem horizontalNegBaseCoord_eq_zero_of_sq {g : GluingData} {X : ℂ} (h : 2 * X = (g.expNegDepth : ℂ) ^ 2 ∨ 2 * X = -(g.expNegDepth : ℂ) ^ 2) : g.horizontalNegBaseCoord X = 0 := by
  unfold GluingData.horizontalNegBaseCoord
  rcases h with h | h
  · have h3 := congrArg (starRingEnd ℂ) h
    simp only [map_mul, map_pow, Complex.conj_ofReal, map_ofNat] at h3
    rw [h3, sub_self, zero_div]
  · have h3 := congrArg (starRingEnd ℂ) h
    simp only [map_mul, map_pow, map_neg, Complex.conj_ofReal, map_ofNat] at h3
    rw [h3, neg_add_cancel, div_zero]

theorem norm_horizontalNegBaseCoord_bounds {g : GluingData} {X : ℂ} (h : 3 * g.expNegDepth ^ 2 ≤ 2 * ‖X‖) :
    1 / 2 ≤ ‖g.horizontalNegBaseCoord X‖ ∧ ‖g.horizontalNegBaseCoord X‖ ≤ 2 := by
  have hq : 0 < g.expNegDepth := Real.exp_pos _
  have hb : 0 < g.expNegDepth ^ 2 := by positivity
  have hY : ‖2 * (starRingEnd ℂ) X‖ = 2 * ‖X‖ := by simp
  have hQ : ‖((g.expNegDepth : ℂ)) ^ 2‖ = g.expNegDepth ^ 2 := by simp [abs_of_pos hq]
  set a := 2 * ‖X‖
  set Y := 2 * (starRingEnd ℂ) X
  have n1 : ‖Y - (g.expNegDepth : ℂ) ^ 2‖ ≤ a + g.expNegDepth ^ 2 := (norm_sub_le _ _).trans (by rw [hY, hQ])
  have n2 : a - g.expNegDepth ^ 2 ≤ ‖Y - (g.expNegDepth : ℂ) ^ 2‖ := by
    have := norm_sub_norm_le Y ((g.expNegDepth : ℂ) ^ 2); rw [hY, hQ] at this; exact this
  have n3 : ‖Y + (g.expNegDepth : ℂ) ^ 2‖ ≤ a + g.expNegDepth ^ 2 := (norm_add_le _ _).trans (by rw [hY, hQ])
  have n4 : a - g.expNegDepth ^ 2 ≤ ‖Y + (g.expNegDepth : ℂ) ^ 2‖ := by
    have := norm_sub_norm_le Y (-(g.expNegDepth : ℂ) ^ 2); rw [sub_neg_eq_add, norm_neg, hY, hQ] at this; exact this
  have hd : 0 < ‖Y + (g.expNegDepth : ℂ) ^ 2‖ := by linarith
  unfold GluingData.horizontalNegBaseCoord
  rw [norm_div]
  constructor
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_le_iff₀ hd]; linarith

theorem abs_scaledLogNorm_le_one {g : GluingData} (hL : 1000 ≤ g.depth) {w : ℂ} (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) : |g.scaledLogNorm w| ≤ 1 := by
  have hl : |logNorm w| ≤ 1 := by
    unfold logNorm
    have hw : 0 < ‖w‖ := by linarith
    rw [abs_le]; constructor
    · have := Real.log_le_log (by norm_num) h1
      have h22 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have := Real.log_two_lt_d9; linarith
    · have := Real.log_le_log hw h2; have := Real.log_two_lt_d9; linarith
  unfold GluingData.scaledLogNorm GluingData.heightUnit
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < g.depth / 1000), div_le_iff₀ (by linarith)]
  linarith

end MonopoleEquations.CollarDomainCover

namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

theorem mem_cuspComplementBoundedLog_of_norm_sub_torusLattice_lt {g : GluingData} (hL : 2 < g.depth) {z : ℂ} {j k : ℤ} (hz : ‖z - g.torusLattice j k‖ < 1)
    (hw0 : g.normalizedBaseCoord (z - g.torusLattice j k) ≠ 0) (hw : |g.scaledLogNorm (g.normalizedBaseCoord (z - g.torusLattice j k))| ≤ 240) : z ∈ g.cuspComplementBoundedLog := by
  have key : ∀ j' k' : ℤ, ‖z - g.torusLattice j' k'‖ < 1 → Complex.exp (z - g.torusLattice j' k') = Complex.exp (z - g.torusLattice j k) := by
    intro j' k' h
    have := int_eq_of_abs_sub_mul_lt (by linarith) (abs_re_sub_lt_of_norm_sub_torusLattice_lt h) (abs_re_sub_lt_of_norm_sub_torusLattice_lt hz) (by linarith)
    rw [exp_sub_torusLattice, exp_sub_torusLattice, this]
  refine ⟨fun j' k' h => ?_, fun j' k' h => ?_⟩
  · unfold GluingData.normalizedBaseCoord at hw0 hw
    rw [key j' k' h]
    refine ⟨fun h2 => hw0 (horizontalNegBaseCoord_eq_zero_of_sq (Or.inl h2)), fun h2 => hw0 (horizontalNegBaseCoord_eq_zero_of_sq (Or.inr h2)), by linarith⟩
  · unfold GluingData.normalizedBaseCoord at hw ⊢; rw [key j' k' h]; exact hw

theorem mem_cuspComplementBoundedLog_of_scaledLogNorm_exp_bounds {g : GluingData} (hL : 1000 ≤ g.depth) {z : ℂ} {j : ℤ}
    (h0 : -1 < g.scaledLogNorm (Complex.exp (z - j * g.depth)) + 500) (h1 : -1 < 500 - g.scaledLogNorm (Complex.exp (z - j * g.depth)))
    (h2 : -1 < g.scaledLogNorm (localCoordAtOne (Complex.exp (z - j * g.depth))) + 1000) : z ∈ g.cuspComplementBoundedLog := by
  have hr : g.scaledLogNorm (Complex.exp (z - j * g.depth)) = (z.re - j * g.depth) / (g.depth / 1000) := by
    unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [logNorm_exp]; simp
  have hre : |z.re - j * g.depth| < 501 * g.depth / 1000 := by
    rw [hr] at h0 h1
    have hp : (0 : ℝ) < g.depth / 1000 := by linarith
    rw [abs_lt]; constructor
    · have := (lt_div_iff₀ hp).mp (show (-501 : ℝ) < (z.re - j * g.depth) / (g.depth / 1000) by linarith); linarith
    · have := (div_lt_iff₀ hp).mp (show (z.re - j * g.depth) / (g.depth / 1000) < 501 by linarith); linarith
  have key : ∀ j' k' : ℤ, ‖z - g.torusLattice j' k'‖ < 1 → Complex.exp (z - g.torusLattice j' k') = Complex.exp (z - j * g.depth) := by
    intro j' k' h
    have := int_eq_of_abs_sub_mul_lt (by linarith) (abs_re_sub_lt_of_norm_sub_torusLattice_lt h) hre (by linarith)
    rw [exp_sub_torusLattice, this]
  set X := localCoordAtOne (Complex.exp (z - j * g.depth)) with hX
  have hq : 0 < g.expNegDepth := Real.exp_pos _
  have hmain : (2 * X ≠ (g.expNegDepth : ℂ) ^ 2 ∧ 2 * X ≠ -(g.expNegDepth : ℂ) ^ 2) ∧ |g.scaledLogNorm (g.horizontalNegBaseCoord X)| ≤ 1 := by
    by_cases hX0 : X = 0
    · have hb : g.horizontalNegBaseCoord X = -1 := by
        unfold GluingData.horizontalNegBaseCoord; rw [hX0]
        have hq' : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
        simp [hq']
      have hq' : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hX0, mul_zero]; intro h; exact hq' ((pow_eq_zero_iff two_ne_zero).mp h.symm)
      · rw [hX0, mul_zero]; intro h; exact hq' ((pow_eq_zero_iff two_ne_zero).mp (neg_eq_zero.mp h.symm))
      · rw [hb]; unfold GluingData.scaledLogNorm logNorm; simp
    · have hXp : 0 < ‖X‖ := norm_pos_iff.mpr hX0
      have hlg : -(1001 * g.depth / 1000) < Real.log ‖X‖ := by
        have : g.scaledLogNorm X = Real.log ‖X‖ / (g.depth / 1000) := rfl
        rw [this] at h2
        have hp : (0 : ℝ) < g.depth / 1000 := by linarith
        have := (lt_div_iff₀ hp).mp (show (-1001 : ℝ) < Real.log ‖X‖ / (g.depth / 1000) by linarith); linarith
      have hXe : Real.exp (-(1001 * g.depth / 1000)) < ‖X‖ := by
        rw [← Real.exp_log hXp]; exact Real.exp_lt_exp.mpr hlg
      have hq2 : g.expNegDepth ^ 2 = Real.exp (-(1001 * g.depth / 1000)) * Real.exp (-(999 * g.depth / 1000)) := by
        unfold GluingData.expNegDepth; rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he : 2 ≤ Real.exp (999 * g.depth / 1000) := by
        have := Real.add_one_le_exp (999 * g.depth / 1000); linarith
      have he' : Real.exp (-(999 * g.depth / 1000)) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he
      have h3 : 3 * g.expNegDepth ^ 2 ≤ 2 * ‖X‖ := by
        rw [hq2]; have := Real.exp_pos (-(1001 * g.depth / 1000)); nlinarith
      obtain ⟨hb1, hb2⟩ := norm_horizontalNegBaseCoord_bounds h3
      have hqn : ‖((g.expNegDepth : ℂ)) ^ 2‖ = g.expNegDepth ^ 2 := by simp [abs_of_pos hq]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, abs_scaledLogNorm_le_one hL hb1 hb2⟩
      · have := congrArg norm h; rw [norm_mul, hqn] at this; simp at this; nlinarith [pow_pos hq 2]
      · have := congrArg norm h; rw [norm_mul, norm_neg, hqn] at this; simp at this; nlinarith [pow_pos hq 2]
  refine ⟨fun j' k' h => ?_, fun j' k' h => ?_⟩
  · rw [key j' k' h]
    exact ⟨hmain.1.1, hmain.1.2, by linarith [hmain.2]⟩
  · unfold GluingData.normalizedBaseCoord; rw [key j' k' h]; linarith [hmain.2]

end MonopoleEquations.CollarDomainCover
