import MonopoleEquations.CollarDepthCharts.LogNormCuspComplement
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

theorem exp_sub_mul_depth_eq_exp_sub_torusLattice (g : GluingData) (z : ℂ) (j k : ℤ) : exp (z - j * g.depth) = exp (z - g.torusLattice j k) := by
  have : z - j * g.depth = (z - g.torusLattice j k) + k * (2 * π * I) := by simp [GluingData.torusLattice]; ring
  rw [this, exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem eq_of_mem_sheetRegion_of_norm_sub_torusLattice_lt {g : GluingData} (hL : 7 < g.depth) {z : ℂ} {j j' k : ℤ} (h23m : z ∈ g.sheetRegion j)
    (hu : ‖z - g.torusLattice j' k‖ < 1) : j' = j := by
  have a := abs_lt.1 h23m.1
  have b := abs_lt.1 ((abs_re_le_norm _).trans_lt hu)
  rw [sub_re, torusLattice_re] at b
  have h1 : ((j' : ℝ) - j) * g.depth < 1 * g.depth := by linarith
  have h2 : (-1) * g.depth < ((j' : ℝ) - j) * g.depth := by linarith
  have h3 : ((j' - j : ℤ) : ℝ) < 1 := by push_cast; exact lt_of_mul_lt_mul_right h1 (by linarith)
  have h4 : (-1 : ℝ) < ((j' - j : ℤ) : ℝ) := by push_cast; exact lt_of_mul_lt_mul_right h2 (by linarith)
  have h5 : j' - j < 1 := by exact_mod_cast h3
  have h6 : -1 < j' - j := by exact_mod_cast h4
  omega

theorem horizontalPosDepth_eq_horizontalNegDepth_of_mem {c : ConstantChoice} {g : GluingData} (H : DepthConditions c g) {z : ℂ} {j j' k : ℤ} (h23m : z ∈ g.sheetRegion j)
    (h13m : z ∈ g.latticeDiskRegion j' k) : j' = j ∧ horizontalPosDepth c g (exp (z - j * g.depth)) = horizontalNegDepth c g (z - g.torusLattice j' k) := by
  have hLb := H.cutoffProfileProperties.depth_ge
  have hL : 0 < g.depth := by linarith
  have hjj : j' = j := eq_of_mem_sheetRegion_of_norm_sub_torusLattice_lt (by linarith) h23m h13m.2.1
  refine ⟨hjj, ?_⟩
  rw [hjj] at h13m ⊢
  obtain ⟨hZB, hu, hXv, hv1⟩ := h13m
  obtain ⟨-, hX, hne1⟩ := h23m
  rw [exp_sub_mul_depth_eq_exp_sub_torusLattice g z j k] at hX hne1 ⊢
  set u := z - g.torusLattice j k with hu_def
  have hw1 : exp u + 1 ≠ 0 := exp_add_one_ne_zero_of_norm_lt_one hu
  have hζ0 : localCoordAtOne (exp u) ≠ 0 := localCoordAtOne_ne_zero hne1 hw1
  obtain ⟨hcq, hv0, -, -⟩ := ne_zero_of_mem_cuspComplement_of_norm_sub_lt hL hZB hu
  have hprod : localCoordAtOne (g.normalizedBaseCoord u) * conj (localCoordAtOne (exp u)) = -(g.expNegDepth : ℂ) ^ 2 := localCoordAtOne_horizontalNegBaseCoord_mul_conj g hζ0 hcq
  have hq2 : -(g.expNegDepth : ℂ) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 (expNegDepth_ne_zero g))
  have hXv0 : localCoordAtOne (g.normalizedBaseCoord u) ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; exact hq2 hprod.symm
  have hsum : logNorm (localCoordAtOne (g.normalizedBaseCoord u)) + logNorm (localCoordAtOne (exp u)) = -2 * g.depth := by
    have := congrArg logNorm hprod
    rw [logNorm_mul hXv0 ((map_ne_zero _).2 hζ0), logNorm_conj, logNorm_neg_expNegDepth_sq] at this
    exact this
  have hζs : ‖localCoordAtOne (exp u)‖ ≤ 1 / 1000 := norm_le_of_logNorm_le hζ0 (a := 4 * g.depth / 5) (by linarith) (by linarith)
  have hvs : ‖localCoordAtOne (g.normalizedBaseCoord u)‖ ≤ 1 / 1000 := norm_le_of_logNorm_le hXv0 (a := 4 * g.depth / 5) (by linarith) (by linarith)
  have hn1 := norm_sub_one_le_of_norm_localCoordAtOne_le hζ0 hζs
  have hn2 := norm_sub_one_le_of_norm_localCoordAtOne_le hXv0 hvs
  have hXi : localCoordAtOne (g.normalizedBaseCoord u)⁻¹ = -localCoordAtOne (g.normalizedBaseCoord u) := localCoordAtOne_inv hv0
  have hXi0 : localCoordAtOne (g.normalizedBaseCoord u)⁻¹ ≠ 0 := by rw [hXi]; exact neg_ne_zero.2 hXv0
  have hXis : ‖localCoordAtOne (g.normalizedBaseCoord u)⁻¹‖ ≤ 1 / 1000 := by rw [hXi, norm_neg]; exact hvs
  have s1 := H.two_le_initialDepth
  rw [horizontalPosDepth_eq, cutoffOneSub_eq_neg_localCoordAtOne H.cutoffProfileProperties hζ0 hζs, logNorm_neg, smoothRamp_eq_zero_of_le (by linarith [hn1.2.2.2]),
    horizontalNegDepth_eq, cutoffOneSub_eq_neg_localCoordAtOne H.cutoffProfileProperties hXi0 hXis, hXi, neg_neg, smoothRamp_eq_zero_of_le (by linarith [hn2.2.2.2])]
  linarith

end MonopoleEquations.PiecewiseDepth
