import MonopoleEquations.CollarDepthCharts.PiecewiseDepthConditions
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp [logNorm, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]

theorem logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by simp [logNorm]

theorem logNorm_neg_expNegDepth_sq (g : GluingData) : logNorm (-(g.expNegDepth : ℂ) ^ 2) = -2 * g.depth := by
  simp [logNorm, GluingData.expNegDepth, Real.log_pow, Complex.norm_exp]

theorem expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := by
  simp [GluingData.expNegDepth]

theorem ne_zero_of_mem_cuspComplement_of_norm_sub_lt {g : GluingData} (hL : 0 < g.depth) {z : ℂ} (hz : z ∈ g.cuspComplement) {j k : ℤ} (hu : ‖z - g.torusLattice j k‖ < 1) :
    2 * conj (localCoordAtOne (exp (z - g.torusLattice j k))) + (g.expNegDepth : ℂ) ^ 2 ≠ 0 ∧ g.normalizedBaseCoord (z - g.torusLattice j k) ≠ 0 ∧
      |logNorm (g.normalizedBaseCoord (z - g.torusLattice j k))| < g.depth / 4 ∧ ContDiffAt ℝ ∞ g.normalizedBaseCoord (z - g.torusLattice j k) := by
  obtain ⟨h1, h2, h3⟩ := hz j k hu
  have hp : 2 * conj (localCoordAtOne (exp (z - g.torusLattice j k))) + (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
    intro h; apply h2
    have := congrArg conj h
    simp at this
    rw [map_ofNat] at this
    linear_combination this
  have hm : 2 * conj (localCoordAtOne (exp (z - g.torusLattice j k))) - (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
    intro h; apply h1
    have := congrArg conj h
    simp at this
    rw [map_ofNat] at this
    linear_combination this
  refine ⟨hp, ?_, ?_, contDiffAt_normalizedBaseCoord g (exp_add_one_ne_zero_of_norm_lt_one hu) hp⟩
  · show g.horizontalNegBaseCoord _ ≠ 0
    unfold GluingData.horizontalNegBaseCoord; exact div_ne_zero hm hp
  · have hr : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith
    have : |logNorm (g.normalizedBaseCoord (z - g.torusLattice j k))| / g.heightUnit < 250 := by
      have h3' : |g.scaledLogNorm (g.normalizedBaseCoord (z - g.torusLattice j k))| < 250 := h3
      rwa [GluingData.scaledLogNorm, abs_div, abs_of_pos hr] at h3'
    rw [div_lt_iff₀ hr] at this
    unfold GluingData.heightUnit at this; linarith

theorem eq_of_mem_latticeDiskRegion {g : GluingData} (hL : 7 < g.depth) {z : ℂ} {j k j' k' : ℤ} (h : z ∈ g.latticeDiskRegion j k) (h' : z ∈ g.latticeDiskRegion j' k') :
    j = j' ∧ k = k' := by
  have a := h.2.1
  have b := h'.2.1
  have hd : ‖g.torusLattice j k - g.torusLattice j' k'‖ < 2 := by
    calc ‖g.torusLattice j k - g.torusLattice j' k'‖ = ‖(z - g.torusLattice j' k') - (z - g.torusLattice j k)‖ := by congr 1; ring
      _ ≤ ‖z - g.torusLattice j' k'‖ + ‖z - g.torusLattice j k‖ := norm_sub_le _ _
      _ < 2 := by linarith
  have hre := abs_lt.1 ((abs_re_le_norm _).trans_lt hd)
  have him := abs_lt.1 ((abs_im_le_norm _).trans_lt hd)
  rw [sub_re, torusLattice_re, torusLattice_re] at hre
  rw [sub_im, torusLattice_im, torusLattice_im] at him
  have hp := Real.pi_gt_three
  constructor
  · have h1 : ((j : ℝ) - j') * g.depth < 1 * g.depth := by linarith
    have h2 : (-1) * g.depth < ((j : ℝ) - j') * g.depth := by linarith
    have h3 : ((j - j' : ℤ) : ℝ) < 1 := by push_cast; exact lt_of_mul_lt_mul_right h1 (by linarith)
    have h4 : (-1 : ℝ) < ((j - j' : ℤ) : ℝ) := by push_cast; exact lt_of_mul_lt_mul_right h2 (by linarith)
    have h5 : j - j' < 1 := by exact_mod_cast h3
    have h6 : -1 < j - j' := by exact_mod_cast h4
    omega
  · have h1 : ((k : ℝ) - k') * (2 * π) < 1 * (2 * π) := by linarith
    have h2 : (-1) * (2 * π) < ((k : ℝ) - k') * (2 * π) := by linarith
    have h3 : ((k - k' : ℤ) : ℝ) < 1 := by push_cast; exact lt_of_mul_lt_mul_right h1 (by linarith)
    have h4 : (-1 : ℝ) < ((k - k' : ℤ) : ℝ) := by push_cast; exact lt_of_mul_lt_mul_right h2 (by linarith)
    have h5 : k - k' < 1 := by exact_mod_cast h3
    have h6 : -1 < k - k' := by exact_mod_cast h4
    omega

end MonopoleEquations.PiecewiseDepth
