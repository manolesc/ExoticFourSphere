import MonopoleEquations.CollarDepthCharts.PiecewiseDepthSmoothPeriodic
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

theorem log_four_le_three : Real.log 4 ≤ 3 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
theorem log_four_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)

theorem heightExcess_bounds_of_mem_sheetRegion {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} (H : DepthConditions c g) (hbe : IsAdmissibleBaseDepth c g be) {z : ℂ} {j : ℤ}
    (hj : z ∈ g.sheetRegion j) : 0 ≤ be z ∧ be z ≤ g.depth / 2 ∧ -(2 * c.initialDepth + 2000) ≤ heightExcess c g be z ∧
      heightExcess c g be z ≤ 2 * g.depth + (2 * c.initialDepth + 2000) ∧ (2 * c.initialDepth + 2000 ≤ be z → heightExcess c g be z = 0) := by
  have hLb := H.cutoffProfileProperties.depth_ge
  have s1 := H.two_le_initialDepth
  have hb0 : be z = 0 := (hbe.eq_zero_of_mem_sheetRegion j z hj).2
  have hDD : heightExcess c g be z = 3 * g.depth + logNorm (cutoffOneSubAtThreePoints (exp (z - j * g.depth))) -
      smoothRamp c.initialDepth (2 * logNorm (exp (z - j * g.depth))) / 2 + be z / 2 - g.depth := by
    show piecewiseDepth c g z + be z / 2 - g.depth = _
    rw [piecewiseDepth_eq_of_mem_sheetRegion H hj, horizontalPosDepth_eq]
  have hlg : logNorm (exp (z - j * g.depth)) = z.re - j * g.depth := by rw [logNorm_exp, sub_intCast_mul_depth_re]
  have ha := abs_lt.1 hj.1
  have hw0 : exp (z - j * g.depth) ≠ 0 := exp_ne_zero _
  have hup := logNorm_cutoffOneSub_sub_smoothRamp_le H.cutoffProfileProperties (a := c.initialDepth) (by linarith) hw0 hj.2.2
  have hlow := le_logNorm_cutoffOneSub H.cutoffProfileProperties (b := 6 / 5 * g.depth) (by linarith) hw0 hj.2.2 hj.2.1
  have hth := smoothRamp_le_max (a := c.initialDepth) (s := 2 * logNorm (exp (z - j * g.depth))) (by linarith)
  have hth' : smoothRamp c.initialDepth (2 * logNorm (exp (z - j * g.depth))) ≤ 2 * (3 / 5 * g.depth) :=
    hth.trans (max_le (by rw [hlg]; linarith) (by linarith))
  have l4 := log_four_le_three
  have l4' := log_four_nonneg
  rw [hDD, hb0]
  exact ⟨le_refl _, by linarith, by linarith, by linarith, fun h => by linarith⟩

theorem heightExcess_bounds_of_mem_latticeRegion {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} (H : DepthConditions c g) (hbe : IsAdmissibleBaseDepth c g be) {z : ℂ} {j k : ℤ}
    (hjk : z ∈ g.latticeDiskRegion j k) : 0 ≤ be z ∧ be z ≤ g.depth / 2 ∧ -(2 * c.initialDepth + 2000) ≤ heightExcess c g be z ∧
      heightExcess c g be z ≤ 2 * g.depth + (2 * c.initialDepth + 2000) ∧ (2 * c.initialDepth + 2000 ≤ be z → heightExcess c g be z = 0) := by
  have hLb := H.cutoffProfileProperties.depth_ge
  have s1 := H.two_le_initialDepth
  have hL0 : 0 < g.depth := by linarith
  obtain ⟨-, hv0, hlt, -⟩ := ne_zero_of_mem_cuspComplement_of_norm_sub_lt hL0 hjk.1 hjk.2.1
  have hbe13 : be z = smoothRamp c.initialDepth (-2 * logNorm (g.normalizedBaseCoord (z - g.torusLattice j k))) +
      smoothRamp c.initialDepth (2 * logNorm (g.normalizedBaseCoord (z - g.torusLattice j k))) := by
    rw [hbe.eq_of_mem_latticeDiskRegion j k z hjk, triangularEndDepthSum_horizontalNeg, logNorm_twistedBaseCoord]
  have hDD : heightExcess c g be z = g.depth - logNorm (cutoffOneSubAtThreePoints (g.normalizedBaseCoord (z - g.torusLattice j k))⁻¹) -
      smoothRamp c.initialDepth (2 * logNorm (g.normalizedBaseCoord (z - g.torusLattice j k))) / 2 + be z / 2 - g.depth := by
    show piecewiseDepth c g z + be z / 2 - g.depth = _
    rw [piecewiseDepth_eq_of_mem_latticeDiskRegion H hjk, horizontalNegDepth_eq]
  have hv1 : g.normalizedBaseCoord (z - g.torusLattice j k) ≠ 1 := hjk.2.2.2
  have hXv := hjk.2.2.1
  rw [hDD, hbe13]
  set v := g.normalizedBaseCoord (z - g.torusLattice j k) with hv
  set ℓ := logNorm v with hℓ
  have hy0 : v⁻¹ ≠ 0 := inv_ne_zero hv0
  have hy1 : v⁻¹ ≠ 1 := fun h => hv1 (inv_eq_one.1 h)
  have hly : logNorm v⁻¹ = -ℓ := logNorm_inv v
  have hup := logNorm_cutoffOneSub_sub_smoothRamp_le H.cutoffProfileProperties (a := c.initialDepth) (by linarith) hy0 hy1
  have hXy : -(6 / 5 * g.depth) < logNorm (localCoordAtOne v⁻¹) := by rw [localCoordAtOne_inv hv0, logNorm_neg]; exact hXv
  have hlow := le_logNorm_cutoffOneSub H.cutoffProfileProperties (b := 6 / 5 * g.depth) (by linarith) hy0 hy1 hXy
  rw [hly, show 2 * -ℓ = -2 * ℓ by ring] at hup
  have habs := abs_lt.1 hlt
  have l4 := log_four_le_three
  have l4' := log_four_nonneg
  rcases le_total 0 ℓ with hl | hl
  · have t1 : smoothRamp c.initialDepth (-2 * ℓ) = 0 := smoothRamp_eq_zero_of_le (by linarith)
    have t2 := smoothRamp_le_max (a := c.initialDepth) (s := 2 * ℓ) (by linarith)
    rw [max_eq_left (by linarith)] at t2
    have t3 := smoothRamp_nonneg (a := c.initialDepth) (s := 2 * ℓ) (by linarith)
    rw [t1] at hup ⊢
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun h => ?_⟩
    have hbig := le_norm_of_le_logNorm hv0 (a := ℓ) (by linarith) le_rfl
    have hys : ‖v⁻¹‖ ≤ 1 / 1000 := by
      rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
    rw [H.cutoffProfileProperties.cutoffOneSub_eq_one_of_norm_le _ hy0 (by unfold cutoffRadius; linarith), logNorm_one]; ring
  · have t1 : smoothRamp c.initialDepth (2 * ℓ) = 0 := smoothRamp_eq_zero_of_le (by linarith)
    have t2 := smoothRamp_le_max (a := c.initialDepth) (s := -2 * ℓ) (by linarith)
    rw [max_eq_left (by linarith)] at t2
    have t3 := smoothRamp_nonneg (a := c.initialDepth) (s := -2 * ℓ) (by linarith)
    rw [t1]
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun h => ?_⟩
    have hl' : 999 ≤ logNorm v⁻¹ := by rw [hly]; linarith
    have hbig := le_norm_of_le_logNorm hy0 hl' le_rfl
    rw [H.cutoffProfileProperties.cutoffOneSub_eq_neg_of_le_norm _ (by unfold cutoffRadius; norm_num at hbig ⊢; linarith), logNorm_neg, hly, smoothRamp_eq_self_of_le (by linarith)]; ring

end MonopoleEquations.PiecewiseDepth
