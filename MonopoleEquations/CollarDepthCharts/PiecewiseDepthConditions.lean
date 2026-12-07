import MonopoleEquations.CollarDepthCharts.HorizontalDepthSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

structure DepthConditions (c : ConstantChoice) (g : GluingData) : Prop where
  cutoffProfileProperties : g.CutoffProfileProperties
  two_le_initialDepth : 2 ≤ c.initialDepth
  two_mul_initialDepth_add_two_le_depth : 2 * c.initialDepth + 2 ≤ g.depth

theorem torusLattice_re (g : GluingData) (j k : ℤ) : (g.torusLattice j k).re = j * g.depth := by simp [GluingData.torusLattice]
theorem torusLattice_im (g : GluingData) (j k : ℤ) : (g.torusLattice j k).im = k * (2 * π) := by simp [GluingData.torusLattice]

theorem sub_intCast_mul_depth_re (g : GluingData) (z : ℂ) (j : ℤ) : (z - j * g.depth).re = z.re - j * g.depth := by simp

theorem norm_le_of_logNorm_le {x : ℂ} (hx : x ≠ 0) {a : ℝ} (ha : 999 ≤ a) (h : logNorm x ≤ -a) : ‖x‖ ≤ 1 / 1000 := by
  rw [norm_eq_exp_logNorm hx]
  have h1 : Real.exp (logNorm x) ≤ Real.exp (-a) := Real.exp_le_exp.2 h
  have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  have h3 := thousand_le_exp ha
  have h4 := Real.exp_pos (-a)
  nlinarith

theorem le_norm_of_le_logNorm {x : ℂ} (hx : x ≠ 0) {a : ℝ} (ha : 999 ≤ a) (h : a ≤ logNorm x) : 1000 ≤ ‖x‖ := by
  rw [norm_eq_exp_logNorm hx]
  exact (thousand_le_exp ha).trans (Real.exp_le_exp.2 h)

theorem horizontalPosDepth_eq_of_le_logNorm {c : ConstantChoice} {g : GluingData} (H : DepthConditions c g) {w : ℂ} (h : 2 * g.depth / 5 ≤ logNorm w) :
    horizontalPosDepth c g w = 3 * g.depth := by
  have hLb := H.cutoffProfileProperties.depth_ge
  have hw : w ≠ 0 := by rintro rfl; simp [logNorm] at h; linarith
  have hn := le_norm_of_le_logNorm hw (a := 2 * g.depth / 5) (by linarith) h
  have hpp : cutoffOneSubAtThreePoints w = -w := H.cutoffProfileProperties.cutoffOneSub_eq_neg_of_le_norm w (by unfold cutoffRadius; norm_num; linarith)
  have ht : smoothRamp c.initialDepth (2 * logNorm w) = 2 * logNorm w := smoothRamp_eq_self_of_le (by linarith [H.two_mul_initialDepth_add_two_le_depth, H.two_le_initialDepth])
  rw [horizontalPosDepth_eq, hpp, logNorm_neg, ht]; ring

theorem horizontalPosDepth_eq_of_logNorm_le {c : ConstantChoice} {g : GluingData} (H : DepthConditions c g) {w : ℂ} (hw : w ≠ 0) (h : logNorm w ≤ -(2 * g.depth / 5)) :
    horizontalPosDepth c g w = 3 * g.depth := by
  have hLb := H.cutoffProfileProperties.depth_ge
  have hn := norm_le_of_logNorm_le hw (a := 2 * g.depth / 5) (by linarith) h
  have hpp : cutoffOneSubAtThreePoints w = 1 := H.cutoffProfileProperties.cutoffOneSub_eq_one_of_norm_le w hw (by unfold cutoffRadius; linarith)
  have ht : smoothRamp c.initialDepth (2 * logNorm w) = 0 := smoothRamp_eq_zero_of_le (by linarith [H.two_le_initialDepth])
  rw [horizontalPosDepth_eq, hpp, logNorm_one, ht]; ring

theorem eq_or_eq_add_one_of_abs_sub_mul_lt {L x : ℝ} (hL : 0 < L) {j j' : ℤ} (h : |x - j * L| < 3 / 5 * L)
    (h' : |x - j' * L| < 3 / 5 * L) : j = j' ∨ j' = j + 1 ∨ j = j' + 1 := by
  have a := abs_lt.1 h
  have b := abs_lt.1 h'
  have h1 : ((j : ℝ) - j') * L < 2 * L := by linarith
  have h2 : (-2) * L < ((j : ℝ) - j') * L := by linarith
  have h3 : ((j - j' : ℤ) : ℝ) < 2 := by push_cast; exact lt_of_mul_lt_mul_right h1 hL.le
  have h4 : (-2 : ℝ) < ((j - j' : ℤ) : ℝ) := by push_cast; exact lt_of_mul_lt_mul_right h2 hL.le
  have h5 : j - j' < 2 := by exact_mod_cast h3
  have h6 : -2 < j - j' := by exact_mod_cast h4
  omega

theorem horizontalPosDepth_eq_of_mem_sheetRegion_succ {c : ConstantChoice} {g : GluingData} (H : DepthConditions c g) {z : ℂ} {j : ℤ} (hz : z ∈ g.sheetRegion j)
    (hz' : z ∈ g.sheetRegion (j + 1)) :
    horizontalPosDepth c g (exp (z - j * g.depth)) = 3 * g.depth ∧ horizontalPosDepth c g (exp (z - ((j + 1 : ℤ) : ℂ) * g.depth)) = 3 * g.depth := by
  have a := abs_lt.1 hz.1
  have b := abs_lt.1 hz'.1
  push_cast at b
  constructor
  · apply horizontalPosDepth_eq_of_le_logNorm H
    rw [logNorm_exp, sub_intCast_mul_depth_re]; linarith
  · apply horizontalPosDepth_eq_of_logNorm_le H (exp_ne_zero _)
    rw [logNorm_exp]; push_cast; simp; linarith

theorem horizontalPosDepth_exp_sub_eq_of_mem_sheetRegion {c : ConstantChoice} {g : GluingData} (H : DepthConditions c g) {z : ℂ} {j j' : ℤ} (hz : z ∈ g.sheetRegion j)
    (hz' : z ∈ g.sheetRegion j') : horizontalPosDepth c g (exp (z - j * g.depth)) = horizontalPosDepth c g (exp (z - j' * g.depth)) := by
  have hL : 0 < g.depth := by linarith [H.cutoffProfileProperties.depth_ge]
  rcases eq_or_eq_add_one_of_abs_sub_mul_lt hL hz.1 hz'.1 with h | h | h
  · subst h; rfl
  · subst h; have := horizontalPosDepth_eq_of_mem_sheetRegion_succ H hz hz'; rw [this.1, this.2]
  · subst h; have := horizontalPosDepth_eq_of_mem_sheetRegion_succ H hz' hz; rw [this.1, this.2]

end MonopoleEquations.PiecewiseDepth
