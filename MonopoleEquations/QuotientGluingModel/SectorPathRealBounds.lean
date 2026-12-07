import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

def twoSubDivTwoAdd (a : ℝ) : ℝ := (2 - a) / (2 + a)
def twoMulDivTwoAdd (a : ℝ) : ℝ := 2 * a / (2 + a)
def halfAddInv (c : ℝ) : ℝ := 1 / 2 + 1 / c

theorem localCoordAtOne_twoSubDivTwoAdd {a : ℝ} (ha : 0 < a) : localCoordAtOne (twoSubDivTwoAdd a : ℂ) = -((a : ℝ) : ℂ) := by
  unfold localCoordAtOne twoSubDivTwoAdd
  have h1 : ((2 : ℝ) + a : ℝ) ≠ 0 := by linarith
  have h1' : (2 : ℂ) + (a : ℂ) ≠ 0 := by exact_mod_cast h1
  have h2 : ((((2 - a) / (2 + a) : ℝ)) : ℂ) + 1 ≠ 0 := by
    rw [show ((((2 - a) / (2 + a) : ℝ)) : ℂ) + 1 = (((4 / (2 + a)) : ℝ) : ℂ) by
      push_cast; field_simp; ring]
    exact_mod_cast (div_pos (by norm_num) (by linarith)).ne'
  rw [div_eq_iff h2]; push_cast; field_simp; ring

theorem transitionAtZero_twoMulDivTwoAdd {a : ℝ} (ha : 0 < a) : transitionAtZero (twoMulDivTwoAdd a : ℂ) = (a : ℂ) := by
  unfold transitionAtZero twoMulDivTwoAdd
  have h1 : (2 : ℂ) + (a : ℂ) ≠ 0 := by exact_mod_cast (show (2 : ℝ) + a ≠ 0 by linarith)
  have h2 : (2 : ℂ) - ((2 * a / (2 + a) : ℝ) : ℂ) ≠ 0 := by
    rw [show (2 : ℂ) - ((2 * a / (2 + a) : ℝ) : ℂ) = ((4 / (2 + a) : ℝ) : ℂ) by
      push_cast; field_simp; ring]
    exact_mod_cast (div_pos (by norm_num) (by linarith)).ne'
  rw [div_eq_iff h2]; push_cast; field_simp; ring

theorem transitionAtInfinity_halfAddInv {c : ℝ} (hc : 0 < c) : transitionAtInfinity (halfAddInv c : ℂ) = (c : ℂ) := by
  unfold transitionAtInfinity halfAddInv
  have : (2 : ℂ) * (((1 / 2 + 1 / c : ℝ)) : ℂ) - 1 = ((2 / c : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast; field_simp

theorem one_sub_twoSubDivTwoAdd {a : ℝ} (ha : 0 < a) : 1 - twoSubDivTwoAdd a = twoMulDivTwoAdd a := by
  unfold twoSubDivTwoAdd twoMulDivTwoAdd; field_simp; ring

theorem one_sub_inv_halfAddInv {c : ℝ} (hc : 0 < c) : 1 - (halfAddInv c)⁻¹ = twoSubDivTwoAdd c := by
  unfold twoSubDivTwoAdd halfAddInv
  have : (1 / 2 + 1 / c) = (c + 2) / (2 * c) := by field_simp
  rw [this, inv_div]; field_simp; ring

theorem twoSubDivTwoAdd_mem_Ico {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1 / 100) : 9 / 10 ≤ twoSubDivTwoAdd a ∧ twoSubDivTwoAdd a < 1 := by
  unfold twoSubDivTwoAdd
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

theorem twoMulDivTwoAdd_mem_Ioc {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1 / 100) : 0 < twoMulDivTwoAdd a ∧ twoMulDivTwoAdd a ≤ 1 / 10 := by
  unfold twoMulDivTwoAdd
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith)]; nlinarith

theorem ten_le_halfAddInv {c : ℝ} (hc : 0 < c) (h1 : c ≤ 1 / 100) : 10 ≤ halfAddInv c := by
  unfold halfAddInv
  have : 100 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  linarith

theorem logNorm_ofReal (x : ℝ) : logNorm (x : ℂ) = Real.log |x| := by
  simp [logNorm, Complex.norm_real]

theorem logNorm_transitionAtInfinity_nonneg_of_near_one {f : ℝ} (h0 : 9 / 10 ≤ f) (h1 : f < 1) : 0 ≤ logNorm (transitionAtInfinity (f : ℂ)) := by
  have : transitionAtInfinity (f : ℂ) = ((2 / (2 * f - 1) : ℝ) : ℂ) := by unfold transitionAtInfinity; push_cast; ring
  rw [this, logNorm_ofReal]; apply Real.log_nonneg
  rw [abs_div, abs_of_pos (by linarith : 0 < 2 * f - 1), le_div_iff₀ (by linarith)]
  norm_num; linarith

theorem logNorm_transitionAtZero_nonneg_of_near_one {f : ℝ} (h0 : 9 / 10 ≤ f) (h1 : f < 1) : 0 ≤ logNorm (transitionAtZero (f : ℂ)) := by
  have : transitionAtZero (f : ℂ) = ((2 * f / (2 - f) : ℝ) : ℂ) := by unfold transitionAtZero; push_cast; ring
  rw [this, logNorm_ofReal]; apply Real.log_nonneg
  rw [abs_div, abs_of_pos (by linarith : 0 < 2 - f), le_div_iff₀ (by linarith),
    abs_of_pos (by linarith : 0 < 2 * f)]
  linarith

theorem logNorm_transitionAtInfinity_nonneg_of_small {f : ℝ} (h0 : 0 < f) (h1 : f ≤ 1 / 10) : 0 ≤ logNorm (transitionAtInfinity (f : ℂ)) := by
  have : transitionAtInfinity (f : ℂ) = ((2 / (2 * f - 1) : ℝ) : ℂ) := by unfold transitionAtInfinity; push_cast; ring
  rw [this, logNorm_ofReal]; apply Real.log_nonneg
  rw [abs_div, abs_of_neg (by linarith : 2 * f - 1 < 0), le_div_iff₀ (by linarith)]
  norm_num; linarith

theorem logNorm_localCoordAtOne_nonneg_of_small {f : ℝ} (h0 : 0 < f) (h1 : f ≤ 1 / 10) : 0 ≤ logNorm (localCoordAtOne (f : ℂ)) := by
  have : localCoordAtOne (f : ℂ) = ((2 * (f - 1) / (f + 1) : ℝ) : ℂ) := by unfold localCoordAtOne; push_cast; ring
  rw [this, logNorm_ofReal]; apply Real.log_nonneg
  rw [abs_div, abs_of_pos (by linarith : 0 < f + 1), le_div_iff₀ (by linarith),
    abs_of_neg (by linarith : 2 * (f - 1) < 0)]
  linarith

theorem logNorm_transitionAtZero_nonneg_of_ten_le {f : ℝ} (h0 : 10 ≤ f) : 0 ≤ logNorm (transitionAtZero (f : ℂ)) := by
  have : transitionAtZero (f : ℂ) = ((2 * f / (2 - f) : ℝ) : ℂ) := by unfold transitionAtZero; push_cast; ring
  rw [this, logNorm_ofReal]; apply Real.log_nonneg
  rw [abs_div, abs_of_neg (by linarith : 2 - f < 0), le_div_iff₀ (by linarith),
    abs_of_pos (by linarith : 0 < 2 * f)]
  linarith

theorem logNorm_localCoordAtOne_nonneg_of_ten_le {f : ℝ} (h0 : 10 ≤ f) : 0 ≤ logNorm (localCoordAtOne (f : ℂ)) := by
  have : localCoordAtOne (f : ℂ) = ((2 * (f - 1) / (f + 1) : ℝ) : ℂ) := by unfold localCoordAtOne; push_cast; ring
  rw [this, logNorm_ofReal]; apply Real.log_nonneg
  rw [abs_div, abs_of_pos (by linarith : 0 < f + 1), le_div_iff₀ (by linarith),
    abs_of_pos (by linarith : 0 < 2 * (f - 1))]
  linarith

theorem logNorm_localCoordAtOne_nonneg_of_three_le_norm {w : ℂ} (h : 3 ≤ ‖w‖) : 0 ≤ logNorm (localCoordAtOne w) := by
  unfold logNorm localCoordAtOne
  apply Real.log_nonneg
  have h1 : ‖w‖ - 1 ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le w 1; simp at this; linarith
  have h2 : ‖w + 1‖ ≤ ‖w‖ + 1 := by
    have := norm_add_le w 1; simp at this; linarith
  have h3 : 0 < ‖w + 1‖ := by
    have := norm_sub_norm_le w (-1); simp at this; linarith
  rw [norm_div, norm_mul, le_div_iff₀ h3]; simp; linarith

theorem logNorm_localCoordAtOne_nonneg_of_norm_le_third {w : ℂ} (h : ‖w‖ ≤ 1 / 3) : 0 ≤ logNorm (localCoordAtOne w) := by
  unfold logNorm localCoordAtOne
  apply Real.log_nonneg
  have h1 : 1 - ‖w‖ ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le 1 w; rw [norm_sub_rev] at this; simp at this; linarith
  have h2 : ‖w + 1‖ ≤ ‖w‖ + 1 := by
    have := norm_add_le w 1; simp at this; linarith
  have h3 : 0 < ‖w + 1‖ := by
    have := norm_sub_norm_le 1 (-w); simp at this
    have h4 : 1 - ‖w‖ ≤ ‖1 + w‖ := by linarith
    rw [add_comm] at h4; linarith
  rw [norm_div, norm_mul, le_div_iff₀ h3]; simp; linarith

section
variable {g : GluingData}

theorem hundred_le_heightUnit (h : g.CutoffProfileProperties) : 100 ≤ g.heightUnit := by
  unfold GluingData.heightUnit; have := h.depth_ge; linarith

def expMulHeightUnit (g : GluingData) (x : ℝ) : ℝ := Real.exp (g.heightUnit * x)
theorem expMulHeightUnit_pos (x : ℝ) : 0 < expMulHeightUnit g x := Real.exp_pos _

theorem scaledLogNorm_ofReal (x : ℝ) : g.scaledLogNorm (x : ℂ) = Real.log |x| / g.heightUnit := by
  unfold GluingData.scaledLogNorm; rw [logNorm_ofReal]

theorem scaledLogNorm_expMulHeightUnit (h : g.CutoffProfileProperties) (x : ℝ) : g.scaledLogNorm (expMulHeightUnit g x : ℂ) = x := by
  have := hundred_le_heightUnit h
  rw [scaledLogNorm_ofReal, abs_of_pos (expMulHeightUnit_pos x), expMulHeightUnit, Real.log_exp]; field_simp

theorem scaledLogNorm_neg_expMulHeightUnit (h : g.CutoffProfileProperties) (x : ℝ) : g.scaledLogNorm (-(expMulHeightUnit g x : ℂ)) = x := by
  have := scaledLogNorm_expMulHeightUnit (g := g) h x; unfold GluingData.scaledLogNorm logNorm at this ⊢; rwa [norm_neg]

theorem norm_eq_one_of_scaledLogNorm_eq_zero (h : g.CutoffProfileProperties) {z : ℂ} (hz : z ≠ 0) (h0 : g.scaledLogNorm z = 0) : ‖z‖ = 1 := by
  have := hundred_le_heightUnit h
  unfold GluingData.scaledLogNorm logNorm at h0
  have h1 : Real.log ‖z‖ = 0 := by
    rcases div_eq_zero_iff.mp h0 with h2 | h2
    · exact h2
    · linarith
  have h2 := norm_pos_iff.mpr hz
  rcases Real.log_eq_zero.mp h1 with h3 | h3 | h3 <;> linarith

theorem norm_eq_expMulHeightUnit_of_scaledLogNorm_eq (h : g.CutoffProfileProperties) {z : ℂ} (hz : z ≠ 0) {x : ℝ} (h0 : g.scaledLogNorm z = x) : ‖z‖ = expMulHeightUnit g x := by
  have := hundred_le_heightUnit h
  unfold GluingData.scaledLogNorm logNorm at h0
  have h2 := norm_pos_iff.mpr hz
  have h1 : Real.log ‖z‖ = g.heightUnit * x := by field_simp at h0; linarith
  rw [expMulHeightUnit, ← h1, Real.exp_log h2]

theorem scaledLogNorm_div (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) : g.scaledLogNorm (z / w) = g.scaledLogNorm z - g.scaledLogNorm w := by
  unfold GluingData.scaledLogNorm logNorm
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw), sub_div]

theorem scaledLogNorm_expNegTwoThirdsDepth (h : g.CutoffProfileProperties) : g.scaledLogNorm (g.expNegTwoThirdsDepth : ℂ) = -2000 / 3 := by
  have := hundred_le_heightUnit h
  rw [scaledLogNorm_ofReal, GluingData.expNegTwoThirdsDepth, abs_of_pos (Real.exp_pos _), Real.log_exp, GluingData.heightUnit]
  have : g.depth ≠ 0 := by have := h.depth_ge; linarith
  field_simp; ring

theorem expMulHeightUnit_le_of_le_neg (h : g.CutoffProfileProperties) {x : ℝ} (hx : x ≤ -100) : expMulHeightUnit g x ≤ 1 / 100 := by
  have := hundred_le_heightUnit h
  unfold expMulHeightUnit
  have h1 : g.heightUnit * x ≤ -10000 := by nlinarith
  have h2 : Real.exp (g.heightUnit * x) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-100) ≤ 1 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (100 : ℝ); norm_num; linarith
  linarith

theorem le_expMulHeightUnit_of_le (h : g.CutoffProfileProperties) {x : ℝ} (hx : 100 ≤ x) : 100 ≤ expMulHeightUnit g x := by
  have := hundred_le_heightUnit h
  unfold expMulHeightUnit
  have h1 : 10000 ≤ g.heightUnit * x := by nlinarith
  have := Real.add_one_le_exp (g.heightUnit * x); linarith

end

theorem arg_ofReal_of_pos {x : ℝ} (hx : 0 < x) : arg (x : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hx.le
theorem arg_ofReal_of_neg {x : ℝ} (hx : x < 0) : arg (x : ℂ) = π := Complex.arg_ofReal_of_neg hx

def sliceTorusPoint : CircleProdCircle := (1, Circle.exp π)

theorem polarPoint_scaledLogNorm_sliceTorusPoint {g : GluingData} (h : g.CutoffProfileProperties) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    polarPoint (g.heightUnit • (g.scaledLogNorm (α : ℂ), g.scaledLogNorm (-(β : ℂ)))) (sliceTorusPoint.1 : ℂ) (sliceTorusPoint.2 : ℂ) = ((α : ℂ), -(β : ℂ)) := by
  have h0 := hundred_le_heightUnit h
  have e1 : g.heightUnit * g.scaledLogNorm (α : ℂ) = Real.log α := by
    rw [scaledLogNorm_ofReal, abs_of_pos hα]; field_simp
  have e2 : g.heightUnit * g.scaledLogNorm (-(β : ℂ)) = Real.log β := by
    unfold GluingData.scaledLogNorm logNorm; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]; field_simp
  simp only [polarPoint, sliceTorusPoint, Prod.smul_mk, smul_eq_mul, e1, e2, Real.exp_log hα, Real.exp_log hβ,
    Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I]
  ext <;> simp

end MonopoleEquations.SectorPaths
