import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.LevelConnectingPaths
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

theorem hundred_le_heightUnit (P : g.CutoffProfileProperties) : 100 ≤ g.heightUnit := by
  have := P.depth_ge; unfold GluingData.heightUnit; linarith

theorem heightUnit_pos (P : g.CutoffProfileProperties) : 0 < g.heightUnit := by linarith [hundred_le_heightUnit P]

theorem depth_eq_thousand_mul_heightUnit (g : GluingData) : g.depth = 1000 * g.heightUnit := by unfold GluingData.heightUnit; ring

def expHeightScaled (g : GluingData) (a : ℝ) : ℝ := Real.exp (g.heightUnit * a)

theorem expHeightScaled_pos (a : ℝ) : 0 < expHeightScaled g a := Real.exp_pos _

theorem logNorm_ofReal (x : ℝ) : logNorm (x : ℂ) = Real.log |x| := by
  simp [logNorm, Complex.norm_real, Real.norm_eq_abs]

theorem scaledLogNorm_ofReal (x : ℝ) : g.scaledLogNorm (x : ℂ) = Real.log |x| / g.heightUnit := by
  rw [GluingData.scaledLogNorm, logNorm_ofReal]

theorem logNorm_expHeightScaled (a : ℝ) : logNorm ((expHeightScaled g a : ℝ) : ℂ) = g.heightUnit * a := by
  rw [logNorm_ofReal, abs_of_pos (expHeightScaled_pos a), expHeightScaled, Real.log_exp]

theorem logNorm_neg_expHeightScaled (a : ℝ) : logNorm ((-expHeightScaled g a : ℝ) : ℂ) = g.heightUnit * a := by
  rw [logNorm_ofReal, abs_neg, abs_of_pos (expHeightScaled_pos a), expHeightScaled, Real.log_exp]

theorem scaledLogNorm_expHeightScaled (P : g.CutoffProfileProperties) (a : ℝ) : g.scaledLogNorm ((expHeightScaled g a : ℝ) : ℂ) = a := by
  rw [GluingData.scaledLogNorm, logNorm_expHeightScaled]; field_simp [(heightUnit_pos P).ne']

theorem scaledLogNorm_neg_expHeightScaled (P : g.CutoffProfileProperties) (a : ℝ) : g.scaledLogNorm ((-expHeightScaled g a : ℝ) : ℂ) = a := by
  rw [GluingData.scaledLogNorm, logNorm_neg_expHeightScaled]; field_simp [(heightUnit_pos P).ne']

theorem scaledLogNorm_nonneg_of_one_le_abs (P : g.CutoffProfileProperties) {x : ℝ} (h : 1 ≤ |x|) : 0 ≤ g.scaledLogNorm (x : ℂ) := by
  rw [scaledLogNorm_ofReal]; exact div_nonneg (Real.log_nonneg h) (heightUnit_pos P).le

theorem exp_le_one_div_hundred_of_le {x : ℝ} (hx : x ≤ -99) : Real.exp x ≤ 1 / 100 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos x
  nlinarith

theorem expHeightScaled_le_of_le_neg_one (P : g.CutoffProfileProperties) {a : ℝ} (ha : a ≤ -1) : expHeightScaled g a ≤ 1 / 100 := by
  have := hundred_le_heightUnit P
  exact exp_le_one_div_hundred_of_le (by nlinarith)

theorem hundred_le_exp_of_le {x : ℝ} (hx : 99 ≤ x) : 100 ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

theorem hundred_le_expHeightScaled_of_one_le (P : g.CutoffProfileProperties) {a : ℝ} (ha : 1 ≤ a) : 100 ≤ expHeightScaled g a := by
  have := hundred_le_heightUnit P
  exact hundred_le_exp_of_le (by nlinarith)

theorem transitionAtZero_ofReal (f : ℝ) : transitionAtZero (f : ℂ) = ((2 * f / (2 - f) : ℝ) : ℂ) := by unfold transitionAtZero; push_cast; ring
theorem transitionAtInfinity_ofReal (f : ℝ) : transitionAtInfinity (f : ℂ) = ((2 / (2 * f - 1) : ℝ) : ℂ) := by unfold transitionAtInfinity; push_cast; ring
theorem localCoordAtOne_ofReal (f : ℝ) : localCoordAtOne (f : ℂ) = ((2 * (f - 1) / (f + 1) : ℝ) : ℂ) := by unfold localCoordAtOne; push_cast; ring

def basePointTwoMulDivTwoAdd (v : ℝ) : ℝ := 2 * v / (2 + v)
def basePointTwoAddDivTwoSub (a : ℝ) : ℝ := (2 + a) / (2 - a)

theorem two_mul_div_two_sub_basePointTwoMulDivTwoAdd {v : ℝ} (hv : |v| ≤ 1 / 100) : 2 * basePointTwoMulDivTwoAdd v / (2 - basePointTwoMulDivTwoAdd v) = v := by
  have h1 : (2 : ℝ) + v ≠ 0 := by intro h; have := abs_le.1 hv; linarith
  unfold basePointTwoMulDivTwoAdd
  have h2 : (2 : ℝ) - 2 * v / (2 + v) = 4 / (2 + v) := by field_simp; ring
  rw [h2]; field_simp; ring

theorem two_mul_sub_one_div_add_one_basePointTwoAddDivTwoSub {a : ℝ} (ha : |a| ≤ 1 / 100) : 2 * (basePointTwoAddDivTwoSub a - 1) / (basePointTwoAddDivTwoSub a + 1) = a := by
  have h1 : (2 : ℝ) - a ≠ 0 := by intro h; have := abs_le.1 ha; linarith
  unfold basePointTwoAddDivTwoSub
  have h2 : (2 + a) / (2 - a) - 1 = 2 * a / (2 - a) := by field_simp; ring
  have h3 : (2 + a) / (2 - a) + 1 = 4 / (2 - a) := by field_simp; ring
  rw [h2, h3]; field_simp; ring

theorem transitionAtZero_basePointTwoMulDivTwoAdd {v : ℝ} (hv : |v| ≤ 1 / 100) : transitionAtZero ((basePointTwoMulDivTwoAdd v : ℝ) : ℂ) = ((v : ℝ) : ℂ) := by
  rw [transitionAtZero_ofReal, two_mul_div_two_sub_basePointTwoMulDivTwoAdd hv]

theorem localCoordAtOne_basePointTwoAddDivTwoSub {a : ℝ} (ha : |a| ≤ 1 / 100) : localCoordAtOne ((basePointTwoAddDivTwoSub a : ℝ) : ℂ) = ((a : ℝ) : ℂ) := by
  rw [localCoordAtOne_ofReal, two_mul_sub_one_div_add_one_basePointTwoAddDivTwoSub ha]

theorem one_le_abs_div_of_abs_le {a b : ℝ} (hb : b ≠ 0) (h : |b| ≤ |a|) : 1 ≤ |a / b| := by
  rw [abs_div]; exact (one_le_div (abs_pos.2 hb)).2 h

theorem basePointTwoMulDivTwoAdd_bounds {v : ℝ} (h0 : v ≠ 0) (h1 : |v| ≤ 1 / 100) :
    basePointTwoMulDivTwoAdd v ≠ 0 ∧ basePointTwoMulDivTwoAdd v ≠ 1 ∧ |basePointTwoMulDivTwoAdd v| ≤ 1 / 50 ∧ 1 ≤ |2 / (2 * basePointTwoMulDivTwoAdd v - 1)| ∧ 1 ≤ |2 * (basePointTwoMulDivTwoAdd v - 1) / (basePointTwoMulDivTwoAdd v + 1)| := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  have hp : (0 : ℝ) < 2 + v := by linarith
  have hw : |basePointTwoMulDivTwoAdd v| ≤ 1 / 50 := by
    unfold basePointTwoMulDivTwoAdd; rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_mul]
    norm_num; nlinarith [abs_nonneg v]
  obtain ⟨b1, b2⟩ := abs_le.1 hw
  refine ⟨?_, ?_, hw, ?_, ?_⟩
  · unfold basePointTwoMulDivTwoAdd; exact div_ne_zero (by intro h; apply h0; linarith) hp.ne'
  · intro h; linarith
  · apply one_le_abs_div_of_abs_le (by linarith)
    rw [abs_of_neg (by linarith), abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  · apply one_le_abs_div_of_abs_le (by linarith)
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith

theorem basePointTwoAddDivTwoSub_bounds {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 100) :
    basePointTwoAddDivTwoSub a ≠ 0 ∧ basePointTwoAddDivTwoSub a ≠ 1 ∧ |basePointTwoAddDivTwoSub a - 1| ≤ 2 * a ∧ 1 ≤ |2 * basePointTwoAddDivTwoSub a / (2 - basePointTwoAddDivTwoSub a)| ∧ 1 ≤ |2 / (2 * basePointTwoAddDivTwoSub a - 1)| := by
  have hp : (0 : ℝ) < 2 - a := by linarith
  have e1 : basePointTwoAddDivTwoSub a - 1 = 2 * a / (2 - a) := by unfold basePointTwoAddDivTwoSub; field_simp; ring
  have e2 : 2 * basePointTwoAddDivTwoSub a / (2 - basePointTwoAddDivTwoSub a) = 2 * (2 + a) / (2 - 3 * a) := by
    have : (2 : ℝ) - 3 * a ≠ 0 := by linarith
    unfold basePointTwoAddDivTwoSub
    have h3 : 2 - (2 + a) / (2 - a) = (2 - 3 * a) / (2 - a) := by field_simp; ring
    rw [h3]; field_simp
  have e3 : 2 / (2 * basePointTwoAddDivTwoSub a - 1) = 2 * (2 - a) / (2 + 3 * a) := by
    have : (2 : ℝ) + 3 * a ≠ 0 := by linarith
    unfold basePointTwoAddDivTwoSub
    have h3 : 2 * ((2 + a) / (2 - a)) - 1 = (2 + 3 * a) / (2 - a) := by field_simp; ring
    rw [h3]; field_simp
  have hw1 : 0 < basePointTwoAddDivTwoSub a - 1 := by rw [e1]; positivity
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [abs_of_pos hw1, e1, div_le_iff₀ hp]; nlinarith
  · rw [e2]; apply one_le_abs_div_of_abs_le (by linarith)
    rw [abs_of_pos (by linarith), abs_of_pos (by nlinarith)]; linarith
  · rw [e3]; apply one_le_abs_div_of_abs_le (by linarith)
    rw [abs_of_pos (by linarith), abs_of_pos (by nlinarith)]; nlinarith

theorem one_le_abs_two_mul_sub_one_div_add_one_of_le {y : ℝ} (h : y ≤ -100) : 1 ≤ |2 * (y - 1) / (y + 1)| := by
  apply one_le_abs_div_of_abs_le (by linarith)
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

end MonopoleEquations.LevelConnectingPaths
