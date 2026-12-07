import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RealBasePointBounds
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

structure NumericalBounds (g : GluingData) : Prop where
  le_depth : 100000 ≤ g.depth
  cutoffRadius_pos : 0 < g.params.cutoffRadius
  cutoffRadius_lt : g.params.cutoffRadius < 1 / 1000

lemma numericalBounds_of_isAdmissible (hp : ParameterBoundsHold) (hg : g.IsAdmissible) : NumericalBounds g := by
  have h := hp g hg
  exact ⟨h.depth_ge, h.tubeRadius_bounds.2.1, h.tubeRadius_bounds.2.2.1⟩

lemma expNegDepth_pos : 0 < g.expNegDepth := Real.exp_pos _

lemma expNegDepth_lt (hn : NumericalBounds g) : g.expNegDepth < 1 / 1000 := by
  have h := Real.add_one_le_exp g.depth
  have hq : g.expNegDepth * Real.exp g.depth = 1 := by rw [GluingData.expNegDepth, ← Real.exp_add]; simp
  have hL := hn.le_depth
  have h0 := expNegDepth_pos (g := g)
  have : g.expNegDepth * 100001 ≤ g.expNegDepth * Real.exp g.depth := mul_le_mul_of_nonneg_left (by linarith) h0.le
  linarith

lemma heightUnit_pos (hn : NumericalBounds g) : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith [hn.le_depth]
lemma hundred_le_heightUnit (hn : NumericalBounds g) : 100 ≤ g.heightUnit := by unfold GluingData.heightUnit; linarith [hn.le_depth]

lemma scaledLogNorm_eq (z : ℂ) : g.scaledLogNorm z = Real.log ‖z‖ / g.heightUnit := rfl

lemma scaledLogNorm_expNegDepth (hn : NumericalBounds g) : g.scaledLogNorm (g.expNegDepth : ℂ) = -1000 := by
  have hL := hn.le_depth
  rw [scaledLogNorm_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos expNegDepth_pos, GluingData.expNegDepth, Real.log_exp, GluingData.heightUnit]
  field_simp

lemma scaledLogNorm_neg_expNegDepth (hn : NumericalBounds g) : g.scaledLogNorm (-(g.expNegDepth : ℂ)) = -1000 := by
  rw [scaledLogNorm_eq, norm_neg, ← scaledLogNorm_eq, scaledLogNorm_expNegDepth hn]

lemma abs_scaledLogNorm_le_of_abs_log_norm_le (hn : NumericalBounds g) (z : ℂ) (h : |Real.log ‖z‖| ≤ 1) : |g.scaledLogNorm z| ≤ 1 / 100 := by
  have h0 := heightUnit_pos hn
  have h1 := hundred_le_heightUnit hn
  rw [scaledLogNorm_eq, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  nlinarith

lemma scaledLogNorm_of_norm_eq_one (z : ℂ) (h : ‖z‖ = 1) : g.scaledLogNorm z = 0 := by
  rw [scaledLogNorm_eq, h, Real.log_one, zero_div]

lemma scaledLogNorm_nonneg_of_one_le_norm (hn : NumericalBounds g) (z : ℂ) (h : 1 ≤ ‖z‖) : 0 ≤ g.scaledLogNorm z := by
  rw [scaledLogNorm_eq]; exact div_nonneg (Real.log_nonneg h) (heightUnit_pos hn).le

def basePointOfExpNegDepth (g : GluingData) : ℝ := (2 + g.expNegDepth) / (2 - g.expNegDepth)

lemma basePointOfExpNegDepth_sub_one (hn : NumericalBounds g) : basePointOfExpNegDepth g - 1 = 2 * g.expNegDepth / (2 - g.expNegDepth) := by
  have := expNegDepth_lt hn
  have : 2 - g.expNegDepth ≠ 0 := by linarith
  rw [basePointOfExpNegDepth]; field_simp; ring

lemma one_lt_basePointOfExpNegDepth (hn : NumericalBounds g) : 1 < basePointOfExpNegDepth g := by
  have h := expNegDepth_lt hn
  have h0 := expNegDepth_pos (g := g)
  have : 0 < 2 * g.expNegDepth / (2 - g.expNegDepth) := div_pos (by linarith) (by linarith)
  linarith [basePointOfExpNegDepth_sub_one hn]

lemma basePointOfExpNegDepth_sub_one_le (hn : NumericalBounds g) : basePointOfExpNegDepth g - 1 ≤ 1 / 400 := by
  have h := expNegDepth_lt hn
  have h0 := expNegDepth_pos (g := g)
  rw [basePointOfExpNegDepth_sub_one hn, div_le_iff₀ (by linarith)]
  nlinarith

lemma basePointOfExpNegDepth_pos (hn : NumericalBounds g) : 0 < basePointOfExpNegDepth g := by linarith [one_lt_basePointOfExpNegDepth hn]

lemma one_sub_inv_basePointOfExpNegDepth_bounds (hn : NumericalBounds g) : 0 < 1 - (basePointOfExpNegDepth g)⁻¹ ∧ 1 - (basePointOfExpNegDepth g)⁻¹ ≤ 1 / 400 := by
  have h1 := one_lt_basePointOfExpNegDepth hn
  have h2 := basePointOfExpNegDepth_sub_one_le hn
  have hw0 : 0 < basePointOfExpNegDepth g := by linarith
  have : (basePointOfExpNegDepth g)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have e : 1 - (basePointOfExpNegDepth g)⁻¹ = (basePointOfExpNegDepth g - 1) / basePointOfExpNegDepth g := by field_simp
  have : (basePointOfExpNegDepth g - 1) / basePointOfExpNegDepth g ≤ basePointOfExpNegDepth g - 1 := div_le_self (by linarith) h1.le
  constructor <;> linarith

lemma abs_log_basePointOfExpNegDepth_le (hn : NumericalBounds g) : |Real.log (basePointOfExpNegDepth g)| ≤ 1 := by
  have h1 := Real.log_pos (one_lt_basePointOfExpNegDepth hn)
  have := Real.log_le_sub_one_of_pos (basePointOfExpNegDepth_pos hn)
  rw [abs_of_pos h1]; linarith [basePointOfExpNegDepth_sub_one_le hn]

lemma abs_log_inv_basePointOfExpNegDepth_le (hn : NumericalBounds g) : |Real.log (basePointOfExpNegDepth g)⁻¹| ≤ 1 := by
  rw [Real.log_inv, abs_neg]; exact abs_log_basePointOfExpNegDepth_le hn

lemma localCoordAtOne_basePointOfExpNegDepth (hn : NumericalBounds g) : localCoordAtOne (basePointOfExpNegDepth g : ℂ) = (g.expNegDepth : ℂ) := by
  have h := expNegDepth_lt hn
  have h1 : (2 : ℂ) - g.expNegDepth ≠ 0 := by exact_mod_cast (by linarith : (2 : ℝ) - g.expNegDepth ≠ 0)
  have h2 : (2 : ℂ) + g.expNegDepth ≠ 0 := by exact_mod_cast (by linarith [expNegDepth_pos (g := g)] : (2 : ℝ) + g.expNegDepth ≠ 0)
  rw [localCoordAtOne, basePointOfExpNegDepth]; push_cast
  have h3 : (2 + (g.expNegDepth : ℂ)) / (2 - g.expNegDepth) + 1 = 4 / (2 - g.expNegDepth) := by field_simp; ring
  rw [h3]; field_simp; ring

lemma localCoordAtOne_inv_basePointOfExpNegDepth (hn : NumericalBounds g) : localCoordAtOne ((basePointOfExpNegDepth g)⁻¹ : ℝ) = -(g.expNegDepth : ℂ) := by
  have h := expNegDepth_lt hn
  have h1 : (2 : ℂ) - g.expNegDepth ≠ 0 := by exact_mod_cast (by linarith : (2 : ℝ) - g.expNegDepth ≠ 0)
  have h2 : (2 : ℂ) + g.expNegDepth ≠ 0 := by exact_mod_cast (by linarith [expNegDepth_pos (g := g)] : (2 : ℝ) + g.expNegDepth ≠ 0)
  rw [localCoordAtOne, basePointOfExpNegDepth]; push_cast
  rw [inv_div]
  have h3 : (2 - (g.expNegDepth : ℂ)) / (2 + g.expNegDepth) + 1 = 4 / (2 + g.expNegDepth) := by field_simp; ring
  rw [h3]; field_simp; ring

lemma eq_div_of_localCoordAtOne_eq (z X : ℂ) (h : localCoordAtOne z = X) (h0 : X ≠ 0) (h2 : X ≠ 2) : z = (2 + X) / (2 - X) := by
  have hz : z + 1 ≠ 0 := by
    intro hz; rw [localCoordAtOne, hz, div_zero] at h; exact h0 h.symm
  have h2' : (2 : ℂ) - X ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  rw [localCoordAtOne, div_eq_iff hz] at h
  rw [eq_div_iff h2']
  linear_combination h

end MonopoleEquations.RealBasePointBounds
