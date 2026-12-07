import MonopoleEquations.QuotientGluingModel.FoldedGluedPairCancellation
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RealBasePointBounds
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

def expLogBasePoint (g : GluingData) : ℂ := exp (((Real.log (basePointOfExpNegDepth g) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)
def expNegLogBasePoint (g : GluingData) : ℂ := exp (((-Real.log (basePointOfExpNegDepth g) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)

lemma expLogBasePoint_eq (hn : NumericalBounds g) : expLogBasePoint g = (basePointOfExpNegDepth g : ℂ) := by
  rw [expLogBasePoint, ofReal_zero, zero_mul, add_zero, ← ofReal_exp, Real.exp_log (basePointOfExpNegDepth_pos hn)]

lemma expNegLogBasePoint_eq (hn : NumericalBounds g) : expNegLogBasePoint g = ((basePointOfExpNegDepth g)⁻¹ : ℝ) := by
  rw [expNegLogBasePoint, ofReal_zero, zero_mul, add_zero, ← ofReal_exp, Real.exp_neg, Real.exp_log (basePointOfExpNegDepth_pos hn)]

lemma norm_basePointOfExpNegDepth (hn : NumericalBounds g) : ‖(basePointOfExpNegDepth g : ℂ)‖ = basePointOfExpNegDepth g := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (basePointOfExpNegDepth_pos hn)]
lemma norm_inv_basePointOfExpNegDepth (hn : NumericalBounds g) : ‖(((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ)‖ = (basePointOfExpNegDepth g)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (basePointOfExpNegDepth_pos hn))]

lemma abs_scaledLogNorm_basePointOfExpNegDepth_le (hn : NumericalBounds g) : |g.scaledLogNorm (basePointOfExpNegDepth g : ℂ)| ≤ 1 / 100 := abs_scaledLogNorm_le_of_abs_log_norm_le hn _ (by rw [norm_basePointOfExpNegDepth hn]; exact abs_log_basePointOfExpNegDepth_le hn)
lemma abs_scaledLogNorm_inv_basePoint_le (hn : NumericalBounds g) : |g.scaledLogNorm (((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ)| ≤ 1 / 100 :=
  abs_scaledLogNorm_le_of_abs_log_norm_le hn _ (by rw [norm_inv_basePointOfExpNegDepth hn]; exact abs_log_inv_basePointOfExpNegDepth_le hn)

lemma norm_basePoint_sub_one_le (hn : NumericalBounds g) : ‖(basePointOfExpNegDepth g : ℂ) - 1‖ ≤ 1 / 400 := by
  rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [one_lt_basePointOfExpNegDepth hn])]; exact basePointOfExpNegDepth_sub_one_le hn
lemma norm_inv_basePoint_sub_one_le (hn : NumericalBounds g) : ‖(((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ) - 1‖ ≤ 1 / 400 := by
  rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_pos (one_sub_inv_basePointOfExpNegDepth_bounds hn).1]; exact (one_sub_inv_basePointOfExpNegDepth_bounds hn).2

lemma basePoint_ne_one (hn : NumericalBounds g) : (basePointOfExpNegDepth g : ℂ) ≠ 1 := by exact_mod_cast (one_lt_basePointOfExpNegDepth hn).ne'
lemma inv_basePoint_ne_one (hn : NumericalBounds g) : (((basePointOfExpNegDepth g)⁻¹ : ℝ) : ℂ) ≠ 1 := by
  have := (one_sub_inv_basePointOfExpNegDepth_bounds hn).1; exact_mod_cast (by linarith : (basePointOfExpNegDepth g)⁻¹ ≠ 1)
lemma basePoint_ne_zero (hn : NumericalBounds g) : (basePointOfExpNegDepth g : ℂ) ≠ 0 := by exact_mod_cast (basePointOfExpNegDepth_pos hn).ne'

lemma not_exists_int_eq_of_abs_lt_one (x : ℝ) (h0 : x ≠ 0) (h1 : |x| < 1) : ¬ ∃ j : ℤ, x = j := by
  rintro ⟨j, rfl⟩
  have : |j| < 1 := by exact_mod_cast h1
  have : j = 0 := by rw [abs_lt] at this; omega
  subst this; exact h0 (by simp)

lemma areaCoord_log_basePoint_pos_and_le (hn : NumericalBounds g) : 0 < g.areaCoord (Real.log (basePointOfExpNegDepth g)) ∧ g.areaCoord (Real.log (basePointOfExpNegDepth g)) ≤ 1 / 8 := by
  have h := areaCoord_strictMono (g := g) (Real.log_pos (one_lt_basePointOfExpNegDepth hn))
  rw [areaCoord_zero] at h
  exact ⟨h, (abs_le.1 (g.abs_areaCoord_le_of_abs_le_one _ (abs_log_basePointOfExpNegDepth_le hn))).2⟩

lemma areaTwist_areaCoord_log_basePoint_eq_zero (hn : NumericalBounds g) : g.twists.areaTwist (g.areaCoord (Real.log (basePointOfExpNegDepth g))) = 0 ∧
    g.twists.areaTwist (g.areaCoord (-Real.log (basePointOfExpNegDepth g))) = 0 := by
  have h := areaCoord_log_basePoint_pos_and_le hn
  constructor
  · exact g.twists.areaTwist_eq_zero _ (by rw [abs_le]; constructor <;> linarith)
  · rw [g.areaCoord_neg]; exact g.twists.areaTwist_eq_zero _ (by rw [abs_le]; constructor <;> linarith)

lemma eq_div_of_localCoordAtOne_eq_real (z : ℂ) (x : ℝ) (h : localCoordAtOne z = x) (h0 : x ≠ 0) (h2 : |x| < 1) :
    z = (((2 + x) / (2 - x) : ℝ) : ℂ) := by
  have hx2 : x ≠ 2 := by intro e; rw [e] at h2; norm_num at h2
  rw [eq_div_of_localCoordAtOne_eq z x h (by exact_mod_cast h0) (by exact_mod_cast hx2)]
  push_cast; rfl

lemma basePoint_eq_div : (basePointOfExpNegDepth g) = (2 + g.expNegDepth) / (2 - g.expNegDepth) := rfl
lemma inv_basePoint_eq_div : (basePointOfExpNegDepth g)⁻¹ = (2 + -g.expNegDepth) / (2 - -g.expNegDepth) := by
  rw [basePointOfExpNegDepth, inv_div]; ring

lemma arg_eq_zero_of_eq_nonneg_real (z : ℂ) (x : ℝ) (hz : z = x) (hx : 0 ≤ x) : arg z = 0 := by
  rw [hz]; exact Complex.arg_ofReal_of_nonneg hx

variable (hB : BasicCutoffProperties) (hsm : g.params.IsSmall (1 / 1000))
include hB hsm

lemma exists_normalizedTubeChart_horizontalDeck_fst_eq (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (a b : ℝ) (he : g.fromNormalized .horizontalDeck p = ((a : ℂ), (b : ℂ))) :
    ∃ r : ℝ, |r| ≤ 1 / 4 ∧ (g.normalizedTubeChart .horizontalDeck p).1 = ((b * (1 - r) : ℝ) : ℂ) := by
  have hd : ((a : ℂ), (b : ℂ)) ∈ horizontalTubeDomain g.params := he ▸ hp.2.2
  rw [normalizedTubeChart_horizontalDeck_fst, he]; exact exists_horizontalTubeChart_fst_ofReal_eq hB g.params hsm a b hd

lemma exists_normalizedTubeChart_horizontalNeg_fst_eq (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (a b : ℝ) (he : g.fromNormalized .horizontalNeg p = ((a : ℂ), (b : ℂ))) :
    ∃ r : ℝ, |r| ≤ 1 / 4 ∧ (g.normalizedTubeChart .horizontalNeg p).1 = ((-(b * (1 - r))⁻¹ : ℝ) : ℂ) := by
  have hd : ((a : ℂ), (b : ℂ)) ∈ horizontalTubeDomain g.params := he ▸ hp.2.2
  obtain ⟨r, hr, e⟩ := exists_horizontalTubeChart_fst_ofReal_eq hB g.params hsm a b hd
  refine ⟨r, hr, ?_⟩
  rw [normalizedTubeChart_horizontalNeg_fst, he, e, ← neg_inv]; push_cast; ring

end MonopoleEquations.RealBasePointBounds
