import MonopoleEquations.QuotientGluingModel.FromNormalizedNearOne
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.FaceFoldingNormalization
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem two_le_log_hundred : (2 : ℝ) ≤ Real.log 100 := by
  rw [Real.le_log_iff_exp_le (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have := Real.exp_one_lt_three
  have h0 := Real.exp_pos 1
  nlinarith

theorem fromNormalized_horizontalNegFoldingMap_of_large (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (hw : cutoffRadius⁻¹ ≤ ‖p.2‖) :
    g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p) =
      (-g.expNegDepth ^ 2 * conj (g.fromNormalized .horizontalNeg p).2 / conj (g.fromNormalized .horizontalNeg p).1, -(conj (g.fromNormalized .horizontalNeg p).2)⁻¹) := by
  have he : cutoffRadius⁻¹ = 100 := by norm_num [cutoffRadius]
  have hpos : 0 < ‖p.2‖ := by linarith
  have hw0 : p.2 ≠ 0 := norm_pos_iff.mp hpos
  have hlg : 2 ≤ logNorm p.2 := le_trans two_le_log_hundred (Real.log_le_log (by norm_num) (he ▸ hw))
  have hbt : g.twists.radialTwist (logNorm p.2) = -(π / 2) := g.twists.radialTwist_eq_neg_pi_div_two _ hlg
  have hlgi : logNorm (conj p.2)⁻¹ = -logNorm p.2 := by simp [logNorm, Real.log_inv]
  have hbti : g.twists.radialTwist (logNorm (conj p.2)⁻¹) = π / 2 := by rw [hlgi, g.twists.radialTwist_neg, hbt, neg_neg]
  have hpp1 : cutoffOneSubAtThreePoints p.2⁻¹ = 1 :=
    hP.cutoffOneSub_eq_one_of_norm_le _ (inv_ne_zero hw0) (by rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num [cutoffRadius]) hw)
  have hpp2 : cutoffOneSubAtThreePoints (conj p.2)⁻¹⁻¹ = -conj p.2 := by
    rw [inv_inv]; exact hP.cutoffOneSub_eq_neg_of_le_norm _ (by rwa [Complex.norm_conj])
  simp only [GluingData.fromNormalized, horizontalNegFoldingMap, hbt, hbti, hpp1, hpp2]
  set E : ℂ := exp ((π / 4 : ℝ) * I) with hEd
  have hE0 : E ≠ 0 := exp_ne_zero _
  have e1 : exp (-((π / 2 / 2 : ℝ) : ℂ) * I) = E⁻¹ := by
    rw [hEd, ← exp_neg]; congr 1; push_cast; ring
  have e2 : exp (-((-(π / 2) / 2 : ℝ) : ℂ) * I) = E := by
    rw [hEd]; congr 1; push_cast; ring
  have hI : exp (((π / 2 : ℝ) : ℂ) * I) = I := by
    rw [exp_mul_I]; push_cast; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have e3 : exp (-((π / 2 : ℝ) : ℂ) * I) = -I := by
    rw [show -((π / 2 : ℝ) : ℂ) * I = -(((π / 2 : ℝ) : ℂ) * I) by ring, exp_neg, hI, inv_I]
  have e4 : exp (-((-(π / 2) : ℝ) : ℂ) * I) = I := by
    rw [show -((-(π / 2) : ℝ) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, hI]
  have hE2 : E * E = I := by
    rw [hEd, ← exp_add, show ((π / 4 : ℝ) : ℂ) * I + ((π / 4 : ℝ) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, hI]
  have hcE : conj E = E⁻¹ := by
    rw [hEd, ← exp_conj, ← exp_neg]; congr 1; simp [conj_ofReal, map_ofNat]
  rw [e1, e2, e3, e4]
  simp only [map_mul, conj_ofReal, conj_I, map_one, hcE, GluingData.expNegDepth]
  have hq : (Real.exp (-g.depth) : ℂ) ≠ 0 := by simp only [ne_eq, ofReal_eq_zero]; exact (Real.exp_pos _).ne'
  have hc1 : conj p.1 ≠ 0 := (map_ne_zero _).mpr h1
  have hc2 : conj p.2 ≠ 0 := (map_ne_zero _).mpr hw0
  refine Prod.ext ?_ ?_
  · field_simp
    rw [sq, hE2, I_mul_I]
  · field_simp
    rw [I_sq]; ring

end MonopoleEquations.FaceFoldingNormalization
