import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.TubeShearCutoffs.BasicCutoffProperties
import FourManifoldQuotient.TubeShearCutoffs.ContractiveShearInverse
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CutoffCoefficientNormBounds

lemma mem_genericLocus_and_one_lt_norm_secondFibration (w z : ℂ) (χ : ℝ) (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hw : w ≠ 0) (hz : z ≠ 0)
    (hz1 : ‖z‖ ≤ 1 / 4) (hz2 : ‖z‖ ≤ ‖w‖ / 4) (h3 : (1 - χ) * ‖z‖ < ‖w - 1‖) :
    ((w * (1 - (χ : ℂ) * z / 2), 2 / (2 - z)) : ComplexTwoSpace) ∈ genericLocus ∧
      1 < ‖secondFibration (w * (1 - (χ : ℂ) * z / 2), 2 / (2 - z))‖ := by
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h2z : 7 / 4 ≤ ‖2 - z‖ := by
    have := norm_sub_norm_le (2 : ℂ) z
    simp at this; linarith
  have h2 : (2 : ℂ) - z ≠ 0 := by
    intro h; rw [h] at h2z; norm_num at h2z
  have hχz : ‖(χ : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    nlinarith
  have h2χ : 7 / 4 ≤ ‖2 - (χ : ℂ) * z‖ := by
    have := norm_sub_norm_le (2 : ℂ) ((χ : ℂ) * z)
    simp only [Complex.norm_ofNat] at this; linarith
  have hc : ‖((1 - χ : ℝ) : ℂ) * z‖ = (1 - χ) * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  set m : ℂ := 2 * w - (χ : ℂ) * w * z + z with hm
  have hm1 : 3 / 2 * ‖w‖ ≤ ‖m‖ := by
    have e : 2 * w = m + ((χ : ℂ) * z) * w - z := by rw [hm]; ring
    have := norm_add_le (m + ((χ : ℂ) * z) * w) (-z)
    have h4 := norm_add_le m (((χ : ℂ) * z) * w)
    rw [← sub_eq_add_neg, ← e, norm_neg, norm_mul] at this
    rw [norm_mul] at h4
    simp only [Complex.norm_ofNat] at this
    have : ‖(χ : ℂ) * z‖ * ‖w‖ ≤ 1 / 4 * ‖w‖ := mul_le_mul_of_nonneg_right (hχz.trans hz1) hwp.le
    linarith
  have hm0 : m ≠ 0 := by
    intro h; rw [h] at hm1; simp at hm1; linarith
  have hm2 : m - 2 ≠ 0 := by
    intro h
    have e : (w - 1) * (2 - (χ : ℂ) * z) = -(((1 - χ : ℝ) : ℂ) * z) := by
      rw [hm] at h; push_cast; linear_combination h
    have := congrArg norm e
    rw [norm_neg, hc, norm_mul] at this
    have : ‖w - 1‖ * (7 / 4) ≤ ‖w - 1‖ * ‖2 - (χ : ℂ) * z‖ :=
      mul_le_mul_of_nonneg_left h2χ (norm_nonneg _)
    linarith [norm_nonneg (w - 1)]
  have e1 : (1 + w * (1 - (χ : ℂ) * z / 2)) * (2 / (2 - z)) - 1 = m / (2 - z) := by
    rw [hm]; field_simp; ring
  have e2 : (2 : ℂ) / (2 - z) - 1 = z / (2 - z) := by
    field_simp; ring
  have e3 : w * (1 - (χ : ℂ) * z / 2) * (2 / (2 - z)) - 1 = (m - 2) / (2 - z) := by
    rw [hm]; field_simp; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine mul_ne_zero hw ?_
    intro h
    have e : (χ : ℂ) * z = 2 := by linear_combination -2 * h
    have := congrArg norm e
    simp only [Complex.norm_ofNat] at this
    linarith
  · exact sub_ne_zero.1 (by rw [e2]; exact div_ne_zero hz h2)
  · exact sub_ne_zero.1 (by rw [e3]; exact div_ne_zero hm2 h2)
  · exact sub_ne_zero.1 (by rw [e1]; exact div_ne_zero hm0 h2)
  · have e : secondFibration (w * (1 - (χ : ℂ) * z / 2), 2 / (2 - z)) = -(m * (2 - z)) / (z * (m - 2)) := by
      simp only [secondFibration]
      rw [e1, e2, e3]; field_simp
    rw [e, norm_div, norm_neg, norm_mul, norm_mul,
      one_lt_div (mul_pos hzp (norm_pos_iff.2 hm2))]
    have : ‖m - 2‖ ≤ ‖m‖ + 2 := by
      have := norm_sub_le m 2
      simpa using this
    have hmp : 0 < ‖m‖ := norm_pos_iff.2 hm0
    have a1 : ‖z‖ * ‖m - 2‖ ≤ ‖z‖ * (‖m‖ + 2) := mul_le_mul_of_nonneg_left this hzp.le
    have a2 : ‖m‖ * (7 / 4) ≤ ‖m‖ * ‖2 - z‖ := mul_le_mul_of_nonneg_left h2z hmp.le
    have a3 : ‖z‖ * ‖m‖ ≤ 1 / 4 * ‖m‖ := mul_le_mul_of_nonneg_right hz1 hmp.le
    nlinarith

end MonopoleEquations.CutoffCoefficientNormBounds
