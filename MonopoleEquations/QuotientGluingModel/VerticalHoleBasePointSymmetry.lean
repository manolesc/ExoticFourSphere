import MonopoleEquations.QuotientGluingModel.VerticalHoleBasePointBounds
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.VerticalHoleBasePoint

variable {g : GluingData}

lemma ne_zero_of_norm_small {f ν : ℂ} (hf : 1 / 2 ≤ ‖f - 1‖) (hν : ‖ν‖ ≤ 1 / 100) :
    f - 1 - ν ≠ 0 ∧ (f - 1) * (1 - ν) - ν ≠ 0 := by
  constructor
  · intro h
    have : ‖f - 1‖ = ‖ν‖ := by rw [show f - 1 = ν by linear_combination h]
    linarith
  · intro h
    have e : ‖f - 1‖ * ‖1 - ν‖ = ‖ν‖ := by
      rw [← norm_mul, show (f - 1) * (1 - ν) = ν by linear_combination h]
    have h1 : 99 / 100 ≤ ‖1 - ν‖ := by
      have := norm_sub_norm_le (1 : ℂ) ν; rw [norm_one] at this; linarith
    nlinarith [norm_nonneg ν]

lemma negInversionSymmetry_deckInvolution {ν f : ℂ} (hν : ν ≠ 0) (hf : f ≠ 0) (h1 : f - 1 - ν ≠ 0)
    (h2 : (f - 1) * (1 - ν) - ν ≠ 0) :
    negInversionSymmetry (deckInvolution (ν, (f - 1) / (ν * f))) = (-ν⁻¹, 1 - f) := by
  have s1 : (f - 1) / (ν * f) / ((1 + ν) * ((f - 1) / (ν * f)) - 1) = (f - 1) / (f - 1 - ν) := by
    rw [show (1 + ν) * ((f - 1) / (ν * f)) - 1 = (f - 1 - ν) / (ν * f) by field_simp; ring,
      div_div_div_cancel_right₀ (mul_ne_zero hν hf)]
  have s2 : (f - 1) / (f - 1 - ν) / (1 - ν * ((f - 1) / (f - 1 - ν))) =
      (f - 1) / ((f - 1) * (1 - ν) - ν) := by
    rw [show 1 - ν * ((f - 1) / (f - 1 - ν)) = ((f - 1) * (1 - ν) - ν) / (f - 1 - ν) by field_simp; ring,
      div_div_div_cancel_right₀ h1]
  have s3 : (1 + (-ν)⁻¹) * (-ν * ((f - 1) / ((f - 1) * (1 - ν) - ν))) - 1 =
      ν / ((f - 1) * (1 - ν) - ν) := by
    field_simp; ring
  simp only [negInversionSymmetry, deckInvolution, inversionSymmetry, negationSymmetry, Prod.mk.injEq]
  rw [s1, s2, s3]
  refine ⟨inv_neg, ?_⟩
  field_simp; ring

lemma normalizedTubeChart_verticalDeck_verticalBasePoint (hP : g.CutoffProfileProperties) {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) (ϑ : Circle) :
    g.normalizedTubeChart .verticalDeck ((ϑ : ℂ), verticalBasePoint v) = tubeNearZeroNegOne (expNegHalfDepth g) v ϑ := by
  obtain ⟨hL, hc0, hc1, he0, he1, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  obtain ⟨n1, -⟩ := norm_bounds_of_norm_add_one_eq_two hv
  have hchi : g.params.cutoffNearOne (verticalBasePoint v) = 0 := cutoffNearOne_eq_zero_of_le_norm_sub_one hc0 hc1 (by linarith [half_le_norm_verticalBasePoint_sub_one hv hv1])
  have hvp := add_one_ne_zero_of_norm_add_one_eq_two hv
  have hvm : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have hϑ : (ϑ : ℂ) ≠ 0 := Circle.coe_ne_zero ϑ
  have hϑn := Circle.norm_coe ϑ
  have hx : (expNegHalfDepth g : ℂ) * ϑ ≠ 0 := mul_ne_zero (by exact_mod_cast he0.ne') hϑ
  have hD : 2 - (expNegHalfDepth g : ℂ) * ϑ * (v - 1) ≠ 0 := by
    intro h
    have : ‖(expNegHalfDepth g : ℂ) * ϑ * (v - 1)‖ = 2 := by
      have h' : (expNegHalfDepth g : ℂ) * ϑ * (v - 1) = 2 := by linear_combination -h
      rw [h']; norm_num
    rw [norm_mul, norm_mul, hϑn, Complex.norm_real, Real.norm_of_nonneg he0.le] at this
    nlinarith [norm_nonneg (v - 1)]
  unfold GluingData.normalizedTubeChart
  rw [(fromNormalized_vertical_verticalBasePoint hv hv1 _).1]
  simp only [tubeChart, Function.comp, verticalTubeChart, hchi, deckInvolution, tubeNearZeroNegOne, coordChange, Prod.mk.injEq, ofReal_zero, zero_mul,
    sub_zero, add_zero]
  refine ⟨by ring, ?_⟩
  have key := verticalDeckCoord_div_eq hx hvp hvm hD
  rw [mul_comm (ϑ : ℂ) (expNegHalfDepth g : ℂ)]
  unfold verticalBasePoint
  exact key

lemma normalizedTubeChart_verticalInv_verticalBasePoint (hP : g.CutoffProfileProperties) {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) (ϑ : Circle) :
    g.normalizedTubeChart .verticalInv (-(ϑ : ℂ)⁻¹, verticalBasePoint v) = tubeAtInfinityAdd (expNegHalfDepth g) v ϑ := by
  obtain ⟨hL, hc0, hc1, he0, he1, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  have hchi : g.params.cutoffNearOne (verticalBasePoint v) = 0 := cutoffNearOne_eq_zero_of_le_norm_sub_one hc0 hc1 (by linarith [half_le_norm_verticalBasePoint_sub_one hv hv1])
  have hvm : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have hϑ : (ϑ : ℂ) ≠ 0 := Circle.coe_ne_zero ϑ
  have hϑn := Circle.norm_coe ϑ
  have he : (expNegHalfDepth g : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have hν : -(ϑ : ℂ)⁻¹ * (expNegHalfDepth g : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hϑ)) he
  have hνn : ‖-(ϑ : ℂ)⁻¹ * (expNegHalfDepth g : ℂ)‖ ≤ 1 / 100 := by
    rw [norm_mul, norm_neg, norm_inv, hϑn, Complex.norm_real, Real.norm_of_nonneg he0.le]; linarith
  obtain ⟨h1, h2⟩ := ne_zero_of_norm_small (half_le_norm_verticalBasePoint_sub_one hv hv1) hνn
  have hf := (verticalBasePoint_ne_zero_and_ne_one hv hv1).1
  unfold GluingData.normalizedTubeChart
  rw [(fromNormalized_vertical_verticalBasePoint hv hv1 _).2]
  simp only [tubeChart, Function.comp, verticalTubeChart, hchi, ofReal_zero, zero_mul, sub_zero, add_zero]
  rw [show -2 * (2 * (1 - verticalBasePoint v)) / (-(ϑ : ℂ)⁻¹ * (expNegHalfDepth g : ℂ) * (4 * verticalBasePoint v)) =
    (verticalBasePoint v - 1) / (-(ϑ : ℂ)⁻¹ * (expNegHalfDepth g : ℂ) * verticalBasePoint v) by field_simp; ring, negInversionSymmetry_deckInvolution hν hf h1 h2]
  simp only [tubeAtInfinityAdd, coordChange, Prod.mk.injEq]
  refine ⟨by field_simp, ?_⟩
  rw [show v + (ϑ : ℂ) / (expNegHalfDepth g : ℂ) - 1 - (ϑ : ℂ) / (expNegHalfDepth g : ℂ) = v - 1 by ring]
  unfold verticalBasePoint; field_simp; ring

end MonopoleEquations.VerticalHoleBasePoint
