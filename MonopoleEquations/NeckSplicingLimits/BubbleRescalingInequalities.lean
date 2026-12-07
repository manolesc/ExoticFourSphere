import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaling

theorem sq_le_mul_of_forall_quadratic_nonneg {A B C : ℝ} (_hA : 0 ≤ A) (hC : 0 ≤ C) (h : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C) :
    B ^ 2 ≤ A * C := by
  rcases hC.lt_or_eq with hC | hC
  · have := h (B / C)
    have e : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hC] at this
    linarith
  · subst hC
    by_cases hB : B = 0
    · simp [hB]
    · have := h ((A + 1) / (2 * B))
      have e : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp; ring
      rw [e] at this; norm_num at this

theorem sq_integral_mul_weight_le {α : Type} [MeasurableSpace α] (μ : Measure α) (f g w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf : Integrable (fun x => f x ^ 2 * w x) μ) (hg : Integrable (fun x => g x ^ 2 * w x) μ)
    (hfg : Integrable (fun x => f x * g x * w x) μ) :
    (∫ x, f x * g x * w x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 * w x ∂μ) * ∫ x, g x ^ 2 * w x ∂μ := by
  apply sq_le_mul_of_forall_quadratic_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw x))
    (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw x))
  intro t
  have key : ∫ x, (f x - t * g x) ^ 2 * w x ∂μ =
      (∫ x, f x ^ 2 * w x ∂μ) - 2 * t * (∫ x, f x * g x * w x ∂μ) + t ^ 2 * ∫ x, g x ^ 2 * w x ∂μ := by
    have e : (fun x => (f x - t * g x) ^ 2 * w x) =
        fun x => f x ^ 2 * w x - (2 * t) * (f x * g x * w x) + t ^ 2 * (g x ^ 2 * w x) := by
      funext x; ring
    rw [e, integral_add, integral_sub, integral_const_mul, integral_const_mul]
    · exact hf
    · exact hfg.const_mul _
    · exact hf.sub (hfg.const_mul _)
    · exact hg.const_mul _
  rw [← key]
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw x)

theorem sq_le_mul_of_pow_four_le {X K Y : ℝ} (_hX : 0 ≤ X) (hK : 0 ≤ K) (hY : 0 ≤ Y) (h : X ^ 4 ≤ K ^ 2 * Y ^ 2) :
    X ^ 2 ≤ K * Y := by
  have h' : (X ^ 2) ^ 2 ≤ (K * Y) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (sq_nonneg X) (mul_nonneg hK hY) two_ne_zero).1 h'

theorem integral_comp_affineRescale (F : RealFourSpace → ℝ) (z : RealFourSpace) {lam : ℝ} (hlam : lam ≠ 0) {L : RealFourSpace →L[ℝ] RealFourSpace}
    (hL : L.IsInvertible) :
    ∫ y, F (affineRescale z lam L y) = |L.det|⁻¹ * |lam ^ 4|⁻¹ * ∫ x, F x := by
  obtain ⟨Le, rfl⟩ := hL
  have hdet : LinearMap.det (Le : RealFourSpace →L[ℝ] RealFourSpace).toLinearMap ≠ 0 := by
    have := Le.toLinearEquiv.isUnit_det'
    exact this.ne_zero
  set G : RealFourSpace → ℝ := fun x => F (z + lam • x) with hG
  have h1 : ∫ y, F (affineRescale z lam Le y) = ∫ x, G x ∂(Measure.map Le.toHomeomorph.toMeasurableEquiv volume) := by
    rw [integral_map_equiv]; rfl
  have h2 : Measure.map (Le.toHomeomorph.toMeasurableEquiv : RealFourSpace → RealFourSpace) volume =
      ENNReal.ofReal |(LinearMap.det (Le : RealFourSpace →L[ℝ] RealFourSpace).toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  rw [h1, h2, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hG,
    Measure.integral_comp_smul volume (fun x => F (z + x)) lam, finrank_euclideanSpace_fin,
    integral_add_left_eq_self (μ := volume) F z]
  simp only [smul_eq_mul, ContinuousLinearMap.det, abs_inv]
  ring

end BubbleRescaling
end MonopoleEquations
