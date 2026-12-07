import MonopoleEquations.RadialAndCylinderGauges.LeftHalfPlaneCoordinates
open scoped RealInnerProductSpace ContDiff Topology Interval
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CircleOscillationL2

lemma two_mul_pi_pos : 0 < 2 * Real.pi := by positivity

lemma intervalIntegrable_zero_two_pi_of_continuous {φ : ℝ → ℝ} (h : Continuous φ) : IntervalIntegrable φ volume 0 (2 * Real.pi) :=
  h.intervalIntegrable _ _

lemma three_mul_mul_le_weighted_sq_add_sq (a b δ : ℝ) (hδ : 0 < δ) : 3 * (a * b) ≤ δ * a ^ 2 + 9 / (4 * δ) * b ^ 2 := by
  have e : δ * a ^ 2 + 9 / (4 * δ) * b ^ 2 - 3 * (a * b) = (2 * δ * a - 3 * b) ^ 2 / (4 * δ) := by
    field_simp; ring
  have : 0 ≤ (2 * δ * a - 3 * b) ^ 2 / (4 * δ) := by positivity
  linarith

lemma mul_le_weighted_sq_add_sq (a b δ : ℝ) (hδ : 0 < δ) : a * b ≤ δ * a ^ 2 + 1 / (4 * δ) * b ^ 2 := by
  have e : δ * a ^ 2 + 1 / (4 * δ) * b ^ 2 - a * b = (2 * δ * a - b) ^ 2 / (4 * δ) := by
    field_simp; ring
  have : 0 ≤ (2 * δ * a - b) ^ 2 / (4 * δ) := by positivity
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def intervalMean (u : ℝ → E) : E := (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, u θ

lemma intervalIntegral_eq_two_pi_smul_circleMean (u : ℝ → E) : ∫ θ in (0 : ℝ)..2 * Real.pi, u θ = (2 * Real.pi) • intervalMean u := by
  rw [intervalMean, smul_smul, mul_inv_cancel₀ two_mul_pi_pos.ne', one_smul]

lemma intervalIntegral_inner_left {u : ℝ → E} (hu : Continuous u) (c : E) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪c, u θ⟫ = ⟪c, ∫ θ in (0 : ℝ)..2 * Real.pi, u θ⟫ := by
  have := (innerSL ℝ c).intervalIntegral_comp_comm (μ := volume) (hu.intervalIntegrable 0 (2 * Real.pi))
  simpa using this

lemma intervalIntegral_inner_sub_circleMean {u v : ℝ → E} (hu : Continuous u) (hv : Continuous v) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u θ - intervalMean u, v θ - intervalMean v⟫ =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u θ, v θ⟫) - 2 * Real.pi * ⟪intervalMean u, intervalMean v⟫ := by
  have e : ∀ θ, ⟪u θ - intervalMean u, v θ - intervalMean v⟫ =
      ⟪u θ, v θ⟫ - ⟪intervalMean v, u θ⟫ - ⟪intervalMean u, v θ⟫ + ⟪intervalMean u, intervalMean v⟫ := by
    intro θ
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (intervalMean v) (u θ)]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)),
    intervalIntegral.integral_sub (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)),
    intervalIntegral.integral_sub (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)),
    intervalIntegral_inner_left hu, intervalIntegral_inner_left hv, intervalIntegral.integral_const, intervalIntegral_eq_two_pi_smul_circleMean u, intervalIntegral_eq_two_pi_smul_circleMean v,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm (intervalMean u) (intervalMean v)]
  simp only [sub_zero, smul_eq_mul]
  ring

lemma intervalIntegral_inner_clm_deriv_eq_neg (J : E →L[ℝ] E) {u v u' v' : ℝ → E} (hu : ∀ θ, HasDerivAt u (u' θ) θ)
    (hv : ∀ θ, HasDerivAt v (v' θ) θ) (hu' : Continuous u') (hv' : Continuous v')
    (pu : u (2 * Real.pi) = u 0) (pv : v (2 * Real.pi) = v 0) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u θ, J (v' θ)⟫ = -∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u' θ, J (v θ)⟫ := by
  have cu : Continuous u := continuous_iff_continuousAt.2 fun θ => (hu θ).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.2 fun θ => (hv θ).continuousAt
  have hd : ∀ θ, HasDerivAt (fun x => ⟪u x, J (v x)⟫) (⟪u θ, J (v' θ)⟫ + ⟪u' θ, J (v θ)⟫) θ :=
    fun θ => (hu θ).inner ℝ (J.hasFDerivAt.comp_hasDerivAt θ (hv θ))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop))
  rw [intervalIntegral.integral_add (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)), pu, pv, sub_self] at this
  linarith

lemma intervalIntegral_deriv_eq_zero_of_periodic {u u' : ℝ → E} (hu : ∀ θ, HasDerivAt u (u' θ) θ) (hu' : Continuous u')
    (pu : u (2 * Real.pi) = u 0) : ∫ θ in (0 : ℝ)..2 * Real.pi, u' θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hu θ) (hu'.intervalIntegrable _ _), pu,
    sub_self]

lemma circleMean_deriv_eq_zero_of_periodic {u u' : ℝ → E} (hu : ∀ θ, HasDerivAt u (u' θ) θ) (hu' : Continuous u')
    (pu : u (2 * Real.pi) = u 0) : intervalMean u' = 0 := by
  rw [intervalMean, intervalIntegral_deriv_eq_zero_of_periodic hu hu' pu, smul_zero]

lemma norm_circleMean_le {u : ℝ → E} {B : ℝ} (h : ∀ θ, ‖u θ‖ ≤ B) : ‖intervalMean u‖ ≤ B := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (f := u)
    (C := B) (fun θ _ => h θ)
  rw [sub_zero, abs_of_pos two_mul_pi_pos] at this
  rw [intervalMean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 two_mul_pi_pos)]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi, u θ‖ ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = B := by field_simp

lemma intervalIntegral_norm_sq_le {u : ℝ → E} {B : ℝ} (hu : Continuous u) (h : ∀ θ, ‖u θ‖ ≤ B) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖u θ‖ ^ 2 ≤ 2 * Real.pi * B ^ 2 := by
  have := intervalIntegral.integral_mono_on two_mul_pi_pos.le (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous continuous_const)
    (fun θ _ => pow_le_pow_left₀ (norm_nonneg (u θ)) (h θ) 2)
  simpa using this

lemma weighted_sq_norm_le_norm_add_sq_add_inner (X g u gt : E) (δ : ℝ) (hδ : 0 < δ) :
    (2 - δ) * ‖X‖ ^ 2 - δ * ‖u‖ ^ 2 - 9 / (4 * δ) * ‖g‖ ^ 2 - 1 / (4 * δ) * ‖gt‖ ^ 2 ≤
      ‖X + g‖ ^ 2 + ⟪X, X + g⟫ + ⟪u, gt⟫ := by
  have h1 := three_mul_mul_le_weighted_sq_add_sq ‖X‖ ‖g‖ δ hδ
  have h2 := mul_le_weighted_sq_add_sq ‖u‖ ‖gt‖ δ hδ
  have h3 : -(‖X‖ * ‖g‖) ≤ ⟪X, g⟫ := by
    have := abs_real_inner_le_norm X g; linarith [neg_abs_le ⟪X, g⟫]
  have h4 : -(‖u‖ * ‖gt‖) ≤ ⟪u, gt⟫ := by
    have := abs_real_inner_le_norm u gt; linarith [neg_abs_le ⟪u, gt⟫]
  rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖g‖]

end CircleOscillationL2
end MonopoleEquations
