import MonopoleEquations.ExponentialDecay.VerticalSegmentIntegral
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace VerticalSegmentIntegral
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma intervalIntegrable_zero_pi_of_continuous {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 Real.pi :=
  hg.intervalIntegrable _ _

lemma norm_apply_of_isOrthogonalComplexStructure {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (v : E) : ‖J v‖ = ‖v‖ := by
  have h : ⟪J v, J v⟫ = ⟪v, v⟫ := by rw [hJ.2, hJ.1, inner_neg_right, neg_neg]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma le_integral_inner_twist_of_isCompatibleTwist {J Y n : E →L[ℝ] E} (hT : IsCompatibleTwist J Y n) (hnJ : ∀ v, n (J v) = J (n v))
    {u u' h h' g r rs : ℝ → E}
    (cu : Continuous u) (cu' : Continuous u') (ch : Continuous h) (ch' : Continuous h')
    (cr : Continuous r) (crs : Continuous rs)
    (du : ∀ θ, HasDerivAt u (u' θ) θ) (dh' : ∀ θ, HasDerivAt h (h' θ) θ)
    (pu : u 0 = n (u Real.pi)) (ph : h 0 = n (h Real.pi))
    (hg : ∀ θ, g θ = u' θ - Y (u θ)) (hh : ∀ θ, h θ = J (g θ) + r θ) :
    4 * (∫ θ in (0 : ℝ)..Real.pi, ‖g θ‖ ^ 2) -
        6 * √(∫ θ in (0 : ℝ)..Real.pi, ‖g θ‖ ^ 2) * √(∫ θ in (0 : ℝ)..Real.pi, ‖r θ‖ ^ 2) -
        2 * √(∫ θ in (0 : ℝ)..Real.pi, ‖u θ‖ ^ 2) * √(∫ θ in (0 : ℝ)..Real.pi, ‖rs θ‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, 2 * (⟪u θ, J (h' θ - Y (h θ)) + rs θ⟫ + ⟪h θ, h θ⟫) := by
  have cg : Continuous g := by
    have : g = fun θ => u' θ - Y (u θ) := funext hg
    rw [this]; fun_prop
  have hJu : ∀ θ, HasDerivAt (fun θ => J (u θ)) (J (u' θ)) θ :=
    fun θ => J.hasFDerivAt.comp_hasDerivAt θ (du θ)
  have hφ : ∀ θ, HasDerivAt (fun θ => ⟪J (u θ), h θ⟫) (⟪J (u θ), h' θ⟫ + ⟪J (u' θ), h θ⟫) θ :=
    fun θ => HasDerivAt.inner ℝ (hJu θ) (dh' θ)
  have hP : ∫ θ in (0 : ℝ)..Real.pi, (⟪J (u θ), h' θ⟫ + ⟪J (u' θ), h θ⟫) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hφ θ)
      (intervalIntegrable_zero_pi_of_continuous (by fun_prop))]
    rw [pu, ph, ← hnJ, hT.inner_twist_twist, sub_self]
  have pt : ∀ θ, 2 * (⟪u θ, J (h' θ - Y (h θ)) + rs θ⟫ + ⟪h θ, h θ⟫) =
      4 * ‖g θ‖ ^ 2 + 6 * ⟪J (g θ), r θ⟫ + 2 * ‖r θ‖ ^ 2 + 2 * ⟪u θ, rs θ⟫ -
        2 * (⟪J (u θ), h' θ⟫ + ⟪J (u' θ), h θ⟫) := by
    intro θ
    have e1 : ⟪u θ, J (h' θ - Y (h θ)) + rs θ⟫ =
        ⟪u θ, J (h' θ)⟫ - ⟪u θ, J (Y (h θ))⟫ + ⟪u θ, rs θ⟫ := by
      rw [map_sub, inner_add_right, inner_sub_right]
    have e2 := hT.isOrthogonalComplexStructure.2 (u θ) (h' θ)
    have e3a := hT.isOrthogonalComplexStructure.2 (u θ) (Y (h θ))
    have e3b := hT.inner_skew (J (u θ)) (h θ)
    have e3c := hT.complexStructure_comm (u θ)
    have e4 : ⟪J (u' θ), h θ⟫ = ⟪J (g θ), h θ⟫ + ⟪J (Y (u θ)), h θ⟫ := by
      rw [← inner_add_left, ← map_add, hg θ, sub_add_cancel]
    have e5 : ⟪h θ, h θ⟫ = ‖g θ‖ ^ 2 + 2 * ⟪J (g θ), r θ⟫ + ‖r θ‖ ^ 2 := by
      rw [hh θ, real_inner_self_eq_norm_sq, norm_add_sq_real, norm_apply_of_isOrthogonalComplexStructure hT.isOrthogonalComplexStructure]
    have e6 : ⟪J (g θ), h θ⟫ = ‖g θ‖ ^ 2 + ⟪J (g θ), r θ⟫ := by
      rw [hh θ, inner_add_right, real_inner_self_eq_norm_sq, norm_apply_of_isOrthogonalComplexStructure hT.isOrthogonalComplexStructure]
    rw [e3c] at e4
    linarith
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, 2 * (⟪u θ, J (h' θ - Y (h θ)) + rs θ⟫ + ⟪h θ, h θ⟫)) =
      4 * (∫ θ in (0 : ℝ)..Real.pi, ‖g θ‖ ^ 2) + 6 * (∫ θ in (0 : ℝ)..Real.pi, ⟪J (g θ), r θ⟫) +
        2 * (∫ θ in (0 : ℝ)..Real.pi, ‖r θ‖ ^ 2) + 2 * (∫ θ in (0 : ℝ)..Real.pi, ⟪u θ, rs θ⟫) -
        2 * (∫ θ in (0 : ℝ)..Real.pi, (⟪J (u θ), h' θ⟫ + ⟪J (u' θ), h θ⟫)) := by
    rw [show (fun θ => 2 * (⟪u θ, J (h' θ - Y (h θ)) + rs θ⟫ + ⟪h θ, h θ⟫)) = fun θ =>
      4 * ‖g θ‖ ^ 2 + 6 * ⟪J (g θ), r θ⟫ + 2 * ‖r θ‖ ^ 2 + 2 * ⟪u θ, rs θ⟫ -
        2 * (⟪J (u θ), h' θ⟫ + ⟪J (u' θ), h θ⟫) from funext pt]
    rw [intervalIntegral.integral_sub (intervalIntegrable_zero_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_pi_of_continuous (by fun_prop)),
      intervalIntegral.integral_add (intervalIntegrable_zero_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_pi_of_continuous (by fun_prop)),
      intervalIntegral.integral_add (intervalIntegrable_zero_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_pi_of_continuous (by fun_prop)),
      intervalIntegral.integral_add (intervalIntegrable_zero_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_pi_of_continuous (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hsplit, hP]
  have c1 := integral_inner_le_sqrt_mul_sqrt (u := fun θ => J (g θ)) (v := r) (by fun_prop) cr
  have c2 := integral_inner_le_sqrt_mul_sqrt (u := u) (v := rs) cu crs
  have hJg : (∫ θ in (0 : ℝ)..Real.pi, ‖J (g θ)‖ ^ 2) = ∫ θ in (0 : ℝ)..Real.pi, ‖g θ‖ ^ 2 := by
    congr 1; funext θ; rw [norm_apply_of_isOrthogonalComplexStructure hT.isOrthogonalComplexStructure]
  rw [hJg] at c1
  have hR : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, ‖r θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => by positivity
  have a1 := neg_abs_le (∫ θ in (0 : ℝ)..Real.pi, ⟪J (g θ), r θ⟫)
  have a2 := neg_abs_le (∫ θ in (0 : ℝ)..Real.pi, ⟪u θ, rs θ⟫)
  nlinarith
end

end VerticalSegmentIntegral
end MonopoleEquations
