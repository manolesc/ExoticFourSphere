import MonopoleEquations.RadialAndCylinderGauges.OscillationL2SqDerivatives
open scoped RealInnerProductSpace ContDiff Topology Interval
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CircleOscillationL2
open PlanarFieldEquations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma norm_apply_of_isOrthogonalComplexStructure {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (x : E) : ‖J x‖ = ‖x‖ := by
  have h : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ.2, hJ.1, inner_neg_right, neg_neg]
  have := abs_eq_abs.mpr (Or.inl rfl : ‖J x‖ = ‖J x‖ ∨ _)
  nlinarith [norm_nonneg (J x), norm_nonneg x, sq_nonneg (‖J x‖ - ‖x‖), sq_nonneg (‖J x‖ + ‖x‖)]

lemma circleMean_add_continuousLinearMap (J : E →L[ℝ] E) {a b : ℝ → E} (ha : Continuous a) (hb : Continuous b) :
    intervalMean (fun θ => a θ + J (b θ)) = intervalMean a + J (intervalMean b) := by
  simp only [intervalMean]
  have hJb : IntervalIntegrable (fun θ => J (b θ)) volume 0 (2 * Real.pi) :=
    (J.continuous.comp hb).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ha.intervalIntegrable (μ := volume) _ _) hJb,
    J.intervalIntegral_comp_comm (hb.intervalIntegrable (μ := volume) _ _), smul_add, J.map_smul]

lemma integral_norm_sq_sub_le_integral_inner_on_circle {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (u uθ ut utθ utt g gt : ℝ → E)
    (cu : Continuous u) (cuθ : Continuous uθ) (cut : Continuous ut) (cutθ : Continuous utθ)
    (cutt : Continuous utt) (cg : Continuous g) (cgt : Continuous gt)
    (hu : ∀ θ, HasDerivAt u (uθ θ) θ) (hv : ∀ θ, HasDerivAt ut (utθ θ) θ)
    (pu : u (2 * Real.pi) = u 0) (pv : ut (2 * Real.pi) = ut 0)
    (ha : ∀ θ, ut θ = J (uθ θ) + g θ) (hb : ∀ θ, utt θ = J (utθ θ) + gt θ)
    (hwirt : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖u θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖uθ θ‖ ^ 2)
    {δ B0 B1 : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1) (hg : ∀ θ, ‖g θ‖ ≤ 2 * B0) (hgt : ∀ θ, ‖gt θ‖ ≤ 2 * B1) :
    (4 - 4 * δ) * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖u θ‖ ^ 2) -
        16 * Real.pi * (9 / (4 * δ) * B0 ^ 2 + 1 / (4 * δ) * B1 ^ 2) ≤
      2 * ((∫ θ in (0 : ℝ)..2 * Real.pi, ⟪ut θ, ut θ⟫) + ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u θ, utt θ⟫) := by
  have cJuθ : Continuous fun θ => J (uθ θ) := J.continuous.comp cuθ
  have i1 : ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u θ, utt θ⟫ =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪J (uθ θ), ut θ⟫) + ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u θ, gt θ⟫ := by
    have e1 : ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u θ, utt θ⟫ =
        ∫ θ in (0 : ℝ)..2 * Real.pi, (⟪u θ, J (utθ θ)⟫ + ⟪u θ, gt θ⟫) :=
      intervalIntegral.integral_congr fun θ _ => by simp only [hb θ, inner_add_right]
    have e2 : ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪J (uθ θ), ut θ⟫ =
        -∫ θ in (0 : ℝ)..2 * Real.pi, ⟪uθ θ, J (ut θ)⟫ := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ => by simp only [hJ.2]
    rw [e1, intervalIntegral.integral_add (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)),
      intervalIntegral_inner_clm_deriv_eq_neg J hu hv cuθ cutθ pu pv, e2]
  have i3 : ∫ θ in (0 : ℝ)..2 * Real.pi, ((2 - δ) * ‖uθ θ‖ ^ 2 - δ * ‖u θ‖ ^ 2 -
        9 / (4 * δ) * ‖g θ‖ ^ 2 - 1 / (4 * δ) * ‖gt θ‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, (⟪ut θ, ut θ⟫ + ⟪J (uθ θ), ut θ⟫ + ⟪u θ, gt θ⟫) := by
    refine intervalIntegral.integral_mono_on two_mul_pi_pos.le (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) ?_
    intro θ _
    have := weighted_sq_norm_le_norm_add_sq_add_inner (J (uθ θ)) (g θ) (u θ) (gt θ) δ hδ
    rw [norm_apply_of_isOrthogonalComplexStructure hJ] at this
    rw [ha θ, real_inner_self_eq_norm_sq]
    exact this
  have i4 : ∫ θ in (0 : ℝ)..2 * Real.pi, ((2 - δ) * ‖uθ θ‖ ^ 2 - δ * ‖u θ‖ ^ 2 -
        9 / (4 * δ) * ‖g θ‖ ^ 2 - 1 / (4 * δ) * ‖gt θ‖ ^ 2) =
      (2 - δ) * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖uθ θ‖ ^ 2) - δ * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖u θ‖ ^ 2) -
        9 / (4 * δ) * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖g θ‖ ^ 2) -
        1 / (4 * δ) * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖gt θ‖ ^ 2) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)),
      intervalIntegral.integral_sub (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)),
      intervalIntegral.integral_sub (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have i5 : (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪ut θ, ut θ⟫) + (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪J (uθ θ), ut θ⟫) +
      (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪u θ, gt θ⟫) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (⟪ut θ, ut θ⟫ + ⟪J (uθ θ), ut θ⟫ + ⟪u θ, gt θ⟫) := by
    rw [intervalIntegral.integral_add (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)),
      intervalIntegral.integral_add (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop)) (intervalIntegrable_zero_two_pi_of_continuous (by fun_prop))]
  have hg2 := intervalIntegral_norm_sq_le cg hg
  have hgt2 := intervalIntegral_norm_sq_le cgt hgt
  have c1 : 0 ≤ 9 / (4 * δ) := by positivity
  have c2 : 0 ≤ 1 / (4 * δ) := by positivity
  have w1 := mul_le_mul_of_nonneg_left hwirt (by linarith : (0 : ℝ) ≤ 2 - δ)
  have w2 := mul_le_mul_of_nonneg_left hg2 c1
  have w3 := mul_le_mul_of_nonneg_left hgt2 c2
  rw [i1]
  nlinarith [i3, i4, i5, w1, w2, w3]

end CircleOscillationL2
end MonopoleEquations
