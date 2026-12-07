import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NegInversionSymmetryInvariance
open MonopoleEquations.BubbleGluing

def potentialDenominator (u : ComplexTwoSpace) : ℂ := 4 * u.1 * (u.2 - 1) * (u.1 * u.2 - 1) * ((1 + u.1) * u.2 - 1)

lemma logVolumeDensity_eq (u : ComplexTwoSpace) : logVolumeDensity u = logSumSqTwoForms u - 2 * logNorm (potentialDenominator u) := rfl

lemma potentialDenominator_ne_zero {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : potentialDenominator u ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have a2 : u.2 - 1 ≠ 0 := sub_ne_zero.mpr h2
  have a3 : u.1 * u.2 - 1 ≠ 0 := sub_ne_zero.mpr h3
  have a4 : (1 + u.1) * u.2 - 1 ≠ 0 := sub_ne_zero.mpr h4
  unfold potentialDenominator
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) h1) a2) a3) a4

lemma logTwoFormCoefficients_three (u : ComplexTwoSpace) : logTwoFormCoefficients u 3 = ((√7 : ℝ) : ℂ) * u.1 * u.2 ^ 2 := by simp [logTwoFormCoefficients]
lemma logTwoFormCoefficients_four (u : ComplexTwoSpace) : logTwoFormCoefficients u 4 = ((1 + u.1) * u.2 - 2) ^ 2 - u.2 ^ 2 := by simp [logTwoFormCoefficients]

lemma sum_norm_sq_logTwoFormCoefficients_pos {u : ComplexTwoSpace} (h1 : u.1 ≠ 0) : 0 < ∑ i, ‖logTwoFormCoefficients u i‖ ^ 2 := by
  apply Finset.sum_pos' (fun i _ => by positivity)
  by_cases h2 : u.2 = 0
  · refine ⟨4, Finset.mem_univ _, ?_⟩
    rw [logTwoFormCoefficients_four, h2]; norm_num
  · refine ⟨3, Finset.mem_univ _, ?_⟩
    rw [logTwoFormCoefficients_three]
    have : ((√7 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; positivity
    have : ((√7 : ℝ) : ℂ) * u.1 * u.2 ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero this h1) (pow_ne_zero 2 h2)
    positivity

lemma sum_norm_sq_eq_of_norm_eq_mul_perm (v w : Fin 5 → ℂ) (c : ℂ) (σ : Equiv.Perm (Fin 5)) (h : ∀ i, ‖v i‖ = ‖c‖ * ‖w (σ i)‖) :
    ∑ i, ‖v i‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  simp_rw [h, mul_pow, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp σ (fun i => ‖w i‖ ^ 2)

lemma logVolumeDensity_add_two_mul_logNorm_eq {u u' : ComplexTwoSpace} (c r J : ℂ) (hc : c ≠ 0) (hu : u ∈ genericLocus) (hu' : u' ∈ genericLocus)
    (hsum : ∑ i, ‖logTwoFormCoefficients u' i‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ‖logTwoFormCoefficients u i‖ ^ 2) (hden : potentialDenominator u' = r * potentialDenominator u)
    (hJ : ‖c‖ * ‖J‖ = ‖r‖) : logVolumeDensity u' + 2 * logNorm J = logVolumeDensity u := by
  have hS := sum_norm_sq_logTwoFormCoefficients_pos hu.1
  have hd := potentialDenominator_ne_zero hu
  have hd' := potentialDenominator_ne_zero hu'
  have hr : r ≠ 0 := by rintro rfl; simp at hden; exact hd' hden
  have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ; exact hr (norm_eq_zero.mp hJ.symm)
  have hlJ : Real.log ‖c‖ + Real.log ‖J‖ = Real.log ‖r‖ := by
    rw [← Real.log_mul (by positivity) (by positivity), hJ]
  simp only [logVolumeDensity_eq, logSumSqTwoForms, logNorm, hsum, hden, norm_mul]
  rw [Real.log_mul (by positivity) hS.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  linarith

lemma complexDerivDet_eq_of_hasDerivAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (hd : DifferentiableAt ℂ Φ z) {a b c d : ℂ}
    (h1 : HasDerivAt (fun t => (Φ (t, z.2)).1) a z.1) (h2 : HasDerivAt (fun t => (Φ (z.1, t)).2) b z.2)
    (h3 : HasDerivAt (fun t => (Φ (z.1, t)).1) c z.2) (h4 : HasDerivAt (fun t => (Φ (t, z.2)).2) d z.1) :
    complexDerivDet Φ z = a * b - c * d := by
  have e1 : HasDerivAt (fun t : ℂ => ((t, z.2) : ComplexTwoSpace)) ((1, 0) : ComplexTwoSpace) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have e2 : HasDerivAt (fun t : ℂ => ((z.1, t) : ComplexTwoSpace)) ((0, 1) : ComplexTwoSpace) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have k1 := hd.hasFDerivAt.comp_hasDerivAt z.1 e1
  have k2 := hd.hasFDerivAt.comp_hasDerivAt z.2 e2
  have f1 := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z.1 k1
  have f2 := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z.2 k2
  have f3 := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z.2 k2
  have f4 := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z.1 k1
  have u1 := h1.unique f1
  have u2 := h2.unique f2
  have u3 := h3.unique f3
  have u4 := h4.unique f4
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at u1 u2 u3 u4
  unfold complexDerivDet
  rw [← u1, ← u2, ← u3, ← u4]

end MonopoleEquations.NegInversionSymmetryInvariance
