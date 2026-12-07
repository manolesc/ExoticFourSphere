import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped RealInnerProductSpace
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleFixedVectorEstimate

theorem sq_integral_le_pi_mul_integral_sq (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0 : ℝ)..Real.pi, f x) ^ 2 ≤ Real.pi * ∫ x in (0 : ℝ)..Real.pi, f x ^ 2 := by
  set I := ∫ x in (0 : ℝ)..Real.pi, f x
  set J := ∫ x in (0 : ℝ)..Real.pi, f x ^ 2
  set c := I / Real.pi
  have hpi := Real.pi_pos
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, (f x - c) ^ 2 :=
    intervalIntegral.integral_nonneg hpi.le (fun x _ => sq_nonneg _)
  have e : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - (2 * c) * f x) + c ^ 2 := by
    funext x; ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h0
  · have h1 : Real.pi * (J - 2 * c * I + (Real.pi - 0) * c ^ 2) = Real.pi * J - I ^ 2 := by
      simp only [c]; field_simp; ring
    nlinarith [mul_nonneg hpi.le h0]
  · exact ((hf.pow 2)).intervalIntegrable _ _
  · exact (continuous_const.mul hf).intervalIntegrable _ _
  · exact ((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_fixed_norm_sub_le (R : W →L[ℝ] W)
    (hR : ∀ w, (∀ p, R p = p → ⟪p, w⟫ = 0) → ‖w‖ ≤ ‖R w - w‖) (x : W) :
    ∃ p, R p = p ∧ ‖x - p‖ ≤ ‖R x - x‖ := by
  let K : Submodule ℝ W := LinearMap.ker ((R - 1 : W →L[ℝ] W) : W →ₗ[ℝ] W)
  have hK : ∀ p, p ∈ K ↔ R p = p := by
    intro p; simp [K, sub_eq_zero]
  obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  have hRy : R y = y := (hK y).1 hy
  refine ⟨y, hRy, ?_⟩
  have hz' : ∀ p, R p = p → ⟪p, z⟫ = 0 := fun p hp =>
    (Submodule.mem_orthogonal K z).1 hz p ((hK p).2 hp)
  have := hR z hz'
  have e : R (y + z) - (y + z) = R z - z := by rw [map_add, hRy]; abel
  rw [e, add_sub_cancel_left]; exact this

theorem norm_sub_le_integral_norm_deriv (v : ℝ → W) (hv : ContDiff ℝ 1 v) {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ Real.pi) :
    ‖v θ - v 0‖ ≤ ∫ x in (0 : ℝ)..Real.pi, ‖deriv v x‖ := by
  have hd : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ v := hv.differentiable (by norm_num)
  rw [← intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x) (hd.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm h0).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl h0 hθ
    (Filter.Eventually.of_forall fun x => norm_nonneg _) (hd.norm.intervalIntegrable _ _)

end CircleFixedVectorEstimate
open CircleFixedVectorEstimate

theorem halfCircleInnerProductBound_holds : HalfCircleInnerProductBound := by
  intro W _ _ _ R hRn hR v w hv hw hvR hpw
  set A := ∫ x in (0 : ℝ)..Real.pi, ‖deriv v x‖
  set B := ∫ x in (0 : ℝ)..Real.pi, ‖w x‖
  have hpi := Real.pi_pos
  have hvc : Continuous v := hv.continuous
  have hd : Continuous (deriv v) := hv.continuous_deriv le_rfl
  obtain ⟨p, hp, hvp⟩ := exists_fixed_norm_sub_le R hR (v 0)
  have hA0 : ‖v 0 - p‖ ≤ A := by
    refine hvp.trans ?_
    have e : R (v 0) - v 0 = R (v 0 - v Real.pi) := by
      rw [map_sub]; conv_rhs => rw [← hvR]
    rw [e, hRn, norm_sub_rev]
    exact norm_sub_le_integral_norm_deriv v hv hpi.le le_rfl
  have hbd : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖v θ - p‖ ≤ 2 * A := by
    intro θ hθ
    have h1 := norm_sub_le_integral_norm_deriv v hv hθ.1 hθ.2
    calc ‖v θ - p‖ = ‖(v θ - v 0) + (v 0 - p)‖ := by congr 1; abel
      _ ≤ ‖v θ - v 0‖ + ‖v 0 - p‖ := norm_add_le _ _
      _ ≤ 2 * A := by linarith
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, ⟪v θ, w θ⟫ = ∫ θ in (0 : ℝ)..Real.pi, ⟪v θ - p, w θ⟫ := by
    have e : (fun θ => ⟪v θ, w θ⟫) = fun θ => ⟪v θ - p, w θ⟫ + ⟪p, w θ⟫ := by
      funext θ; rw [inner_sub_left]; ring
    rw [e, intervalIntegral.integral_add, hpw p hp, add_zero]
    · exact ((hvc.sub continuous_const).inner hw).intervalIntegrable _ _
    · exact (continuous_const.inner hw).intervalIntegrable _ _
  have habs : |∫ θ in (0 : ℝ)..Real.pi, ⟪v θ, w θ⟫| ≤ 2 * A * B := by
    rw [hsplit]
    refine (intervalIntegral.abs_integral_le_integral_abs hpi.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hpi.le
      ((((hvc.sub continuous_const).inner hw).abs).intervalIntegrable _ _)
      ((continuous_const.mul hw.norm).intervalIntegrable _ _) ?_
    intro θ hθ
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hbd θ hθ) (norm_nonneg _)
  have hA := sq_integral_le_pi_mul_integral_sq (fun x => ‖deriv v x‖) hd.norm
  have hB := sq_integral_le_pi_mul_integral_sq (fun x => ‖w x‖) hw.norm
  have hA0' : 0 ≤ A := intervalIntegral.integral_nonneg hpi.le (fun x _ => norm_nonneg _)
  have hB0' : 0 ≤ B := intervalIntegral.integral_nonneg hpi.le (fun x _ => norm_nonneg _)
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  set S := ∫ θ in (0 : ℝ)..Real.pi, ‖deriv v θ‖ ^ 2
  set T := ∫ θ in (0 : ℝ)..Real.pi, ‖w θ‖ ^ 2
  have hS : 0 ≤ S := intervalIntegral.integral_nonneg hpi.le (fun x _ => sq_nonneg _)
  have hT : 0 ≤ T := intervalIntegral.integral_nonneg hpi.le (fun x _ => sq_nonneg _)
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, ⟪v θ, w θ⟫) ^ 2 ≤ (2 * A * B) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h2 : (2 * A * B) ^ 2 ≤ 4 * (Real.pi * S) * (Real.pi * T) := by
    have : (2 * A * B) ^ 2 = 4 * A ^ 2 * B ^ 2 := by ring
    rw [this]
    have := mul_le_mul hA hB (sq_nonneg _) (by positivity)
    nlinarith
  have h3 : 4 * (Real.pi * S) * (Real.pi * T) ≤ 40 * S * T := by
    have hST : 0 ≤ S * T := mul_nonneg hS hT
    have : Real.pi ^ 2 ≤ 10 := by nlinarith
    nlinarith
  linarith

instance instFactHalfCircleInnerProductBound : Fact HalfCircleInnerProductBound := ⟨halfCircleInnerProductBound_holds⟩

end MonopoleEquations
