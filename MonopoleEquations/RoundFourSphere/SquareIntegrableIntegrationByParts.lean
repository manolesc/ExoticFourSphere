import MonopoleEquations.RoundFourSphere.DecayIntegrability
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointL2Kernel

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem continuous_firstOrderOperator {Γ : Connection W} (cΓ : Continuous Γ) (γ : Fin 4 → (W →L[ℝ] W')) {χ : RealFourSpace → W}
    (hχ : ContDiff ℝ ∞ χ) : Continuous (covariantFirstOrderOperator Frame.flat Γ γ χ) := by
  have h1 : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have : covariantFirstOrderOperator Frame.flat Γ γ χ = fun x => ∑ i, γ i (fderiv ℝ χ x (EuclideanSpace.single i 1) + Γ x i (χ x)) := rfl
  rw [this]
  refine continuous_finset_sum _ fun i _ => (γ i).continuous.comp ?_
  exact (h1.clm_apply continuous_const).add (((continuous_apply i).comp cΓ).clm_apply hχ.continuous)

theorem integral_inner_firstOrderOperator_eq_zero_of_sq_integrable [Fact FirstOrderOperatorIdentities] [Fact LocalDivergenceTheorem] {Γ : Connection W} {Γ' : Connection W'} {γ γs}
    (hΓ : Γ.IsMetricOn univ) (hΓ' : Γ'.IsMetricOn univ) (hD : HasParallelAnticommutingSymbol Frame.flat univ Γ Γ' γ γs)
    {χ : RealFourSpace → W} {ψ : RealFourSpace → W'} (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ y, covariantFirstOrderOperator Frame.flat Γ' γs ψ y = 0)
    (iχ : Integrable fun y => ‖χ y‖ ^ 2) (iψ : Integrable fun y => ‖ψ y‖ ^ 2)
    (iD : Integrable fun y => ‖covariantFirstOrderOperator Frame.flat Γ γ χ y‖ ^ 2) :
    ∫ y, ⟪covariantFirstOrderOperator Frame.flat Γ γ χ y, ψ y⟫ = 0 := by
  have cΓ : Continuous Γ := (contDiffOn_univ.1 hΓ.contDiffOn).continuous
  have cD := continuous_firstOrderOperator cΓ γ hχ
  let b : ContDiffBump (0 : RealFourSpace) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb1 : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨Cb, hCb⟩ := (b.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hb1.continuous_fderiv (by simp))
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  set β : ℕ → RealFourSpace → ℝ := fun n y => b (c n • y) with hβ
  have hβs : ∀ n, ContDiff ℝ ∞ (β n) := fun n => hb1.comp (contDiff_id.const_smul (c n))
  have hβc : ∀ n, HasCompactSupport (β n) := fun n =>
    b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (c n) (hc0 n).ne')
  have hβd : ∀ n y, HasFDerivAt (β n)
      ((fderiv ℝ b (c n • y)).comp (c n • ContinuousLinearMap.id ℝ RealFourSpace)) y := fun n y =>
    (hb1.differentiable (by simp) (c n • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul (c n))
  have hβb : ∀ n y i, |fderiv ℝ (β n) y (EuclideanSpace.single i 1)| ≤ Cb * c n := by
    intro n y i
    have hG : ‖(c n • ContinuousLinearMap.id ℝ RealFourSpace) (EuclideanSpace.single i 1)‖ ≤ c n := by
      rw [show (c n • ContinuousLinearMap.id ℝ RealFourSpace) (EuclideanSpace.single i 1) =
        c n • EuclideanSpace.single i (1 : ℝ) from rfl, norm_smul, EuclideanSpace.norm_single, norm_one,
        mul_one, Real.norm_of_nonneg (hc0 n).le]
    rw [(hβd n y).fderiv, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    exact ((fderiv ℝ b (c n • y)).le_opNorm _).trans
      (mul_le_mul (hCb _) hG (norm_nonneg _) ((norm_nonneg _).trans (hCb 0)))
  have hβ1 : ∀ n y, |β n y| ≤ 1 := fun n y => by
    rw [abs_of_nonneg b.nonneg]; exact b.le_one
  have int1 : ∀ n, Integrable fun y => β n y * ⟪covariantFirstOrderOperator Frame.flat Γ γ χ y, ψ y⟫ := fun n =>
    integrable_mul_inner (hβs n).continuous.aestronglyMeasurable (hβ1 n) cD.aestronglyMeasurable
      hψ.continuous.aestronglyMeasurable iD iψ
  have cdβ : ∀ n (i : Fin 4), Continuous fun y => fderiv ℝ (β n) y (EuclideanSpace.single i 1) :=
    fun n i => ((hβs n).continuous_fderiv (by simp)).clm_apply continuous_const
  have iγ : ∀ i, Integrable fun y => ‖γ i (χ y)‖ ^ 2 := fun i => integrable_norm_sq_clm_apply (γ i) hχ.continuous iχ
  have int2i : ∀ n i, Integrable fun y =>
      fderiv ℝ (β n) y (EuclideanSpace.single i 1) * ⟪γ i (χ y), ψ y⟫ := fun n i =>
    integrable_mul_inner (cdβ n i).aestronglyMeasurable (hβb n · i)
      ((γ i).continuous.comp hχ.continuous).aestronglyMeasurable hψ.continuous.aestronglyMeasurable (iγ i) iψ
  have key : ∀ n, ∫ y, β n y * ⟪covariantFirstOrderOperator Frame.flat Γ γ χ y, ψ y⟫ =
      -∑ i, ∫ y, fderiv ℝ (β n) y (EuclideanSpace.single i 1) * ⟪γ i (χ y), ψ y⟫ := by
    intro n
    have hg := integral_inner_firstOrderOperator_add_eq_zero hΓ hΓ' hD (u := fun y => β n y • χ y) ((hβs n).smul hχ)
      (hβc n).smul_right hψ
    simp only [hψ0, inner_zero_right, add_zero] at hg
    rw [eq_neg_iff_add_eq_zero, ← integral_finset_sum _ fun i _ => int2i n i,
      ← integral_add (int1 n) (integrable_finset_sum _ fun i _ => int2i n i), ← hg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [firstOrderOperator_fun_smul Γ γ ((hβs n).differentiable (by simp) y) (hχ.differentiable (by simp) y)]
    simp [inner_add_left, sum_inner, real_inner_smul_left]
  set K : ℝ := ∑ i : Fin 4, Cb * ∫ y, (‖γ i (χ y)‖ ^ 2 + ‖ψ y‖ ^ 2) with hK
  have hbd : ∀ n, ‖∫ y, β n y * ⟪covariantFirstOrderOperator Frame.flat Γ γ χ y, ψ y⟫‖ ≤ c n * K := by
    intro n
    rw [key, norm_neg, hK, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_integral_mul_inner_le (hβb n · i) (iγ i) iψ).trans (le_of_eq ?_)
    ring
  have hzero : Tendsto (fun n => ∫ y, β n y * ⟪covariantFirstOrderOperator Frame.flat Γ γ χ y, ψ y⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm hbd ?_
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).mul_const K
    simpa [hc, one_div] using h
  have hlim : Tendsto (fun n => ∫ y, β n y * ⟪covariantFirstOrderOperator Frame.flat Γ γ χ y, ψ y⟫) atTop
      (𝓝 (∫ y, ⟪covariantFirstOrderOperator Frame.flat Γ γ χ y, ψ y⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖⟪covariantFirstOrderOperator Frame.flat Γ γ χ y, ψ y⟫‖)
      (fun n => (int1 n).aestronglyMeasurable)
      (integrable_inner cD.aestronglyMeasurable hψ.continuous.aestronglyMeasurable iD iψ).norm
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hβ1 n y)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with n hn
      have h1 : β n y = 1 := by
        refine b.one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hc0 n).le, hc,
          inv_mul_le_iff₀ (by positivity)]
        have : (⌈‖y‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
        have := Nat.le_ceil ‖y‖
        show ‖y‖ ≤ ((n : ℝ) + 1) * 1
        linarith
      rw [h1, one_mul]
  exact tendsto_nhds_unique hlim hzero

end ChiralAdjointL2Kernel
end MonopoleEquations
