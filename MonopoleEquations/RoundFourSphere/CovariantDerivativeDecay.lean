import MonopoleEquations.RoundFourSphere.ChiralAdjointCodifferential
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryGaugeActionCalculus
variable {r s : ℕ}

theorem isAdjointSection_zero_of_two {v : TwoChartConnection r s} {η η1 : RealFourSpace → InfinitesimalGaugeAlgebra r s} (h : v.IsAdjointSection 2 η η1) :
    v.IsAdjointSection 0 η (fun w => ‖w‖ ^ 2 • η1 w) :=
  ⟨h.contDiff, (contDiff_norm_sq ℝ).smul h.contDiff_atInfinity, fun y hy => by
    rw [h.eq_norm_inv_pow_smul y hy, pow_zero, one_smul, map_smul, norm_quaternionNegInv]⟩

theorem norm_cotangentTensorMap_sq_le {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (x : CotangentTensor W) :
    ‖pullbackTensorMap O κ x‖ ^ 2 ≤ 64 * (‖O‖ * ‖κ‖ * ‖x‖) ^ 2 := by
  have hc : ∀ i, ‖pullbackTensorMap O κ x i‖ ≤ 4 * (‖O‖ * ‖κ‖ * ‖x‖) := by
    intro i
    rw [cotangentTensorMap_apply]
    refine (norm_sum_le _ _).trans ?_
    have hj : ∀ j, ‖O (EuclideanSpace.single i 1) j • κ (x j)‖ ≤ ‖O‖ * ‖κ‖ * ‖x‖ := by
      intro j
      rw [norm_smul]
      have h1 : ‖O (EuclideanSpace.single i 1) j‖ ≤ ‖O‖ := by
        refine (PiLp.norm_apply_le _ j).trans ?_
        refine (O.le_opNorm _).trans ?_
        simp
      have h2 : ‖κ (x j)‖ ≤ ‖κ‖ * ‖x‖ :=
        (κ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ j) (norm_nonneg _))
      calc ‖O (EuclideanSpace.single i 1) j‖ * ‖κ (x j)‖ ≤ ‖O‖ * (‖κ‖ * ‖x‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    calc ∑ j, ‖O (EuclideanSpace.single i 1) j • κ (x j)‖ ≤ ∑ _j : Fin 4, ‖O‖ * ‖κ‖ * ‖x‖ :=
          Finset.sum_le_sum fun j _ => hj j
      _ = _ := by simp
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i, ‖pullbackTensorMap O κ x i‖ ^ 2 ≤ ∑ _i : Fin 4, (4 * (‖O‖ * ‖κ‖ * ‖x‖)) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
    _ = _ := by simp; ring

theorem norm_frameChange_clutchingTransition_le_one {v : TwoChartConnection r s} {y : RealFourSpace} (hy : y ≠ 0) : ‖SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y‖ ≤ 1 := by
  have hq : ‖‖y‖⁻¹ • toQuaternion y‖ = 1 := by
    rw [norm_smul, norm_toQuaternion, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hq' : ‖‖y‖⁻¹ • star (toQuaternion y)‖ = 1 := by
    rw [norm_smul, Quaternion.norm_star, norm_toQuaternion, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have h := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 (star (‖y‖⁻¹ • toQuaternion y)) (star (‖y‖⁻¹ • star (toQuaternion y)))
    (by rw [Quaternion.norm_star, hq]) (by rw [Quaternion.norm_star, hq'])).1
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact (h w).le

theorem one_le_eight_mul_inv_one_add_sq_pow_three {N : ℝ} (h0 : 0 ≤ N) (h1 : N ≤ 1) : 1 ≤ 8 * (1 + N ^ 2)⁻¹ ^ 3 := by
  have hp : (0 : ℝ) < 1 + N ^ 2 := by positivity
  have h2 : 1 + N ^ 2 ≤ 2 := by nlinarith
  have h3 : (1 + N ^ 2) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hp.le h2 3
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

theorem inv_pow_six_le_eight_mul_inv_one_add_sq_pow_three {N : ℝ} (h1 : 1 ≤ N) : (N⁻¹) ^ 6 ≤ 8 * (1 + N ^ 2)⁻¹ ^ 3 := by
  have hN : 0 < N := by linarith
  have hp : (0 : ℝ) < 1 + N ^ 2 := by positivity
  have h2 : 1 + N ^ 2 ≤ 2 * N ^ 2 := by nlinarith
  have h3 : (1 + N ^ 2) ^ 3 ≤ (2 * N ^ 2) ^ 3 := pow_le_pow_left₀ hp.le h2 3
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem exists_norm_covariantDeriv_sq_le [Fact ChiralOperatorConformalCovariance] [Fact CotangentAdjointRepresentationProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {η η2 : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (h : v.IsAdjointSection 0 η η2) (h0 : η2 0 = 0) (hd0 : fderiv ℝ η2 0 = 0) :
    ∃ C, ∀ y, ‖covariantDeriv Frame.flat (adjointConnection v.potential) η y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 3 := by
  have hV := ((Fact.out : CotangentAdjointRepresentationProperties) r s).1
  have hW := (Fact.out : ChiralOperatorConformalCovariance) r s (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (cotangentAdjointRepresentation r s) (fun _ => 0) hV v hv
  have hS1 := hW.2.2.2.2.2.1 η η2 h
  set c1 := covariantDeriv Frame.flat (adjointConnection v.potentialAtInfinity) η2 with hc1
  have hc1s : ContDiff ℝ ∞ c1 := contDiff_covariantDeriv hv.contDiff_potentialAtInfinity h.contDiff_atInfinity
  have hc10 : c1 0 = 0 := by
    refine PiLp.ext fun i => ?_
    simp [hc1, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hd0, h0, adjointConnection]
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    ((hc1s.continuous_fderiv (by simp)).continuousOn)
  have hlip : ∀ w ∈ closedBall (0 : RealFourSpace) 1, ‖c1 w‖ ≤ C1 * ‖w‖ := by
    intro w hw
    have := (convex_closedBall (0 : RealFourSpace) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => differentiableAt_of_contDiff hc1s x) (fun x hx => hC1 x hx) (mem_closedBall_self zero_le_one) hw
    simpa [hc10] using this
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    ((contDiff_covariantDeriv hv.contDiff_potential h.contDiff).continuous.continuousOn)
  refine ⟨8 * M ^ 2 + 512 * C1 ^ 2, fun y => ?_⟩
  have ht : 0 ≤ (1 + ‖y‖ ^ 2)⁻¹ ^ 3 := by positivity
  by_cases hy1 : ‖y‖ ≤ 1
  · have hb : ‖covariantDeriv Frame.flat (adjointConnection v.potential) η y‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM y (mem_closedBall_zero_iff.2 hy1)) 2
    have h8 := one_le_eight_mul_inv_one_add_sq_pow_three (norm_nonneg y) hy1
    nlinarith [sq_nonneg M, sq_nonneg C1]
  · push_neg at hy1
    have hy : y ≠ 0 := by rintro rfl; simp at hy1; linarith
    have hw : quaternionNegInv y ∈ closedBall (0 : RealFourSpace) 1 := by
      rw [mem_closedBall_zero_iff, norm_quaternionNegInv]; exact inv_le_one_of_one_le₀ hy1.le
    rw [hS1.eq_norm_inv_pow_smul y hy, pow_zero, one_smul]
    refine (norm_cotangentTensorMap_sq_le _ _ _).trans ?_
    have hfd : ‖fderiv ℝ quaternionNegInv y‖ ≤ ‖y‖⁻¹ ^ 2 := by
      rw [hW.2.1 y hy, norm_smul, norm_pow, norm_inv, norm_norm]
      exact mul_le_of_le_one_right (by positivity) (norm_frameChange_clutchingTransition_le_one hy)
    have hAd := opNorm_adjointAction_le_one (hv.isClutchingMap.2 y hy)
    have hc := hlip _ hw
    rw [norm_quaternionNegInv] at hc
    have hK0 : 0 ≤ ‖fderiv ℝ quaternionNegInv y‖ * ‖InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y)‖ * ‖c1 (quaternionNegInv y)‖ := by positivity
    have hK : ‖fderiv ℝ quaternionNegInv y‖ * ‖InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y)‖ * ‖c1 (quaternionNegInv y)‖ ≤ ‖y‖⁻¹ ^ 2 * 1 * (C1 * ‖y‖⁻¹) := by
      have hc0 : 0 ≤ C1 * ‖y‖⁻¹ := (norm_nonneg _).trans hc
      exact mul_le_mul (mul_le_mul hfd hAd (norm_nonneg _) (by positivity)) hc (norm_nonneg _)
        (by positivity)
    have hK2 := pow_le_pow_left₀ hK0 hK 2
    have hL := inv_pow_six_le_eight_mul_inv_one_add_sq_pow_three hy1.le
    have e : (‖y‖⁻¹ ^ 2 * 1 * (C1 * ‖y‖⁻¹)) ^ 2 = C1 ^ 2 * ‖y‖⁻¹ ^ 6 := by ring
    rw [e] at hK2
    nlinarith [sq_nonneg M, sq_nonneg C1, mul_le_mul_of_nonneg_left hL (sq_nonneg C1)]

end UnitaryGaugeActionCalculus
end MonopoleEquations
