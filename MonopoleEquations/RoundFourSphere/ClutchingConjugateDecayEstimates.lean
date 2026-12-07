import MonopoleEquations.RoundFourSphere.ClutchingConjugate
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingConjugateDecay
variable {r s : ℕ}

theorem norm_cotangentTensorMap_id_apply_le_sum (O : RealFourSpace →L[ℝ] RealFourSpace) (X : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (i : Fin 4) :
    ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X i‖ ≤ ‖O‖ * ∑ j, ‖X j‖ := by
  rw [cotangentTensorMap_id_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖matrixEntry O j i‖ = ‖(O (EuclideanSpace.single i 1)) j‖ := rfl
    _ ≤ ‖O (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ j
    _ ≤ ‖O‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ := O.le_opNorm _
    _ = ‖O‖ := by simp

theorem exists_norm_potentialAtInfinity_le_on_unit_ball (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) : ∃ K, 0 ≤ K ∧ ∀ w : RealFourSpace, ‖w‖ ≤ 1 → ‖v.potentialAtInfinity w‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    hv.contDiff_potentialAtInfinity.continuous.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun w hw => (hK w (by simpa using hw)).trans (le_max_left _ _)⟩

theorem norm_invertedPotentialAtInfinity_le (v : TwoChartConnection r s) {K : ℝ} (hK : ∀ w : RealFourSpace, ‖w‖ ≤ 1 → ‖v.potentialAtInfinity w‖ ≤ K) {y : RealFourSpace} (hy : 1 ≤ ‖y‖)
    (i : Fin 4) : ‖invertedPotentialAtInfinity v y i‖ ≤ 4 * (‖y‖⁻¹ ^ 2 * K) := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
  have hd : ‖fderiv ℝ quaternionNegInv y‖ ≤ ‖y‖⁻¹ ^ 2 := by
    rw [QuaternionInversion.fderiv_quaternionNegInv hy0, norm_smul, norm_pow, norm_inv, norm_norm]
    have := opNorm_leftRightMulCLM_le_one (p := star (QuaternionInversion.unitQuaternion y)) (q := star (QuaternionInversion.starUnitQuaternion y))
      (by rw [norm_star, QuaternionInversion.norm_unitQuaternion hy0]) (by rw [norm_star, QuaternionInversion.norm_starUnitQuaternion hy0])
    exact mul_le_of_le_one_right (by positivity) this
  have hA : ‖v.potentialAtInfinity (quaternionNegInv y)‖ ≤ K := hK _ (by rw [QuaternionInversion.norm_quaternionNegInv]; exact inv_le_one_of_one_le₀ hy)
  calc ‖invertedPotentialAtInfinity v y i‖ ≤ 4 * (‖fderiv ℝ quaternionNegInv y‖ * ‖v.potentialAtInfinity (quaternionNegInv y)‖) := norm_cotangentTensorMap_id_apply_le_four_mul _ _ i
    _ ≤ 4 * (‖y‖⁻¹ ^ 2 * K) := by gcongr

theorem norm_pullbackSimilarity_invertedPotentialAtInfinity_le (v : TwoChartConnection r s) {c : RealFourSpace} {h : ℍ} (hh : ‖h‖ = 1) {K : ℝ}
    (hK : ∀ w : RealFourSpace, ‖w‖ ≤ 1 → ‖v.potentialAtInfinity w‖ ≤ K) {x : RealFourSpace} (hx : 1 ≤ ‖quaternionAffineMap c h x‖) (i : Fin 4) :
    ‖pullbackSimilarity (invertedPotentialAtInfinity v) c h x i‖ ≤ 16 * (‖quaternionAffineMap c h x‖⁻¹ ^ 2 * K) := by
  have hL : ‖leftRightMulCLM h 1‖ ≤ 1 := opNorm_leftRightMulCLM_le_one hh (by simp)
  calc ‖pullbackSimilarity (invertedPotentialAtInfinity v) c h x i‖ ≤ ‖leftRightMulCLM h 1‖ * ∑ j, ‖invertedPotentialAtInfinity v (quaternionAffineMap c h x) j‖ := norm_cotangentTensorMap_id_apply_le_sum _ _ i
    _ ≤ 1 * ∑ _j : Fin 4, 4 * (‖quaternionAffineMap c h x‖⁻¹ ^ 2 * K) :=
        mul_le_mul hL (Finset.sum_le_sum fun j _ => norm_invertedPotentialAtInfinity_le v hK hx j)
          (Finset.sum_nonneg fun j _ => norm_nonneg _) zero_le_one
    _ = 16 * (‖quaternionAffineMap c h x‖⁻¹ ^ 2 * K) := by simp; ring

theorem norm_fderiv_clutchingConjugate_le [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] [Fact FactorwiseNormalizeIsSmoothRetraction] (v : TwoChartConnection r s)
    (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ} {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ)
    (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h)) {x : RealFourSpace} (hx : x ∈ puncturedAffineDomain c h) :
    ‖fderiv ℝ (clutchingConjugate v k c h) x‖ ≤ ∑ i, ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ *
      (‖pullbackSimilarity (invertedPotentialAtInfinity v) c h x i‖ + ‖invertedPotentialAtInfinity v x i‖) := by
  refine (opNorm_le_sum_norm_apply_single _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hl : ‖clutchingConjugate v k c h x‖ ≤ 1 :=
    (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).2.1 _ ((isSmoothUnitaryOn_clutchingConjugate v hv c h hk).mem_unitary x hx)).1
  rw [fderiv_clutchingConjugate_single v hv hk hA hx i]
  refine (norm_sub_le _ _).trans ?_
  have t1 := (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).le_opNorm (pullbackSimilarity (invertedPotentialAtInfinity v) c h x i)
  have t2 := (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).le_opNorm (invertedPotentialAtInfinity v x i)
  have n1 := norm_mul_le (clutchingConjugate v k c h x) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackSimilarity (invertedPotentialAtInfinity v) c h x i))
  have n2 := norm_mul_le (InfinitesimalGaugeAlgebra.toGaugeAlgebra (invertedPotentialAtInfinity v x i)) (clutchingConjugate v k c h x)
  have z1 := norm_nonneg (InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackSimilarity (invertedPotentialAtInfinity v) c h x i))
  have z2 := norm_nonneg (InfinitesimalGaugeAlgebra.toGaugeAlgebra (invertedPotentialAtInfinity v x i))
  have z3 := norm_nonneg (clutchingConjugate v k c h x)
  nlinarith

theorem exists_norm_fderiv_clutchingConjugate_le_inv_sq [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] [Fact FactorwiseNormalizeIsSmoothRetraction] (v : TwoChartConnection r s)
    (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ} (hh : ‖h‖ = 1) {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ)
    (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h)) :
    ∃ M ρ : ℝ, 0 ≤ M ∧ 0 < ρ ∧ ∀ x : RealFourSpace, ρ ≤ ‖x‖ →
      x ∈ puncturedAffineDomain c h ∧ ‖fderiv ℝ (clutchingConjugate v k c h) x‖ ≤ M * ‖x‖⁻¹ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_potentialAtInfinity_le_on_unit_ball v hv
  set T := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖
  refine ⟨272 * T * K, 2 * ‖c‖ + 2, by positivity, by positivity, fun x hx => ?_⟩
  have hc := norm_nonneg c
  have hx1 : 1 ≤ ‖x‖ := by linarith
  have hLx : ‖leftRightMulCLM h 1 x‖ = ‖x‖ := by simp [norm_leftRightMulCLM_apply, hh]
  have hmx : ‖x‖ / 2 ≤ ‖quaternionAffineMap c h x‖ := by
    have := norm_sub_le (c + leftRightMulCLM h 1 x) c
    rw [add_sub_cancel_left, hLx] at this
    unfold quaternionAffineMap; linarith
  have hm1 : 1 ≤ ‖quaternionAffineMap c h x‖ := by linarith
  have hxU : x ∈ puncturedAffineDomain c h := by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [mem_singleton_iff.1 h0, norm_zero] at hx1; linarith
    · rw [mem_singleton_iff.1 h0, norm_zero] at hm1; linarith
  refine ⟨hxU, (norm_fderiv_clutchingConjugate_le v hv hk hA hxU).trans ?_⟩
  have hxpos : 0 < ‖x‖ := by linarith
  have hinv : ‖quaternionAffineMap c h x‖⁻¹ ^ 2 ≤ 4 * ‖x‖⁻¹ ^ 2 := by
    have h1 : ‖quaternionAffineMap c h x‖⁻¹ ≤ 2 * ‖x‖⁻¹ := by
      rw [inv_le_comm₀ (by linarith) (by positivity), mul_inv, inv_inv]; linarith
    have h2 : 0 ≤ ‖quaternionAffineMap c h x‖⁻¹ := by positivity
    nlinarith
  have hT : 0 ≤ T := norm_nonneg _
  have hi : ∀ i, T * (‖pullbackSimilarity (invertedPotentialAtInfinity v) c h x i‖ + ‖invertedPotentialAtInfinity v x i‖) ≤ T * (68 * K * ‖x‖⁻¹ ^ 2) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ hT
    have b1 := norm_pullbackSimilarity_invertedPotentialAtInfinity_le v hh hK hm1 i
    have b2 := norm_invertedPotentialAtInfinity_le v hK hx1 i
    have : 0 ≤ ‖x‖⁻¹ ^ 2 := by positivity
    nlinarith
  calc ∑ i, T * (‖pullbackSimilarity (invertedPotentialAtInfinity v) c h x i‖ + ‖invertedPotentialAtInfinity v x i‖) ≤ ∑ _i : Fin 4, T * (68 * K * ‖x‖⁻¹ ^ 2) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = 272 * T * K * ‖x‖⁻¹ ^ 2 := by simp; ring

theorem tendsto_clutchingConjugate_add_sub_along_ray [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] [Fact FactorwiseNormalizeIsSmoothRetraction] (v : TwoChartConnection r s)
    (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ} (hh : ‖h‖ = 1) {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ)
    (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h)) (Y θ : RealFourSpace) (hθ : ‖θ‖ = 1) :
    Tendsto (fun R : ℝ => clutchingConjugate v k c h (Y + R • θ) - clutchingConjugate v k c h (R • θ)) atTop (𝓝 0) := by
  obtain ⟨M, ρ, hM0, hρ, hM⟩ := exists_norm_fderiv_clutchingConjugate_le_inv_sq v hv hh hk hA
  apply squeeze_zero_norm' (a := fun R : ℝ => M * (R - ‖Y‖)⁻¹ ^ 2 * ‖Y‖)
  · filter_upwards [eventually_ge_atTop (ρ + ‖Y‖)] with R hR
    have hY := norm_nonneg Y
    have hpos : 0 < R - ‖Y‖ := by linarith
    have hseg : ∀ z ∈ segment ℝ (R • θ) (Y + R • θ), R - ‖Y‖ ≤ ‖z‖ := by
      intro z hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have e : a • (R • θ) + b • (Y + R • θ) = R • θ + b • Y := by
        rw [show a = 1 - b by linarith]; module
      rw [e]
      have h1 : ‖R • θ‖ = R := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (by linarith)]
      have h2 : ‖b • Y‖ ≤ ‖Y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hb]; nlinarith
      have h3 := norm_sub_le (R • θ + b • Y) (b • Y)
      rw [add_sub_cancel_right, h1] at h3
      linarith
    have hdiff : ∀ z ∈ segment ℝ (R • θ) (Y + R • θ), DifferentiableAt ℝ (clutchingConjugate v k c h) z := by
      intro z hz
      have hzU := (hM z (by linarith [hseg z hz])).1
      exact ((isSmoothUnitaryOn_clutchingConjugate v hv c h hk).contDiffOn.contDiffAt ((isOpen_puncturedAffineDomain c h).mem_nhds hzU)).differentiableAt
        (by simp)
    have hbd : ∀ z ∈ segment ℝ (R • θ) (Y + R • θ), ‖fderiv ℝ (clutchingConjugate v k c h) z‖ ≤ M * (R - ‖Y‖)⁻¹ ^ 2 := by
      intro z hz
      have hz := hseg z hz
      refine (hM z (by linarith)).2.trans (mul_le_mul_of_nonneg_left ?_ hM0)
      have : ‖z‖⁻¹ ≤ (R - ‖Y‖)⁻¹ := inv_anti₀ hpos hz
      have : 0 ≤ ‖z‖⁻¹ := by positivity
      nlinarith
    have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_segment _ _)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rwa [add_sub_cancel_right] at this
  · have h1 : Tendsto (fun R : ℝ => R - ‖Y‖) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have h2 := ((tendsto_inv_atTop_zero.comp h1).pow 2).const_mul M |>.mul_const ‖Y‖
    simpa using h2

end ClutchingConjugateDecay
end MonopoleEquations
