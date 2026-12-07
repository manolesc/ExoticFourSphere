import MonopoleEquations.BubblingCompactness.ScaledInversionPullback
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionPullbackSmoothness

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  unfold roundConformalFactor; exact (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

theorem roundConformalFactor_quaternionNegInv {y : RealFourSpace} (hy : y ≠ 0) : roundConformalFactor (quaternionNegInv y) = roundConformalFactor y / ‖y‖ ^ 2 := by
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  unfold roundConformalFactor; rw [norm_quaternionNegInv]; field_simp; ring

theorem roundConformalFactor_quaternionNegInv_rpow {y : RealFourSpace} (hy : y ≠ 0) (x : ℝ) :
    roundConformalFactor (quaternionNegInv y) ^ x = roundConformalFactor y ^ x / (‖y‖ ^ 2) ^ x := by
  rw [roundConformalFactor_quaternionNegInv hy, Real.div_rpow (roundConformalFactor_pos y).le (by positivity)]

theorem sq_rpow_natCast_div_two (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : (r ^ 2) ^ ((n : ℝ) / 2) = r ^ n := by
  rw [← Real.rpow_two, ← Real.rpow_mul hr, show (2 : ℝ) * (n / 2) = n by ring, Real.rpow_natCast]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem exists_norm_sq_le_of_isWeightedSection {ρ : RealFourSpace → W →L[ℝ] W} {n : ℕ} (hi : ∀ y, y ≠ 0 → ∀ w, ‖ρ y w‖ = ‖w‖)
    {u u1 : RealFourSpace → W} (h : IsWeightedSection n ρ u u1) : ∃ C, ∀ y, ‖u y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ n := by
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    h.contDiff.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    h.contDiff_atInfinity.continuous.continuousOn
  refine ⟨2 ^ n * (M0 ^ 2 + M1 ^ 2), fun y => ?_⟩
  have hq : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hp : 0 ≤ 2 ^ n * (1 + ‖y‖ ^ 2)⁻¹ ^ n := by positivity
  by_cases hy : ‖y‖ ≤ 1
  · have h1 : ‖u y‖ ≤ M0 := hM0 y (by simpa using hy)
    have h2 : 1 ≤ 2 ^ n * (1 + ‖y‖ ^ 2)⁻¹ ^ n := by
      rw [← mul_pow]; apply one_le_pow₀
      rw [← div_eq_mul_inv, le_div_iff₀ hq]; nlinarith [norm_nonneg y]
    have h3 : ‖u y‖ ^ 2 ≤ M0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖u y‖ ^ 2 ≤ M0 ^ 2 + M1 ^ 2 := by nlinarith [sq_nonneg M1]
      _ ≤ (M0 ^ 2 + M1 ^ 2) * (2 ^ n * (1 + ‖y‖ ^ 2)⁻¹ ^ n) :=
        le_mul_of_one_le_right (by positivity) h2
      _ = _ := by ring
  · push_neg at hy
    have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hle : ‖u y‖ ≤ ‖y‖⁻¹ ^ n * M1 := by
      rw [h.eq_norm_inv_pow_smul y hy0, norm_smul, hi y hy0, norm_pow, norm_inv, norm_norm]
      refine mul_le_mul_of_nonneg_left (hM1 _ ?_) (by positivity)
      rw [mem_closedBall, dist_zero_right, norm_quaternionNegInv]
      exact inv_le_one_of_one_le₀ hy.le
    have hX : ‖y‖⁻¹ ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2)⁻¹ := by
      rw [inv_pow, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity),
        div_mul_eq_mul_div, le_div_iff₀ hq]
      nlinarith
    calc ‖u y‖ ^ 2 ≤ (‖y‖⁻¹ ^ n * M1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (‖y‖⁻¹ ^ 2) ^ n * M1 ^ 2 := by ring
      _ ≤ (2 * (1 + ‖y‖ ^ 2)⁻¹) ^ n * M1 ^ 2 := by gcongr
      _ ≤ 2 ^ n * (M0 ^ 2 + M1 ^ 2) * (1 + ‖y‖ ^ 2)⁻¹ ^ n := by
        rw [mul_pow]; nlinarith [mul_nonneg hp (sq_nonneg M0)]
end
end InversionPullbackSmoothness
open InversionPullbackSmoothness

theorem weightedSectionCalculus : WeightedSectionCalculus := by
  intro W _ _ _ ρ ρ' n hρ' hρ
  have hr : ∀ y, y ≠ 0 → ∀ w, ρ y (ρ' y w) = w := fun y hy => (hρ y hy).2
  have hσ : ContDiffOn ℝ ∞ (fun w => ρ' (quaternionNegInv w)) {0}ᶜ :=
    hρ'.comp contDiffOn_quaternionNegInv (fun w hw => quaternionNegInv_ne_zero hw)
  have hpi : ContDiff ℝ ∞ fun y => (roundConformalFactor y)⁻¹ := contDiff_roundConformalFactor.inv fun y => (roundConformalFactor_pos y).ne'
  have hpr : ∀ x : ℝ, ContDiff ℝ ∞ fun y => roundConformalFactor y ^ x := fun x =>
    contDiff_roundConformalFactor.rpow_const_of_ne fun y => (roundConformalFactor_pos y).ne'
  refine ⟨fun u u1 h => ⟨exists_norm_sq_le_of_isWeightedSection (fun y hy => (hρ y hy).1) h, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine isWeightedSection_smul h hpi hpi fun y hy => ?_
    have hr0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have := (roundConformalFactor_pos y).ne'
    rw [roundConformalFactor_quaternionNegInv hy]; field_simp; ring_nf
    rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow, one_mul]
  · refine isWeightedSection_smul h hpi ((contDiff_norm_sq ℝ).mul hpi) fun y hy => ?_
    have hr0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have := (roundConformalFactor_pos y).ne'
    rw [roundConformalFactor_quaternionNegInv hy, norm_quaternionNegInv]; field_simp
  · refine isWeightedSection_smul h (hpr _) (hpr _) fun y hy => ?_
    have hr0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [roundConformalFactor_quaternionNegInv_rpow hy, sq_rpow_natCast_div_two _ (norm_nonneg _)]; field_simp
    rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hr0, one_pow, mul_one]
  · intro c u' u1' h'
    refine ⟨h.contDiff.add (h'.contDiff.const_smul c), h.contDiff_atInfinity.add (h'.contDiff_atInfinity.const_smul c), fun y hy => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [h.eq_norm_inv_pow_smul y hy, h'.eq_norm_inv_pow_smul y hy, map_add, map_smul, smul_add, smul_comm c]
  · intro u u1 h
    refine isWeightedSection_smul h (hpr _) (hpr _) fun y hy => ?_
    have hr0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have := (Real.rpow_pos_of_pos (roundConformalFactor_pos y) ((n : ℝ) / 2)).ne'
    rw [roundConformalFactor_quaternionNegInv_rpow hy, Real.rpow_neg (roundConformalFactor_pos y).le, Real.rpow_neg (sq_nonneg ‖y‖),
      sq_rpow_natCast_div_two _ (norm_nonneg _), pow_zero, mul_one, div_inv_eq_mul, inv_pow]
    field_simp
  · intro u hu hc
    obtain ⟨hs, hz⟩ := contDiff_scaledInversionPullbackExtendZero_and_eventually_zero n hσ hu hc
    exact ⟨_, isWeightedSection_of_eq_scaledInversionPullback hr hu hs fun w hw => by simp [scaledInversionPullbackExtendZero, hw], hz⟩
  · intro u1 hu1 hc hρs
    obtain ⟨hs, -⟩ := contDiff_scaledInversionPullbackExtendZero_and_eventually_zero n hρs hu1 hc
    exact ⟨_, hs, hu1, fun y hy => by simp [scaledInversionPullbackExtendZero, scaledInversionPullback, hy]⟩
  · intro u f ε hε hu hf hfu
    have key : ∀ w, w ≠ 0 → ‖w‖ < ε → f w = scaledInversionPullback (fun w => ρ' (quaternionNegInv w)) u n w := by
      intro w hw hwe
      have hy := quaternionNegInv_ne_zero hw
      have h1 := hfu (quaternionNegInv w) hy (by rwa [norm_quaternionNegInv, inv_inv])
      rw [scaledInversionPullback, h1, quaternionNegInv_quaternionNegInv, norm_quaternionNegInv, inv_inv, map_smul, left_inv_of_norm_map_eq_of_right_inv (hρ _ hy).1 (hρ _ hy).2,
        smul_smul, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), one_pow, one_smul]
    let u1 : RealFourSpace → W := fun w => if ‖w‖ < ε then f w else scaledInversionPullback (fun w => ρ' (quaternionNegInv w)) u n w
    have he : ∀ w, w ≠ 0 → u1 w = scaledInversionPullback (fun w => ρ' (quaternionNegInv w)) u n w := by
      intro w hw
      by_cases h : ‖w‖ < ε
      · simp only [u1, if_pos h]; exact key w hw h
      · simp only [u1, if_neg h]
    have hsm : ContDiff ℝ ∞ u1 := by
      refine contDiff_of_contDiffOn_of_isOpen_cover (U := ball (0 : RealFourSpace) ε) (V := {0}ᶜ) isOpen_ball isOpen_compl_singleton
        (fun x => ?_) ?_ ?_
      · by_cases h : x = 0
        · left; rw [h]; exact mem_ball_self hε
        · right; exact h
      · exact hf.congr fun w hw => by simp only [u1, if_pos (mem_ball_zero_iff.1 hw)]
      · exact (contDiffOn_scaledInversionPullback n hσ hu).congr fun w hw => he w hw
    exact ⟨u1, isWeightedSection_of_eq_scaledInversionPullback hr hu hsm he, fun w hw => by simp only [u1, if_pos (mem_ball_zero_iff.1 hw)]⟩

instance instFactWeightCalculus : Fact WeightedSectionCalculus := ⟨weightedSectionCalculus⟩

end MonopoleEquations
