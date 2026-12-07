import MonopoleEquations.QuotientGluingModel.CutoffCoefficientNormBounds
open scoped ContDiff Topology
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CutoffCoefficientNormBounds

theorem horizontalTubeEstimates_of_basicCutoffProperties [Fact BasicCutoffProperties] : HorizontalTubeEstimates := by
  have B : BasicCutoffProperties := Fact.out
  intro a ha
  have hb0 : 0 < min (a / 8) (1 / 1000) := lt_min (by positivity) (by norm_num)
  have hba : min (a / 8) (1 / 1000) ≤ a / 8 := min_le_left _ _
  have hb1 : min (a / 8) (1 / 1000) ≤ 1 / 1000 := min_le_right _ _
  generalize min (a / 8) (1 / 1000) = b at hb0 hba hb1
  filter_upwards [B.eventually_isSmall b hb0] with k ⟨hc, hcb, _, hE⟩ ⟨ν, w⟩ ⟨hN, hND, hw0, hw1⟩
  dsimp only at hN hND hw0 hw1 ⊢
  have hdel : tubeRadius k < b * k.cutoffRadius ^ 4 := hE
  have hdel0 : 0 < tubeRadius k := Real.exp_pos _
  have hc1 : k.cutoffRadius < 1 / 1000 := hcb.trans_le hb1
  have hc42 : k.cutoffRadius ^ 4 ≤ k.cutoffRadius ^ 2 := pow_le_pow_of_le_one hc.le (by linarith) (by norm_num)
  have hc41 : k.cutoffRadius ^ 4 ≤ k.cutoffRadius := by
    have := pow_le_pow_of_le_one hc.le (by linarith : k.cutoffRadius ≤ 1) (by norm_num : 1 ≤ 4)
    simpa using this
  have hc2 : 0 < k.cutoffRadius ^ 2 := by positivity
  have hb4 : b * k.cutoffRadius ^ 4 ≤ a / 8 * k.cutoffRadius ^ 2 :=
    mul_le_mul hba hc42 (by positivity) (by positivity)
  have hb4' : b * k.cutoffRadius ^ 4 ≤ 1 / 1000 * k.cutoffRadius :=
    mul_le_mul hb1 hc41 (by positivity) (by norm_num)
  have hca : a / 8 * k.cutoffRadius ^ 2 ≤ a / 8 := by
    have : k.cutoffRadius ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hM1 : 1 ≤ max 1 ‖w‖ := le_max_left _ _
  have hMw : ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
  have hνp : 0 < ‖ν‖ := norm_pos_iff.2 hN
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hνle : ‖ν‖ ≤ tubeRadius k := by nlinarith
  have hνw : ‖ν‖ * ‖w‖ ≤ tubeRadius k := by nlinarith
  have hBH := norm_horizontalCoefficient_le B k w
  have hνB : ‖ν * horizontalCoefficient k w‖ ≤ 3 * tubeRadius k := by
    rw [norm_mul]
    have : ‖ν‖ * ‖horizontalCoefficient k w‖ ≤ ‖ν‖ * (3 * max 1 ‖w‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hνp.le
    nlinarith
  have hd : 1 ≤ ‖2 - ν * horizontalCoefficient k w‖ := by
    have := norm_sub_norm_le (2 : ℂ) (ν * horizontalCoefficient k w)
    simp only [Complex.norm_ofNat] at this; linarith
  have hd0 : (2 : ℂ) - ν * horizontalCoefficient k w ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  have hzdef : horizontalZCoord k (ν, w) = 4 * w * ν / (2 - ν * horizontalCoefficient k w) := rfl
  have hz0 : horizontalZCoord k (ν, w) ≠ 0 := by
    rw [hzdef]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw0) hN) hd0
  have hz : ‖horizontalZCoord k (ν, w)‖ ≤ 4 * (‖w‖ * ‖ν‖) := by
    rw [hzdef, norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul]
    simp only [Complex.norm_ofNat]
    nlinarith [mul_nonneg hwp.le hνp.le]
  have hz4 : ‖horizontalZCoord k (ν, w)‖ ≤ 4 * tubeRadius k := by nlinarith
  have he : horizontalZCoord k (ν, w) - 2 * w * ν = w * ν * (2 * (ν * horizontalCoefficient k w) / (2 - ν * horizontalCoefficient k w)) := by
    rw [hzdef]; field_simp; ring
  have hχ : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := B.smoothCutoff_mem_unitInterval _
  have h3 : (1 - k.cutoffNearOne w) * ‖horizontalZCoord k (ν, w)‖ < ‖w - 1‖ := by
    by_cases hw : ‖w - 1‖ ≤ k.cutoffRadius
    · rw [B.cutoffNearOne_eq_one k w hc hw, sub_self, zero_mul]
      exact norm_pos_iff.2 (sub_ne_zero.2 hw1)
    · push Not at hw
      have : (1 - k.cutoffNearOne w) * ‖horizontalZCoord k (ν, w)‖ ≤ ‖horizontalZCoord k (ν, w)‖ := by
        nlinarith [norm_nonneg (horizontalZCoord k (ν, w))]
      linarith
  obtain ⟨hmem, hff⟩ := mem_genericLocus_and_one_lt_norm_secondFibration w (horizontalZCoord k (ν, w)) (k.cutoffNearOne w) hχ.1 hχ.2 hw0 hz0 (by linarith)
    (by nlinarith) h3
  refine ⟨hmem, hz0, by linarith, by linarith, ?_, hff⟩
  rw [he, norm_mul]
  have h2 : ‖2 * (ν * horizontalCoefficient k w) / (2 - ν * horizontalCoefficient k w)‖ ≤ a := by
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul]
    simp only [Complex.norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hd ha.le]
  rw [mul_comm a]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

theorem horizontalShearInvertible_of_contractiveShearHasSmoothInverse [Fact BasicCutoffProperties] [Fact ContractiveShearHasSmoothInverse] : HorizontalShearInvertible := by
  have B : BasicCutoffProperties := Fact.out
  have S : ContractiveShearHasSmoothInverse := Fact.out
  obtain ⟨C, hC, hlip⟩ := B.exists_abs_cutoffNearOne_sub_le
  have hpos : 0 < 1 / (4 * (1 + C)) := by apply div_pos one_pos; linarith
  filter_upwards [B.eventually_isSmall _ hpos] with k ⟨hc, hca, _, _⟩
  have hcC : k.cutoffRadius * (1 + C) < 1 / 4 := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 4 * (1 + C))).mp hca
    linarith
  have hc4 : k.cutoffRadius ≤ 1 / 4 := by nlinarith
  have hsm : ∀ z w : ℂ,
      ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => p.2 * (1 - (k.cutoffNearOne p.2 : ℂ) * p.1 / 2)) (z, w) := by
    intro z w
    have h2 : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => (k.cutoffNearOne p.2 : ℂ)) (z, w) :=
      (Complex.ofRealCLM.contDiff.comp (B.contDiff_cutoffNearOne k)).contDiffAt.comp (z, w) contDiffAt_snd
    exact contDiffAt_snd.mul (contDiffAt_const.sub ((h2.mul contDiffAt_fst).div_const 2))
  have hL : ∀ z : ℂ, ‖z‖ < k.cutoffRadius ^ 2 → ∀ w w' : ℂ,
      ‖((w * (1 - (k.cutoffNearOne w : ℂ) * z / 2)) - w) - ((w' * (1 - (k.cutoffNearOne w' : ℂ) * z / 2)) - w')‖ ≤
        1 / 2 * ‖w - w'‖ := by
    intro z hz w w'
    have e : ((w * (1 - (k.cutoffNearOne w : ℂ) * z / 2)) - w) - ((w' * (1 - (k.cutoffNearOne w' : ℂ) * z / 2)) - w') =
        -(z / 2) * (w * (k.cutoffNearOne w : ℂ) - w' * (k.cutoffNearOne w' : ℂ)) := by ring
    rw [e, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have hl := norm_mul_cutoffNearOne_sub_le B k hc hc4 (hlip k hc) w w'
    have hd := norm_nonneg (w - w')
    have hK : ‖z‖ * (1 + 2 * (C / k.cutoffRadius)) ≤ 1 := by
      have e2 : ‖z‖ * (1 + 2 * (C / k.cutoffRadius)) = ‖z‖ + 2 * C * (‖z‖ / k.cutoffRadius) := by field_simp
      have hzc : ‖z‖ / k.cutoffRadius ≤ k.cutoffRadius := by
        rw [div_le_iff₀ hc]; nlinarith
      rw [e2]
      have : 2 * C * (‖z‖ / k.cutoffRadius) ≤ 2 * C * k.cutoffRadius := by gcongr
      nlinarith
    calc ‖z‖ / 2 * ‖w * (k.cutoffNearOne w : ℂ) - w' * (k.cutoffNearOne w' : ℂ)‖
        ≤ ‖z‖ / 2 * ((1 + 2 * (C / k.cutoffRadius)) * ‖w - w'‖) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (‖z‖ * (1 + 2 * (C / k.cutoffRadius))) / 2 * ‖w - w'‖ := by ring
      _ ≤ 1 / 2 * ‖w - w'‖ := by gcongr
  obtain ⟨g, hg⟩ := S (fun z w => w * (1 - (k.cutoffNearOne w : ℂ) * z / 2)) (k.cutoffRadius ^ 2)
    (fun z w _ => hsm z w) hL
  exact ⟨g, fun z w hz => ⟨(hg z w hz).1, (hg z w hz).2.1, (hg z w hz).2.2, hsm z w⟩⟩

instance instFactHorizontalTubeEstimates [Fact BasicCutoffProperties] : Fact HorizontalTubeEstimates := ⟨horizontalTubeEstimates_of_basicCutoffProperties⟩
instance instFactHorizontalShearInvertible [Fact BasicCutoffProperties] [Fact ContractiveShearHasSmoothInverse] : Fact HorizontalShearInvertible :=
  ⟨horizontalShearInvertible_of_contractiveShearHasSmoothInverse⟩

end MonopoleEquations.BubbleGluing
