import MonopoleEquations.NeckMetricEstimates.CuspNeckMetricFormulas
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isUniformlyPositive_cuspBubblingData (hLC : CoframeComplexSecondDerivCalculus) (hTh : CoframeSpec) (hPB : ProfileJetBounds) (κ A c0 C K0 c : ℝ)
    (hPP : ∀ K : BubblingData, K.NumericalHypotheses → K.kappa = κ → ∀ p ah b, K.IsAdmissibleHeightDepth p ah b →
      (p ≤ 0 ∨ K.constants.lengthOffset + b ≤ κ * √K.gluing.depth ∨ κ * K.gluing.depth ≤ K.constants.lengthOffset + b ∨ ah ≤ 2 * κ * K.widthOfDepth p b →
        ∀ s t : ℝ, c0 * (s ^ 2 / ah ^ 2 + t ^ 2 / (K.constants.lengthOffset + b) ^ 2) ≤
          fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => K.interpolatedPotential p q.1 q.2) (ah, b) (s, t) (s, t)))
    (hMbd : ∀ K : BubblingData, K.NumericalHypotheses → K.kappa = κ → ∀ p a b, 2 < a → K.IsAdmissibleHeightDepth p a b →
      |deriv (fun b' => K.widthOfDepth p b') b| ≤ C * K.widthOfDepth p b / (K.constants.lengthOffset + b))
    (hK0 : K0 = (2 + 8 * C ^ 2) / κ ^ 2 + π * A ^ 2 + 1) (hc : 0 < c) (hcK : c * K0 ≤ 1)
    (hcK0 : c * K0 ≤ c0) (K : BubblingData) (hN : K.NumericalHypotheses) (hκ : K.kappa = κ) (hA : K.constants.lengthOffset = A) (ζ : ℂ → ℂ) (b : ℂ → ℝ)
    (p : ℝ) (x : RealFourSpace) (hPt : (cuspBubblingData K ζ b).IsRegularPoint p 0 x) (hb : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b y = -2 * (ζ y).re)
    (hXX : (cuspBubblingData K ζ b).shiftedHeight x < 11 / 20 * (cuspBubblingData K ζ b).widthAt p x) : (cuspBubblingData K ζ b).IsUniformlyPositive p 0 x c := by
  subst hκ hA
  obtain ⟨m, hm⟩ : ∃ m, m = (cuspBubblingData K ζ b).widthCutoff p x * deriv (fun b' => (cuspBubblingData K ζ b).widthOfDepth p b') ((cuspBubblingData K ζ b).baseDepth x) :=
    ⟨_, rfl⟩
  obtain ⟨hη0, hcmp, hHN⟩ := coframe_comparisonForm_neckMetricMatrix_formulas hLC hTh hPB K hN ζ b p x hPt hb m hm
  obtain ⟨-, -, -, -, -, -, -, hz0, hz1, hHmH, hHmJ⟩ := hTh (cuspBubblingData K ζ b) p 0 x hN hPt
  have hRg := hPt.2.2.2
  have hA1 := hN.1
  have hk0 := hN.2.1
  have hb0 : 0 ≤ b (realFourSpaceToComplexPair x).2 := hRg.2.1
  have hB : 0 < K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2 := by linarith
  have hah : 0 < BubblingData.height x := by have := hRg.1; linarith
  obtain ⟨t0, t1, t2⟩ := fullWidth_inv_pos_and_mul_le_half K hN (b (realFourSpaceToComplexPair x).2) hRg.2.1 hRg.2.2.1
  have heU := exp_selfInteractionTerm_le K.constants.lengthOffset K.fullWidth⁻¹ (b (realFourSpaceToComplexPair x).2) (by linarith) t0 hB t1 t2
  have hpi := Real.pi_pos
  have hK1 : 1 ≤ K0 := by
    have a1 : 0 ≤ (2 + 8 * C ^ 2) / K.kappa ^ 2 := by positivity
    have a2 : 0 ≤ π * K.constants.lengthOffset ^ 2 := by positivity
    rw [hK0]; linarith
  have hK2 : π * K.constants.lengthOffset ^ 2 ≤ K0 := by
    have a1 : 0 ≤ (2 + 8 * C ^ 2) / K.kappa ^ 2 := by positivity
    rw [hK0]; linarith
  have hbe_c : ContinuousAt (cuspBubblingData K ζ b).baseDepth x := (isSmoothNear_comp_snd_realFourSpaceToComplexPair hPt.2.1).self_of_nhds.continuousAt
  obtain ⟨hdM, hcM⟩ := differentiableAt_widthOfDepth_and_continuousAt hPB (cuspBubblingData K ζ b) hN p x hRg hbe_c
  have hMge : (cuspBubblingData K ζ b).fullWidth ≤ (cuspBubblingData K ζ b).widthAt p x := fullWidth_le_widthOfDepth (cuspBubblingData K ζ b) hN p _
  have hMLge := two_mul_depth_add_two_le_fullWidth (cuspBubblingData K ζ b) hN
  obtain ⟨hs8, hL16, hkL⟩ := depth_bounds_of_numericalHypotheses (cuspBubblingData K ζ b) hN
  have hMpos : 0 < (cuspBubblingData K ζ b).widthAt p x := widthOfDepth_pos (cuspBubblingData K ζ b) hN p _
  have hpos : ∀ v, v ≠ 0 → 0 < (cuspBubblingData K ζ b).comparisonForm p 0 x v := by
    intro v hv; rw [hcmp]
    apply comparison_quadratic_pos_of_ne_zero _ _ _ _ _ _ _ hah (Real.exp_pos _)
    rintro ⟨a0, a1, a2, a3⟩
    apply hv; ext i; fin_cases i <;> simp [a0, a1, a2, a3]
  have hHNb : (cuspBubblingData K ζ b).kappa * (cuspBubblingData K ζ b).widthAt p x < BubblingData.height x →
      ∀ v, c * (cuspBubblingData K ζ b).comparisonForm p 0 x v ≤ ⟪(cuspBubblingData K ζ b).neckMetricMatrix p 0 x v, v⟫ := by
    intro hk v; rw [hcmp, hHN]
    have hkM : (cuspBubblingData K ζ b).kappa * (2 * (cuspBubblingData K ζ b).gluing.depth) ≤ (cuspBubblingData K ζ b).kappa * (cuspBubblingData K ζ b).widthAt p x :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    have h2 : 2 < BubblingData.height x := by nlinarith
    have hbound := hMbd (cuspBubblingData K ζ b) hN rfl p _ _ h2 hRg
    have hmu := smoothStep_nonneg_and_le_one (5 * ((cuspBubblingData K ζ b).shiftedHeight x / (cuspBubblingData K ζ b).widthAt p x) - 2)
    have hmabs : |m| ≤ C * (cuspBubblingData K ζ b).widthAt p x / (K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2) := by
      rw [hm, abs_mul]
      have : |(cuspBubblingData K ζ b).widthCutoff p x| ≤ 1 := by unfold BubblingData.widthCutoff; rw [abs_of_nonneg hmu.1]; exact hmu.2
      calc _ ≤ 1 * |deriv (fun b' => (cuspBubblingData K ζ b).widthOfDepth p b') ((cuspBubblingData K ζ b).baseDepth x)| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hbound
    have hBM : K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2 ≤ (cuspBubblingData K ζ b).widthAt p x := by
      have e : (cuspBubblingData K ζ b).fullWidth = 2 * K.gluing.depth + 2 * K.constants.lengthOffset := rfl
      have : b (realFourSpaceToComplexPair x).2 ≤ K.gluing.depth / 2 := hRg.2.2.1
      have : (10 : ℝ) ^ 16 ≤ K.gluing.depth := hL16
      linarith
    exact mul_comparison_quadratic_le_neck_quadratic K.kappa C K.constants.lengthOffset _ _ _ m _ _ _ _ _ c K0 hk0 hMpos hB hBM hk.le hmabs heU hK0 hc.le hcK
  have hHm_in : ∀ v, ⟪(cuspBubblingData K ζ b).blendedMetricMatrix p 0 x v, v⟫ = (cuspBubblingData K ζ b).interpolationWeight p x * ⟪(cuspBubblingData K ζ b).complexSecondDerivMatrix p 0 x v, v⟫ +
      (1 - (cuspBubblingData K ζ b).interpolationWeight p x) * ⟪(cuspBubblingData K ζ b).neckMetricMatrix p 0 x v, v⟫ := by
    intro v; unfold BubblingData.blendedMetricMatrix
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
  by_cases h4 : p ≤ 0 ∨ (cuspBubblingData K ζ b).constants.lengthOffset + (cuspBubblingData K ζ b).baseDepth x ≤ (cuspBubblingData K ζ b).kappa * √(cuspBubblingData K ζ b).gluing.depth ∨
      (cuspBubblingData K ζ b).kappa * (cuspBubblingData K ζ b).gluing.depth ≤ (cuspBubblingData K ζ b).constants.lengthOffset + (cuspBubblingData K ζ b).baseDepth x ∨
      BubblingData.height x ≤ 2 * (cuspBubblingData K ζ b).kappa * (cuspBubblingData K ζ b).widthOfDepth p ((cuspBubblingData K ζ b).baseDepth x)
  · have hm0 : m = 0 := by rw [hm]; exact widthCutoff_mul_deriv_widthOfDepth_eq_zero (cuspBubblingData K ζ b) hN p x hRg hdM h4
    obtain ⟨hH1, hH2, hH3⟩ := complexSecondDerivMatrix_symm_comm_complexStructure_lower_bound hLC hTh hPB K hN ζ b p x hPt hb c0 (hPP (cuspBubblingData K ζ b) hN rfl p _ _ hRg h4)
    have hHlb : ∀ v, c * (cuspBubblingData K ζ b).comparisonForm p 0 x v ≤ ⟪(cuspBubblingData K ζ b).complexSecondDerivMatrix p 0 x v, v⟫ := by
      intro v; rw [hcmp, hm0]; simp only [mul_zero, sub_zero, one_mul]
      exact mul_quadratic_sum_le_of_le c0 c K0 K.constants.lengthOffset _ _ _ _ _ _ hc.le hcK0 hK1 hK2 hB hah heU (by positivity) (by positivity)
        (hH3 v)
    have hHmb : ∀ v, c * (cuspBubblingData K ζ b).comparisonForm p 0 x v ≤ ⟪(cuspBubblingData K ζ b).blendedMetricMatrix p 0 x v, v⟫ := by
      intro v; rw [hHm_in]
      by_cases hz : (cuspBubblingData K ζ b).interpolationWeight p x = 1
      · rw [hz]; have := hHlb v; linarith
      · have h1 := hHNb (mul_widthAt_lt_height_of_neckCutoff_ne_zero (cuspBubblingData K ζ b) hN p x hMpos (neckCutoff_ne_zero_of_interpolationWeight_ne_one (cuspBubblingData K ζ b) p x hz)) v
        have h2 := mul_le_mul_of_nonneg_left (hHlb v) hz0
        have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - (cuspBubblingData K ζ b).interpolationWeight p x)
        linarith
    exact ⟨⟨⟨hHmH, fun v hv => lt_of_lt_of_le (mul_pos hc (hpos v hv)) (hHmb v)⟩, hHmJ⟩, hHmb,
      Or.inl ⟨⟨⟨hH1, fun v hv => lt_of_lt_of_le (mul_pos hc (hpos v hv)) (hHlb v)⟩, hH2⟩, hη0 hm0, hHlb⟩⟩
  · push Not at h4
    obtain ⟨g1, g2, g3, hheight⟩ := h4
    have hze := eventually_interpolationWeight_eq_zero (cuspBubblingData K ζ b) hN p x hcM hbe_c hRg hXX g1 g2 g3 hheight
    have hz : (cuspBubblingData K ζ b).interpolationWeight p x = 0 := hze.self_of_nhds
    have hk : (cuspBubblingData K ζ b).kappa * (cuspBubblingData K ζ b).widthAt p x < BubblingData.height x := by
      have : 0 < (cuspBubblingData K ζ b).kappa * (cuspBubblingData K ζ b).widthAt p x := mul_pos hk0 hMpos
      have hwidth_lt : 2 * (cuspBubblingData K ζ b).kappa * (cuspBubblingData K ζ b).widthAt p x < BubblingData.height x := hheight
      linarith
    have hHmb : ∀ v, c * (cuspBubblingData K ζ b).comparisonForm p 0 x v ≤ ⟪(cuspBubblingData K ζ b).blendedMetricMatrix p 0 x v, v⟫ := by
      intro v; rw [hHm_in, hz]; have := hHNb hk v; linarith
    exact ⟨⟨⟨hHmH, fun v hv => lt_of_lt_of_le (mul_pos hc (hpos v hv)) (hHmb v)⟩, hHmJ⟩, hHmb, Or.inr hze⟩
end CuspRegionPositivity

open CuspRegionPositivity BubbleGluing in
theorem positivityNearCusps [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact ProfileJetBounds] [Fact ProfileConvexity] : PositivityNearCusps := by
  obtain ⟨c0, hc0, hev⟩ := (Fact.out : ProfileConvexity)
  filter_upwards [hev, self_mem_nhdsWithin] with κ hκ1 hκpos
  obtain ⟨C1, hC1⟩ := hκ1
  intro A
  obtain ⟨C, hC, hMbd⟩ := exists_abs_deriv_widthOfDepth_le Fact.out κ
  have hκ0 : 0 < κ := hκpos
  have hpi := Real.pi_pos
  have hK0pos : 0 < (2 + 8 * C ^ 2) / κ ^ 2 + π * A ^ 2 + 1 := by positivity
  refine ⟨min c0 1 / ((2 + 8 * C ^ 2) / κ ^ 2 + π * A ^ 2 + 1), by positivity,
    fun K hN hκ hA ζ b p x hPt hb hXX => ?_⟩
  exact isUniformlyPositive_cuspBubblingData Fact.out Fact.out Fact.out κ A c0 C _ _ (fun K hN hκ p ah b hRg => (hC1 K hN hκ p ah b hRg).1)
    hMbd rfl (by positivity) (by rw [div_mul_cancel₀ _ hK0pos.ne']; exact min_le_right _ _)
    (by rw [div_mul_cancel₀ _ hK0pos.ne']; exact min_le_left _ _) K hN hκ hA ζ b p x hPt hb hXX

instance instFactPositiveAtCusp [Fact CoframeComplexSecondDerivCalculus] [Fact BubbleGluing.CoframeSpec]
    [Fact BubbleGluing.ProfileJetBounds] [Fact BubbleGluing.ProfileConvexity] : Fact BubbleGluing.PositivityNearCusps :=
  ⟨positivityNearCusps⟩
end MonopoleEquations
