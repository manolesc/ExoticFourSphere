import MonopoleEquations.NeckMetricEstimates.MidRegionUniformPositivity
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity
open BubbleGluing

theorem div_le_inv_sixteen_mul_of_mul_le (a T CB : ℝ) (_ha : 0 ≤ a) (hCB : 0 < CB) (hT : 0 < T) (h : 16 * CB * a ≤ T) :
    a / T ≤ 1 / (16 * CB) := by
  rw [div_le_div_iff₀ hT (by positivity)]; linarith

theorem two_mul_sq_div_le_inv_sixteen_mul_of_le (C0 C2 c0 L CB : ℝ) (hc0 : 0 < c0) (hCB : 0 < CB) (hL : 1 ≤ L)
    (h : 16 * CB * (2 * C0 ^ 2 * C2 ^ 2 / c0) ≤ L) : 2 * (C0 / L) ^ 2 * C2 ^ 2 / c0 ≤ 1 / (16 * CB) := by
  have hL0 : 0 < L := by linarith
  have e : 2 * (C0 / L) ^ 2 * C2 ^ 2 / c0 = (2 * C0 ^ 2 * C2 ^ 2 / c0) / L ^ 2 := by
    field_simp
  rw [e]
  have h1 : (2 * C0 ^ 2 * C2 ^ 2 / c0) / L ^ 2 ≤ (2 * C0 ^ 2 * C2 ^ 2 / c0) / L :=
    div_le_div_of_nonneg_left (by positivity) hL0 (by nlinarith)
  exact h1.trans (div_le_inv_sixteen_mul_of_mul_le _ L CB (by positivity) hCB hL0 h)

theorem one_lt_and_le_sqrt_of_max_le (A CB κ M L ah : ℝ) (hκ : 0 < κ) (hAC : 0 ≤ A + CB) (hM1 : 1 ≤ M)
    (hL : max (max 2 ((36 * (A + CB) / κ) ^ 2)) (M ^ 20) ≤ L) (hah : L ^ (1 / 20 : ℝ) < ah) :
    1 < L ∧ 36 * (A + CB) ≤ κ * √L ∧ M ≤ L ∧ M ≤ ah := by
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLM : M ^ 20 ≤ L := le_trans (le_max_right _ _) hL
  have hLsq : (36 * (A + CB) / κ) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  refine ⟨by linarith, ?_, le_trans (le_self_pow₀ hM1 (by norm_num)) hLM, ?_⟩
  · have h1 := Real.sqrt_le_sqrt hLsq
    rw [Real.sqrt_sq (div_nonneg (by linarith) hκ.le), div_le_iff₀ hκ] at h1
    linarith
  · have e : (M ^ 20) ^ (1 / 20 : ℝ) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have := Real.rpow_le_rpow (by positivity) hLM (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [e] at this; linarith

theorem error_terms_le_inv_sixteen_mul (C0 C1 C2 c0 CB L ah : ℝ) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hc0 : 0 < c0)
    (hCB : 0 < CB) (hL1 : 1 ≤ L)
    (hML : 16 * CB * (C0 * C1 + C0 * C2 + C0 * C2 ^ 2 + 2 * C0 ^ 2 * C2 ^ 2 / c0) + 1 ≤ L)
    (hMa : 16 * CB * (C0 * C1 + C0 * C2 + C0 * C2 ^ 2 + 2 * C0 ^ 2 * C2 ^ 2 / c0) + 1 ≤ ah) :
    C0 * C1 / ah ≤ 1 / (16 * CB) ∧ C0 * C2 / L ≤ 1 / (16 * CB) ∧ C0 * C2 ^ 2 / L ≤ 1 / (16 * CB) ∧
      2 * (C0 / L) ^ 2 * C2 ^ 2 / c0 ≤ 1 / (16 * CB) := by
  have h01 := mul_nonneg hC0 hC1
  have h02 := mul_nonneg hC0 hC2
  have h03 := mul_nonneg hC0 (sq_nonneg C2)
  have h04 : 0 ≤ 2 * C0 ^ 2 * C2 ^ 2 / c0 := by positivity
  have hL0 : 0 < L := by linarith
  have hb : ∀ a, 0 ≤ a → a ≤ C0 * C1 + C0 * C2 + C0 * C2 ^ 2 + 2 * C0 ^ 2 * C2 ^ 2 / c0 →
      16 * CB * a ≤ 16 * CB * (C0 * C1 + C0 * C2 + C0 * C2 ^ 2 + 2 * C0 ^ 2 * C2 ^ 2 / c0) :=
    fun a _ h => mul_le_mul_of_nonneg_left h (by linarith)
  have hah : 0 < ah := by nlinarith [hb _ h01 (by linarith)]
  refine ⟨div_le_inv_sixteen_mul_of_mul_le _ _ CB h01 hCB hah (by linarith [hb _ h01 (by linarith)]),
    div_le_inv_sixteen_mul_of_mul_le _ _ CB h02 hCB hL0 (by linarith [hb _ h02 (by linarith)]),
    div_le_inv_sixteen_mul_of_mul_le _ _ CB h03 hCB hL0 (by linarith [hb _ h03 (by linarith)]),
    two_mul_sq_div_le_inv_sixteen_mul_of_le C0 C2 c0 L CB hc0 hCB hL1 (by linarith [hb _ h04 (by linarith)])⟩

end MidRegionPositivity

namespace BubbleGluing
open MidRegionPositivity

set_option maxHeartbeats 1600000 in
theorem positivityAwayFromCusps [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact ProfileJetBounds] [Fact ProfileConvexity] : PositivityAwayFromCusps := by
  obtain ⟨c0, hc0, hev⟩ := (Fact.out : ProfileConvexity)
  filter_upwards [hev, self_mem_nhdsWithin] with κ hκC hκ
  obtain ⟨C0', hC0'⟩ := hκC
  have hκ0 : 0 < κ := hκ
  intro A CB hCB
  obtain ⟨C1', hC1'⟩ := exists_norm_coframeComplexSecondDeriv_re_localMap_le A CB hCB
  obtain ⟨C2', hC2'⟩ := exists_norm_coframeComplexSecondDeriv_depth_le A CB hCB
  have hCB0 : 0 < CB := lt_of_lt_of_le one_pos hCB
  refine ⟨min (c0 / 2) (Real.exp (-CB) / (4 * CB)), lt_min (half_pos hc0) (by positivity),
    max (max 2 ((36 * (A + CB) / κ) ^ 2))
      ((16 * CB * (max C0' 0 * max C1' 0 + max C0' 0 * max C2' 0 + max C0' 0 * max C2' 0 ^ 2 +
        2 * max C0' 0 ^ 2 * max C2' 0 ^ 2 / c0) + 1) ^ 20), ?_⟩
  intro K hNum hKκ hKA hL σ₀ Wd z₀ m ψ Zh ph Uh bh κ' hch hbe σ hσ p x hx hbeb hah hRg
  have hA1 : 1 ≤ A := hKA ▸ hNum.1
  have hC0 : 0 ≤ max C0' 0 := le_max_right _ _
  have hC1 : 0 ≤ max C1' 0 := le_max_right _ _
  have hC2 : 0 ≤ max C2' 0 := le_max_right _ _
  have hS : 0 ≤ max C0' 0 * max C1' 0 + max C0' 0 * max C2' 0 + max C0' 0 * max C2' 0 ^ 2 +
      2 * max C0' 0 ^ 2 * max C2' 0 ^ 2 / c0 := by positivity
  have hM1 : 1 ≤ 16 * CB * (max C0' 0 * max C1' 0 + max C0' 0 * max C2' 0 + max C0' 0 * max C2' 0 ^ 2 +
      2 * max C0' 0 ^ 2 * max C2' 0 ^ 2 / c0) + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCB0.le) hS
    linarith
  obtain ⟨hL1, hroot0, hLM, hahM⟩ := one_lt_and_le_sqrt_of_max_le A CB κ _ K.gluing.depth (BubblingData.height x) hκ0 (by linarith) hM1 hL hah
  obtain ⟨s1, s2, s3, s4⟩ := error_terms_le_inv_sixteen_mul (max C0' 0) (max C1' 0) (max C2' 0) c0 CB K.gluing.depth (BubblingData.height x) hC0 hC1 hC2 hc0
    hCB0 hL1.le hLM hahM
  have hroot : 36 * (A + CB) ≤ K.kappa * √K.gluing.depth := hKκ ▸ hroot0
  have hah0 : 0 < BubblingData.height x := lt_of_lt_of_le (by linarith) hahM
  have hL0 : 0 < K.gluing.depth := lt_trans one_pos hL1
  have hbe0 : 0 ≤ K.baseData.depth (ψ (realFourSpaceToComplexPair x).2) := hbe _ (hch.mapsTo_ball hx)
  have hcond0 : K.constants.lengthOffset + K.baseData.depth (ψ (realFourSpaceToComplexPair x).2) ≤ κ * √K.gluing.depth := by
    rw [hKA]; linarith
  let d : ChartPointData A CB := ⟨K, σ₀, Wd, z₀, m, ψ, Zh, ph, Uh, bh, κ', σ, (realFourSpaceToComplexPair x).2, hch, hKA, hA1, hσ, hx, hbe, hbeb⟩
  have hxd : (realFourSpaceToComplexPair x).2 = d.point := rfl
  have hcond : d.baseChartBubblingData.constants.lengthOffset + d.baseChartBubblingData.baseDepth x ≤ κ * √d.baseChartBubblingData.gluing.depth := hcond0
  have hPB := ((Fact.out : ProfileJetBounds).1 d.baseChartBubblingData hNum p (BubblingData.height x) (d.baseChartBubblingData.baseDepth x) hRg).1
  have hPcomp : IsSmoothNear (fun q : ℝ × ℝ => d.baseChartBubblingData.potentialPerturbation (p, q).1 (p, q).2) (BubblingData.height x, d.baseChartBubblingData.baseDepth x) :=
    isSmoothNear_comp (h := fun q : ℝ × ℝ => (p, q)) hPB
      (IsSmoothNearCalculus.isSmoothNear_of_contDiff (contDiff_const.prodMk contDiff_id) _)
  have hP : IsSmoothNear (d.baseChartBubblingData.potentialPerturbation p) (BubblingData.height x, d.baseChartBubblingData.baseDepth x) := hPcomp
  obtain ⟨hPaa, hPa, hPb, hPab, hPbb⟩ := (hC0' d.baseChartBubblingData hNum hKκ p (BubblingData.height x) (d.baseChartBubblingData.baseDepth x) hRg).2 hcond
  have hmono : ∀ (T : ℝ), 0 < T → C0' / T ≤ max C0' 0 / T := fun T hT =>
    div_le_div_of_nonneg_right (le_max_left _ _) hT.le
  obtain ⟨hB1, -⟩ := hC1' d x hxd
  obtain ⟨hB2, hB3⟩ := hC2' d x hxd
  refine ⟨d.isRegularPoint_of_isAdmissibleHeightDepth hCB p x hxd hRg, ?_⟩
  exact d.isUniformlyPositive hCB p x hxd hNum hRg (hKκ ▸ hκ0) hL1 hroot c0 (max C0' 0) (max C1' 0) (max C2' 0) hc0 hC0 hC1
    hC2 hP hPaa
    (hPa.trans (hmono _ hah0)) (hPb.trans (hmono _ hL0)) (hPab.trans (hmono _ (mul_pos hL0 hah0)))
    (hPbb.trans (hmono _ hL0)) (hB1.trans (le_max_left _ _)) (hB2.trans (le_max_left _ _))
    (hB3.trans (le_max_left _ _)) hah0 s1 s2 s3 s4

instance instFactPositivityAwayFromCusps
    [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact ProfileJetBounds] [Fact ProfileConvexity] : Fact PositivityAwayFromCusps := ⟨positivityAwayFromCusps⟩

end BubbleGluing
end MonopoleEquations
