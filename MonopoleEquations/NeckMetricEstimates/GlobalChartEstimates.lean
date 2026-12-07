import MonopoleEquations.NeckMetricEstimates.QuasiChartOfFrameBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.SeamChartEstimates
open BubbleGluing

theorem abs_sub_le_one_of_iteratedDeriv_bound {sg : ℝ → ℝ} {a₀ Ks r t : ℝ} (hsg : ContDiff ℝ ∞ sg) (hKs : 0 ≤ Ks)
    (hder : ∀ t ∈ Icc (1 / 2 : ℝ) 2, ∀ j, 1 ≤ j → j ≤ 15 → |iteratedDeriv j (fun t => sg (a₀ * t)) t| ≤ Ks)
    (ht : t ∈ Icc (1 / 2 : ℝ) 2) (ht1 : |t - 1| ≤ 2 * r) (hrK : 2 * r * Ks ≤ 1) :
    |sg (a₀ * t) - sg a₀| ≤ 1 := by
  have hG : ContDiff ℝ ∞ (fun t => sg (a₀ * t)) := hsg.comp (contDiff_const.mul contDiff_id)
  have h1 : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => sg (a₀ * t)) (C := Ks)
    (fun x _ => (hG.differentiable (by simp)) x)
    (fun x hx => by rw [← iteratedDeriv_one]; exact hder x hx 1 le_rfl (by norm_num)) (convex_Icc _ _) h1 ht
  simp only [mul_one, Real.norm_eq_abs] at this
  calc _ ≤ Ks * |t - 1| := this
    _ ≤ Ks * (2 * r) := mul_le_mul_of_nonneg_left ht1 hKs
    _ ≤ 1 := by linarith

end MonopoleEquations.SeamChartEstimates

namespace MonopoleEquations.BubbleGluing
open SeamChartEstimates

theorem existsQuasiCharts [Fact ChartMapScalarBounds] [Fact ChartCoframePotentialBounds] [Fact ChartMetricMatrixBounds] [Fact ChartMultiplicityBounds] [Fact CovariantUnderBaseDataChange] [Fact FrameSmoothAndDeckInvariant] [Fact StandingHypothesesConsequences]
    [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] : ExistsQuasiCharts := by
  intro κ A CB Ks c hKs
  by_cases hCB : 1 ≤ CB
  swap; · exact ⟨1, 0, le_rfl, fun K D hH => absurd hH.2.2.2.1 hCB⟩
  by_cases hc : 0 < c
  swap; · exact ⟨1, 0, le_rfl, fun K D _ hAll => absurd hAll.1 hc⟩
  have hKs0 : 0 < Ks := by linarith
  have e5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) ∧ r < min (1 / 10) (1 / (2 * Ks)) :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity)))
  obtain ⟨r, ⟨hs, ht, hh, hm⟩, hr0, hrlt⟩ := ((((Fact.out : ChartMapScalarBounds) κ A CB hCB).and
    (((Fact.out : ChartCoframePotentialBounds) κ A CB hCB).and (((Fact.out : ChartMetricMatrixBounds) κ A CB hCB).and
      ((Fact.out : ChartMultiplicityBounds) κ A CB hCB)))).and e5).exists
  have hr : 0 < r := hr0
  have hr1 : r ≤ 1 / 10 := (lt_min_iff.mp hrlt).1.le
  have hrK : 2 * r * Ks ≤ 1 := by
    have := (lt_min_iff.mp hrlt).2
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨hs1, hsL, -, -, -⟩ := hs
  obtain ⟨-, hη, hu, hηl, hth⟩ := ht
  obtain ⟨hHm, hHc⟩ := hh
  obtain ⟨hf, c', hc', hlow⟩ := hHc c hc
  obtain ⟨hm1, hm2⟩ := hm
  have htq : ∀ I : AdmissibleChart κ A CB r, ∀ ξ ∈ ball (0 : RealFourSpace) 1, normalizedHeightRatio I.1 ξ ∈ Icc (1 / 2 : ℝ) 2 :=
    fun I ξ hξ => (normalizedHeightRatio_mem_Icc I.1 I.2 (hs1 I) hr hr1 hCB ξ hξ).1
  obtain ⟨-, B₁, hB₁, hB₁'⟩ := hasUniformDerivBounds_fderiv_seamFunctionComp (Ks := Ks) hKs0.le (hsL 0) htq
  obtain ⟨cη, hcη, hcη'⟩ := hηl
  obtain ⟨C₁, hC₁, hfam⟩ := exists_frameBoundedOn_and_iteratedFDerivBoundedOn (c := c) hB₁ hη ⟨cη, hcη, fun I z hz v => (hcη' I z hz v).2⟩ hHm hf
    ⟨c', hc', hlow⟩
  have hLC : ∀ a : Fin 4, ∃ C, 1 ≤ C ∧ ∀ I : AdmissibleChart κ A CB r,
      IteratedFDerivBoundedOn (fun ξ => I.1.bubblingData.logScales I.1.exponent a (I.1.chartMap ξ) - I.1.bubblingData.logScales I.1.exponent a I.1.center) (ball 0 1) 12 C :=
    fun a => (frameBoundsOfUniformBounds_holds 12 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1)).2.1 _ (hasUniformDerivBounds_mono (hsL a) (by norm_num))
  choose CL hCL1 hCL using hLC
  have hUF := frameBoundsOfUniformBounds_holds (ι := Unit) 12 (fun _ => ball (0 : RealFourSpace) 1)
  refine ⟨max C₁ (∑ a, CL a), (10 * CB / r) ^ 20, le_trans hC₁ (le_max_left _ _), ?_⟩
  have hCL' : ∀ a, CL a ≤ max C₁ (∑ a, CL a) := fun a => le_trans (Finset.single_le_sum
    (fun b _ => (zero_le_one.trans (hCL1 b))) (Finset.mem_univ a)) (le_max_right _ _)
  intro K D hHyp hAll hκ hA hL p sg hsg hsg01 x₀ hz hah hXX
  have hbase := hHyp.2.2.2.2.2.2.2
  have hHA := (Fact.out : StandingHypothesesConsequences) K D CB hHyp
  obtain ⟨m, ψ, Zh, ph, Uh, bh, κ', hch, hmbd⟩ := hbase.exists_chart (sg (BubblingData.height x₀)) (hsg01 _) (realFourSpaceToComplexPair x₀).2 hz
  let I0 : ScaledChart := ⟨K, sg (BubblingData.height x₀), if sg (BubblingData.height x₀) ≤ K.baseData.deformationTime then Icc (sg (BubblingData.height x₀) - 1)
    (min (sg (BubblingData.height x₀) + 1) K.baseData.deformationTime) else {sg (BubblingData.height x₀)}, m, ψ, Zh, ph, Uh, bh, κ', p, x₀, r⟩
  have hbig : 10 * CB / r ≤ K.gluing.depth ^ (1 / 20 : ℝ) := by
    have hx : 0 ≤ 10 * CB / r := by positivity
    calc 10 * CB / r = ((10 * CB / r) ^ 20) ^ (1 / 20 : ℝ) := by
          rw [show (1 / 20 : ℝ) = ((20 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hx (by norm_num)]
      _ ≤ K.gluing.depth ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have hmemW : I0.initialParameter ∈ I0.parameterWindow := by
    show sg (BubblingData.height x₀) ∈ (if sg (BubblingData.height x₀) ≤ K.baseData.deformationTime then _ else _)
    split_ifs with h
    · exact ⟨by linarith, le_min (by linarith) h⟩
    · exact mem_singleton _
  have hGood : I0.IsAdmissible κ A CB r := ⟨⟨hHyp.1, hκ, hA, rfl⟩, hch, hmemW,
    ⟨fun z hz => ⟨(hHA.1 z hz).1, (hHA.1 z hz).2.1, (hHA.1 z hz).2.2.1⟩, hbase.isOpen_cuspComplement⟩, ⟨hah, hXX⟩, hbig⟩
  let I : AdmissibleChart κ A CB r := ⟨I0, hGood⟩
  have hS : ChartNormalization I0 r := hs1 I
  have hLw : I0.IsUniformlyPositiveOnImage c := fun σ hσ ξ hξ => (isUniformlyPositive_and_carries_at_localChart I0 hGood hS hAll σ hσ ξ hξ).1
  have hHmI : ∀ z ∈ I0.domain, I0.scaledBlendedMetricMatrix z ∈ posDefComplexLinearOperators := fun z hz => (hlow I hLw z hz).1
  have ha : 0 < BubblingData.height x₀ := (scale_pos_and_centerHeight_pos_of_isAdmissible I0 hGood hr hCB).2
  have hLam : ∀ a, ContDiffOn ℝ ∞ (K.logScales p a ∘ I0.chartMap) (ball 0 1) ∧
      IteratedFDerivBoundedOn (fun x => K.logScales p a (I0.chartMap x) - K.logScales p a x₀) (ball 0 1) 12 (max C₁ (∑ a, CL a)) ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ (K.logScales p a ∘ I0.chartMap) x‖ ≤ 1 / 10 ^ 6 := fun a =>
    ⟨fun ξ hξ => ((hS.2.2.2.2 ξ hξ).2.2.2.2 a).1.self_of_nhds.contDiffWithinAt,
      hUF.2.2.2.1 _ _ _ _ (hCL' a) (hCL a I), fun ξ hξ => ((hS.2.2.2.2 ξ hξ).2.2.2.2 a).2.1⟩
  have hmult : ∃ (n : ℕ) (m : ℝ), MultiplicityLe (Quot.mk K.DeckRelated ∘ I0.chartMap) (ball 0 1) n ∧
      (n : ℝ) ≤ (1 + BubblingData.height x₀) * m ∧ K.BaseMultiplicityBound CB (sg (BubblingData.height x₀)) (realFourSpaceToComplexPair x₀).2 m := by
    obtain ⟨n, h1, h2⟩ := hm1 I; exact ⟨n, m, h1, h2, hmbd⟩
  have hnn : ∀ σ, K.baseData.deformationTime ≤ σ → (∀ t ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀), sg t = σ) → ∀ x ∈ ball (0 : RealFourSpace) 1,
      ∀ j k, |((K.baseData.baseData σ).coord ((realFourSpaceToComplexPair (I0.chartMap x)).2 + K.gluing.torusLattice j k)).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin →
        IsSmoothNear (K.stripCoord σ j k ∘ I0.chartMap) x ∧ ‖fderiv ℝ (K.stripCoord σ j k ∘ I0.chartMap) x‖ ≤ 1 / 10 ^ 6 := by
    intro σ hσd hsgσ
    have : sg (BubblingData.height x₀) = σ := hsgσ _ ⟨by linarith, by linarith⟩
    subst this
    exact hm2 I D hbase hσd
  have hd : ∀ ξ ∈ ball (0 : RealFourSpace) 1, DifferentiableAt ℝ I0.chartMap ξ := fun ξ hξ =>
    (hS.2.2.1.contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
  refine ⟨fun hcase => ?_, fun hle hder => ?_⟩
  · have hfrz : ∀ ξ ∈ ball (0 : RealFourSpace) 1, CB ≤ K.baseDepth (I0.chartMap ξ) ∨ sg (BubblingData.height (I0.chartMap ξ)) = sg (BubblingData.height x₀) := by
      intro ξ hξ
      rcases hcase with h | h
      · exact Or.inl (le_baseDepth_chartMap_of_cusp I0 hGood hS hCB h ξ hξ)
      · exact Or.inr (h _ (height_chartMap_mem_Icc I0 hGood hS hr hr1 hCB ξ hξ))
    let q : SeamChartEstimates.PositiveChartWithParameter κ A CB r c B₁ := ⟨(⟨I, hLw⟩, fun _ => sg (BubblingData.height x₀)), fun ξ hξ => ⟨hGood.time_mem_window,
      Eventually.of_forall fun y => contDiffAt_const, fun j hj => by
        rw [show fderiv ℝ (fun _ : RealFourSpace => sg (BubblingData.height x₀)) = fun _ => 0 from funext fun y => fderiv_const_apply _,
          iteratedFDeriv_fun_zero]
        simpa using hB₁⟩⟩
    have hlf : ∀ ξ ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative q.frame (K.frameOfSchedule p sg) I0.chartMap ξ) True ∧ K.logVolumeRatioOfSchedule p sg (I0.chartMap ξ) = q.logVolumeRatio ξ := by
      intro ξ hξ
      obtain ⟨hl, hfe⟩ := isOrientedOrthogonal_frameChange_and_logVolumeRatio_eq I0 hGood hS hAll hr hCB hHmI (fun _ => sg (BubblingData.height x₀)) ξ hξ hGood.time_mem_window
      rcases hfrz ξ hξ with hcb | heq
      · have hx := hS.2.2.2.1 hξ
        have hG := (Fact.out : FrameSmoothAndDeckInvariant) K D CB c hHyp hAll
        have hcar := hG.2.2.2 p (sg (BubblingData.height x₀)) (sg (BubblingData.height (I0.chartMap ξ))) _ hx hcb
        have hinv := (hG.2.1 p (sg (BubblingData.height x₀)) _ hx).2.2
        refine ⟨?_, ?_⟩
        · rw [frameChangeDerivative_congr_target (e₁ := K.frameOfSchedule p sg) (e₂ := K.frame p (sg (BubblingData.height (I0.chartMap ξ)))) rfl]
          exact isOrientedOrthogonal_frameChange_trans _ _ _ _ _ (hd ξ hξ) hinv hl hcar.1
        · show K.logVolumeRatio p (sg (BubblingData.height (I0.chartMap ξ))) (I0.chartMap ξ) = I0.chartLogVolumeRatio (sg (BubblingData.height x₀), ξ)
          rw [hfe]; exact hcar.2.2.symm
      · refine ⟨?_, ?_⟩
        · rw [frameChangeDerivative_congr_target (e₁ := K.frameOfSchedule p sg) (e₂ := K.frame p (sg (BubblingData.height x₀)))
            (by show K.frame p (sg (BubblingData.height (I0.chartMap ξ))) (I0.chartMap ξ) = _; rw [heq])]
          exact hl
        · show K.logVolumeRatio p (sg (BubblingData.height (I0.chartMap ξ))) (I0.chartMap ξ) = I0.chartLogVolumeRatio (sg (BubblingData.height x₀), ξ)
          rw [heq, hfe]
    obtain ⟨hsm, hFB, hFun⟩ := hfam q
    exact hasQuasiChart_of_frame_bounds K p sg x₀ _ CB True I0.chartMap q.frame q.logVolumeRatio hS.1 hS.2.2.1 hS.2.2.2.1 hsm (fun ξ hξ => (hlf ξ hξ).1)
      (hUF.2.2.1 _ _ _ _ (le_max_left _ _) hFB) (hUF.2.2.2.1 _ _ _ _ (le_max_left _ _) hFun)
      (fun ξ hξ => (hlf ξ hξ).2)
      (fun _ hze => isApproxParallelComplexStructureAt_initialFrame I0 hGood hS hr hCB (fun z hz => (hth I).2 z hz) (fun z hz => hu.1 I z hz) hHmI hLw hze
        _ (fun ξ hξ => (hlf ξ hξ).2)) hmult hLam hnn
  · have hmem0 : BubblingData.height x₀ ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀) := ⟨by linarith, by linarith⟩
    have hσd : sg (BubblingData.height x₀) ≤ K.baseData.deformationTime := hle _ hmem0
    let mq : ChartWithSeamFunction κ A CB r Ks := ⟨(I, sg), hsg, hder⟩
    have hs_eq : ∀ ξ ∈ ball (0 : RealFourSpace) 1, seamFunctionComp mq ξ = sg (BubblingData.height (I0.chartMap ξ)) := by
      intro ξ hξ
      show sg (BubblingData.height x₀ * normalizedHeightRatio I0 ξ) = _
      rw [normalizedHeightRatio_eq I0 hGood hS hr hCB ξ hξ]
      congr 1; change BubblingData.height x₀ * (BubblingData.height (I0.chartMap ξ) / BubblingData.height x₀) = _; field_simp
    have hsmem : ∀ ξ ∈ ball (0 : RealFourSpace) 1, seamFunctionComp mq ξ ∈ I0.parameterWindow := by
      intro ξ hξ
      show seamFunctionComp mq ξ ∈ (if sg (BubblingData.height x₀) ≤ K.baseData.deformationTime then _ else _)
      rw [if_pos hσd]
      have htm := normalizedHeightRatio_mem_Icc I0 hGood hS hr hr1 hCB ξ hξ
      have h1 := abs_sub_le_one_of_iteratedDeriv_bound hsg hKs0.le hder htm.1 htm.2 hrK
      have h2 : seamFunctionComp mq ξ ≤ K.baseData.deformationTime := by rw [hs_eq ξ hξ]; exact hle _ (height_chartMap_mem_Icc I0 hGood hS hr hr1 hCB ξ hξ)
      have h3 : seamFunctionComp mq ξ = sg (BubblingData.height x₀ * normalizedHeightRatio I0 ξ) := rfl
      have h4 := abs_le.mp h1
      exact ⟨by linarith, le_min (by linarith) h2⟩
    have hsm_s : ∀ ξ ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (seamFunctionComp mq) ξ := by
      intro ξ hξ
      filter_upwards [((hS.2.2.2.2 ξ hξ).2.2.2.2 0).1] with y hy
      exact (contDiff_rescaledSeamFunction mq).contDiffAt.comp y (Real.contDiff_exp.contDiffAt.comp y (hy.sub contDiffAt_const))
    let q : SeamChartEstimates.PositiveChartWithParameter κ A CB r c B₁ := ⟨(⟨I, hLw⟩, seamFunctionComp mq), fun ξ hξ => ⟨hsmem ξ hξ, hsm_s ξ hξ,
      fun j hj => by simpa using hB₁' mq ξ hξ j hj⟩⟩
    have hlf : ∀ ξ ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative q.frame (K.frameOfSchedule p sg) I0.chartMap ξ) True ∧ K.logVolumeRatioOfSchedule p sg (I0.chartMap ξ) = q.logVolumeRatio ξ := by
      intro ξ hξ
      obtain ⟨hl, hfe⟩ := isOrientedOrthogonal_frameChange_and_logVolumeRatio_eq I0 hGood hS hAll hr hCB hHmI (seamFunctionComp mq) ξ hξ (hsmem ξ hξ)
      refine ⟨?_, ?_⟩
      · rw [frameChangeDerivative_congr_target (e₁ := K.frameOfSchedule p sg) (e₂ := K.frame p (seamFunctionComp mq ξ))
          (by show K.frame p (sg (BubblingData.height (I0.chartMap ξ))) (I0.chartMap ξ) = _; rw [hs_eq ξ hξ])]
        exact hl
      · show K.logVolumeRatio p (sg (BubblingData.height (I0.chartMap ξ))) (I0.chartMap ξ) = I0.chartLogVolumeRatio (seamFunctionComp mq ξ, ξ)
        rw [hfe, hs_eq ξ hξ]
    obtain ⟨hsm, hFB, hFun⟩ := hfam q
    exact hasQuasiChart_of_frame_bounds K p sg x₀ _ CB False I0.chartMap q.frame q.logVolumeRatio hS.1 hS.2.2.1 hS.2.2.2.1 hsm (fun ξ hξ => (hlf ξ hξ).1)
      (hUF.2.2.1 _ _ _ _ (le_max_left _ _) hFB) (hUF.2.2.2.1 _ _ _ _ (le_max_left _ _) hFun)
      (fun ξ hξ => (hlf ξ hξ).2) (fun h => h.elim) hmult hLam hnn

end MonopoleEquations.BubbleGluing

namespace MonopoleEquations.BubbleGluing
instance instFactGlobalChartEstimates
    [Fact ChartMapScalarBounds] [Fact ChartCoframePotentialBounds] [Fact ChartMetricMatrixBounds] [Fact ChartMultiplicityBounds] [Fact CovariantUnderBaseDataChange] [Fact FrameSmoothAndDeckInvariant] [Fact StandingHypothesesConsequences]
    [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] : Fact ExistsQuasiCharts := ⟨existsQuasiCharts⟩
end MonopoleEquations.BubbleGluing
