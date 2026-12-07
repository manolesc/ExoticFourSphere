import MonopoleEquations.NeckMetricEstimates.ChartLocalizationVolume
import MonopoleEquations.ConnectionsAndCurvature.FiniteAtlasSmoothGluing
import MonopoleEquations.ConnectionsAndCurvature.DisjointPieceVolume
import MonopoleEquations.ConnectionsAndCurvature.ChartIntegrationProperties
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

theorem quantitativeControlOfChartsAtTime [Fact AdaptedIsLocalIsometry] [Fact CurvatureQuantitiesIsometryInvariant] [Fact CurvatureConditionIsLocal] [Fact AreaFormulaInequalities] : QuantitativeControlOfChartsAtTime := by
  intro X _ _ _ _ _ _ _ ι F Ω Y P 𝒜 B S s ζ C R W ε v hΩ hdiag hnorm hf hρ hτ hC hR hW hG
  have hloc := (@Fact.out AdaptedIsLocalIsometry _) F Ω S.metric.frameGeometry s hG
  refine ⟨fun h => ?_, fun T c hT => ChartLocalizationBounds.toReal_volume_le_of_volumeLe F Ω S.metric.frameGeometry s hG hT,
    fun c hc => ChartLocalizationBounds.le_toReal_volume_univ_of_totalVolumeGe F Ω S.metric.frameGeometry s hG hc⟩
  have hC0 : 0 ≤ C := by linarith
  have hC2 : C ≤ 2 * C ^ 2 := by nlinarith
  have hb0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  refine
    { qualitative := ⟨hΩ, hdiag, hnorm, hf, hρ, hτ, h.cutoff_nonneg_le_one, h.tsupport_cutoff_subset, h.cutoff_eq_one_of_le⟩
      sublevel_subset := h.mem_of_le
      contMDiff_cutoff := h.contMDiff_innerCutoff
      cutoff_nonneg_and_le_one := h.innerCutoff_mem_Icc
      seedCutoff_eventuallyEq_one := h.cutoff_eventuallyEq_one_of_mem_tsupport
      cutoff_eq_one_of_depth_ge := h.innerCutoff_eq_one_of_neg_two_le_height
      norm_deriv_cutoff_le := ?_
      norm_deriv_depth_le_one := ?_
      approx_logPotential_on_support := ?_
      volume_cutoff_ne_one_le := ChartLocalizationBounds.toReal_volume_le_of_volumeLe F Ω S.metric.frameGeometry s hG h.volLe_innerCutoff_ne_one
      volume_le := (ChartLocalizationBounds.toReal_volume_le_of_volumeLe F Ω S.metric.frameGeometry s hG h.volLe_chartCenters).trans hC2
      exists_boundedChart := ?_ }
  · intro a x hx
    have hps : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx.1
    have hxp : 𝒜.chart a ((𝒜.chart a).symm x) = x := (𝒜.chart a).right_inv hx.1
    by_cases hpY : (𝒜.chart a).symm x ∈ Y
    · obtain ⟨ψ, e, hAd, hψ0, hFB, -, -, hdζ, -⟩ := h.exists_adaptedChart_of_mem _ hpY
      obtain ⟨O, hL⟩ := hloc _ _ _ hAd
      have hp0 : ψ 0 ∈ (𝒜.chart a).source := hψ0 ▸ hps
      have key := ChartLocalizationBounds.norm_covariantDeriv_localize_eq hL a hp0 h.contMDiff_innerCutoff
      rw [hψ0, hxp] at key
      have he0 : ‖e 0‖ ≤ C := by
        have := (hFB 0 hb0).2 0 (Nat.zero_le _)
        rwa [norm_iteratedFDeriv_zero] at this
      show ‖covariantDeriv (S.metric.frameGeometry.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ≤ 2 * C ^ 2
      rw [key]
      exact ChartLocalizationBounds.norm_covariantDeriv_zero_le hC0 he0 hdζ
    · rcases hR with hR | hR
      swap
      · exact absurd (hR ▸ mem_univ _) hpY
      have hτp : R < S.depth ((𝒜.chart a).symm x) := by
        by_contra hh; exact hpY (h.mem_of_le _ (not_lt.mp hh))
      have hopen : IsOpen {q | R < S.depth q} := isOpen_lt continuous_const hτ.continuous
      have hev : ∀ᶠ y in 𝓝 x, (𝒜.chart a).symm y ∈ {q | R < S.depth q} :=
        ((𝒜.chart a).continuousAt_symm hx.1).preimage_mem_nhds (hopen.mem_nhds hτp)
      have hc : 𝒜.localize ζ a =ᶠ[𝓝 x] fun _ => 1 := hev.mono fun y hy => by
        simp only [FiniteAtlas.localize, Function.comp, Set.mem_ofPred_eq] at hy ⊢
        exact h.innerCutoff_eq_one_of_neg_two_le_height _ (by linarith)
      show ‖covariantDeriv (S.metric.frameGeometry.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ≤ 2 * C ^ 2
      rw [ChartLocalizationBounds.covariantDeriv_zero_of_eventuallyEq_const hc, norm_zero]; positivity
  · intro a x hx
    have hps : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx.1
    have hxp : 𝒜.chart a ((𝒜.chart a).symm x) = x := (𝒜.chart a).right_inv hx.1
    obtain ⟨h3, hRx⟩ := hx.2
    obtain ⟨ψ, e, hAd, hψ0, -, -, -, -, -, hdτ, -⟩ := h.exists_adaptedChart_of_mem _ (h.mem_of_le _ hRx)
    obtain ⟨O, hL⟩ := hloc _ _ _ hAd
    have hp0 : ψ 0 ∈ (𝒜.chart a).source := hψ0 ▸ hps
    have key := ChartLocalizationBounds.norm_covariantDeriv_localize_eq hL a hp0 hτ
    rw [hψ0, hxp] at key
    show ‖covariantDeriv (S.metric.frameGeometry.frame a) (0 : Connection ℝ) (𝒜.localize S.depth a) x‖ ≤ 1
    rw [key]
    exact hdτ h3 hRx
  · intro a x hx
    have hps : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx.1
    have hxp : 𝒜.chart a ((𝒜.chart a).symm x) = x := (𝒜.chart a).right_inv hx.1
    obtain ⟨hζs, hpY⟩ := hx.2
    obtain ⟨ψ, e, hAd, hψ0, -, -, -, -, hkv, -⟩ := h.exists_adaptedChart_of_mem _ hpY
    obtain ⟨O, hL⟩ := hloc _ _ _ hAd
    have hρ1 : S.cutoff ((𝒜.chart a).symm x) = 1 := (h.cutoff_eventuallyEq_one_of_mem_tsupport _ hζs).eq_of_nhds
    have hpΩ : (𝒜.chart a).symm x ∈ Ω :=
      h.tsupport_cutoff_subset (subset_tsupport _ (Function.mem_support.mpr (by rw [hρ1]; norm_num)))
    have hp0 : ψ 0 ∈ (𝒜.chart a).source ∩ Ω := hψ0 ▸ ⟨hps, hpΩ⟩
    have key := ChartLocalizationBounds.isApproxParallelComplexStructureAt_localize hL hΩ a hp0 hf (hkv hζs)
    rw [hψ0, hxp] at key
    exact key
  · intro p hp
    obtain ⟨ψ, e, hAd, hψ0, hFB, hfB, hρB, -, -, -, hW2⟩ := h.exists_adaptedChart_of_mem p hp
    obtain ⟨O, hL⟩ := hloc _ _ _ hAd
    refine ⟨⟨ψ, e, O, hψ0, hL.continuousOn, hL.frame_isSmoothOn, hL.isLocalIsometry_chart, hL.det_pos, hL.normalizesComplexStructure⟩,
      ⟨fun x hx => ⟨(hFB x hx).1.trans hC2, fun j hj => ((hFB x hx).2 j hj).trans hC2⟩,
        fun x hx j hj => (hfB x hx j hj).trans hC2, fun x hx j hj => (hρB x hx j hj).trans hC2⟩,
      fun h2 => ⟨?_, (hW2 h2).2⟩⟩
    obtain ⟨m, hm, hWle⟩ := (hW2 h2).1
    exact fun u hu hu0 => ChartLocalizationBounds.mul_setIntegral_ball_le_integral_volume hL hm hW hWle u hu hu0

instance instFactQuantitativeControlOfChartsAtTime
    [Fact AdaptedIsLocalIsometry] [Fact CurvatureQuantitiesIsometryInvariant] [Fact CurvatureConditionIsLocal] [Fact AreaFormulaInequalities] : Fact QuantitativeControlOfChartsAtTime := ⟨quantitativeControlOfChartsAtTime⟩

end MonopoleEquations
