import MonopoleEquations.ControlledCharts.GluedMetricOperatorSelfAdjoint
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.GluedMetricOperatorSmoothness

theorem gluedFrameSmoothOnPotentialDomain [Fact ExistsChartEverywhere] [Fact PotentialsSmooth] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus]
    [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact OrthogonalComplexStructureFacts] : GluedFrameSmoothOnPotentialDomain := by
  unfold GluedFrameSmoothOnPotentialDomain
  filter_upwards [(Fact.out : ExistsChartEverywhere), (Fact.out : PotentialsSmooth), (Fact.out : TubeDepthProperties), (Fact.out : DepthFunctionProperties)]
    with c hCh hPS hLA hDB
  obtain ⟨C, hC1, hCL⟩ := hCh
  obtain ⟨hPO, -, -, -, -, -, -, -, -, hDD⟩ := hDB
  obtain ⟨-, hPS2, -, hPS4⟩ := hPS
  refine ⟨2000 * (C + 1) ^ 2 * Real.exp C, ?_, ?_⟩
  · have h1 : 1 ≤ (C + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ Real.exp C := Real.one_le_exp (by linarith)
    nlinarith
  have hb : Tendsto errorZoneDepth atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hεt : Tendsto (fun L => C * Real.exp (-(errorZoneDepth L / 4))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hb.atTop_div_const (by norm_num : (0:ℝ) < 4))).const_mul C
    simpa using this
  have hCp : 0 < 1 / (2 * C) := by positivity
  filter_upwards [hCL, (tendsto_order.1 hεt).2 _ hCp, hb.eventually_ge_atTop ((2 * c.initialDepth + 3) / 2),
    hb.eventually_gt_atTop 0, eventually_ge_atTop (-c.lengthOffset)] with L hL hε hb2 hbpos hLA'
  have ht : 0 ≤ scaleParameter c L := by unfold scaleParameter; apply inv_nonneg.mpr; linarith
  obtain ⟨hRo, -, hRR, hJ⟩ := hPS2 _ ht
  have smM : ∀ u ∈ c.potentialDomain (scaleParameter c L), IsSmoothNear (c.potential (scaleParameter c L)) u := by
    intro u hu
    have hc : Continuous (fun u' : ComplexTwoSpace => ((scaleParameter c L, u') : ℝ × ComplexTwoSpace)) := continuous_const.prodMk continuous_id
    filter_upwards [hc.continuousAt.eventually (hJ u (hRR hu))] with y hy
    exact hy.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hT : ∀ u ∈ c.potentialDomain (scaleParameter c L), ∀ D, c.modelBlendWeight L D (complexPairToRealFourSpace u) ≠ 0 →
      IsSmoothNear (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (tubeChartInv c.parameters D (realFourSpaceToComplexPair (complexPairToRealFourSpace u)))) := by
    intro u hu D hbp
    have hlam : 2 * c.initialDepth + 3 ≤ c.depth D u := by
      by_contra hcon
      apply hbp
      unfold ConstantChoice.modelBlendWeight
      rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]
      apply Real.smoothTransition.zero_of_nonpos
      rw [sub_nonpos, div_le_iff₀ hbpos]
      rw [not_le] at hcon; linarith
    obtain ⟨p, hp, rfl⟩ := ((hLA D).1 u hu.1).2.2.1 hlam
    have hpd : p ∈ tubeDomain c.parameters D := ((hDD D).2.1 p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])).1
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, tubeChartInv_tubeChart hpd (hPO.tubesAreOpenCharts D).2.2.1]
    apply isSmoothNear_comp_realFourSpaceToComplexPair
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]
    exact hPS4 _ D ht p hp (hRR hu)
  have pt : ∀ u ∈ c.potentialDomain (scaleParameter c L),
      (ContDiffAt ℝ ∞ (c.gluedStructureMap L) (complexPairToRealFourSpace u) ∧ ContDiffAt ℝ ∞ (c.gluedMetricOperator L) (complexPairToRealFourSpace u) ∧
      ContDiffAt ℝ ∞ (c.gluedLogVolume L) (complexPairToRealFourSpace u) ∧ (c.gluedStructureMap L (complexPairToRealFourSpace u)).IsInvertible ∧
      (∀ w, w ≠ 0 → 0 < ⟪c.gluedMetricOperator L (complexPairToRealFourSpace u) w, w⟫) ∧
      √(c.gluedMetricOperator L (complexPairToRealFourSpace u)).det * |(c.gluedStructureMap L (complexPairToRealFourSpace u)).det| ≤
        2000 * (C + 1) ^ 2 * Real.exp C * Real.exp (c.potential (scaleParameter c L) u)) ∧
      (IsSelfAdjoint (c.gluedMetricOperator L (complexPairToRealFourSpace u)) ∧ Commute complexStructureCLM (c.gluedMetricOperator L (complexPairToRealFourSpace u))) ∧
      complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators := by
    intro u hu
    obtain ⟨Φ, hΦ⟩ := hL u hu
    have hε' : C * Real.exp (-(errorZoneDepth L / 4)) ≤ 1 / (2 * C) := hε.le
    exact ⟨contDiffAt_glued_and_volume_le_of_controlledChart hΦ hC1 (by positivity) hε',
      gluedMetricOperator_isSelfAdjoint_and_commute (isSmoothNear_comp_realFourSpaceToComplexPair (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact smM u hu)) (hT u hu), complexSecondDeriv_mem_posDef_of_controlledChart hΦ hC1 (smM u hu)⟩
  have hU : IsOpen (realFourSpaceToComplexPair ⁻¹' c.potentialDomain (scaleParameter c L)) := hRo.preimage contDiff_realFourSpaceToComplexPair.continuous
  have ptx : ∀ x ∈ realFourSpaceToComplexPair ⁻¹' c.potentialDomain (scaleParameter c L), ContDiffAt ℝ ∞ (c.gluedStructureMap L) x ∧ ContDiffAt ℝ ∞ (c.gluedMetricOperator L) x ∧
      ContDiffAt ℝ ∞ (c.gluedLogVolume L) x ∧ (c.gluedStructureMap L x).IsInvertible ∧ c.gluedMetricOperator L x ∈ posDefOperators := by
    intro x hx
    obtain ⟨⟨g1, g2, g3, hinv, hpos, -⟩, ⟨hsa, -⟩, -⟩ := pt _ hx
    rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at g1 g2 g3 hinv hpos hsa
    exact ⟨g1, g2, g3, hinv, inner_apply_eq_of_isSelfAdjoint hsa, hpos⟩
  refine ⟨(Fact.out : FrameOfMetricCalculus).frameOfMetric_isSmoothOn hU (fun x hx => (ptx x hx).1.contDiffWithinAt)
    (fun x hx => (ptx x hx).2.1.contDiffWithinAt) (fun x hx => ⟨(ptx x hx).2.2.2.1, (ptx x hx).2.2.2.2⟩),
    fun x hx => (ptx x hx).2.2.1.contDiffWithinAt, ?_⟩
  intro u hu
  obtain ⟨⟨-, -, -, hinv, hpos, hvol⟩, ⟨hsa, hcm⟩, hlev⟩ := pt u hu
  have hP : c.gluedMetricOperator L (complexPairToRealFourSpace u) ∈ posDefOperators := ⟨inner_apply_eq_of_isSelfAdjoint hsa, hpos⟩
  refine ⟨hlev, ⟨hP, apply_complexStructure_of_commute_complexStructureCLM hcm⟩, hinv, ?_, ?_⟩
  · have := ((Fact.out : FrameOfMetricCalculus).isInvertible_frameOfMetric (θ := c.gluedStructureMap L) (H := c.gluedMetricOperator L) hinv hP).2.2
    show (frameOfMetric (c.gluedStructureMap L) (c.gluedMetricOperator L)).volumeDensity (complexPairToRealFourSpace u) ≤ _
    rw [this]; exact hvol
  · intro hz
    have hbp : ∀ D, c.modelBlendWeight L D (complexPairToRealFourSpace u) = 0 := by
      intro D; unfold ConstantChoice.modelBlendWeight; rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; apply Real.smoothTransition.zero_of_nonpos
      rw [sub_nonpos, div_le_iff₀ hbpos]; linarith [hz D]
    have h1 : c.gluedStructureMap L (complexPairToRealFourSpace u) = 1 := by simp [ConstantChoice.gluedStructureMap, hbp]
    have h2 : c.gluedMetricOperator L (complexPairToRealFourSpace u) = complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) := by simp [ConstantChoice.gluedMetricOperator, hbp]
    refine ⟨?_, by simp [ConstantChoice.gluedLogVolume, hbp]⟩
    show (c.gluedStructureMap L (complexPairToRealFourSpace u)).inverse ∘L inverseSqrt (c.gluedMetricOperator L (complexPairToRealFourSpace u)) = inverseSqrt (complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u))
    have hi1 : (1 : RealFourSpace →L[ℝ] RealFourSpace).inverse = 1 := ContinuousLinearMap.inverse_id
    rw [h1, h2, hi1]; rfl

instance instFactGluedFrameSmoothOnPotentialDomain
    [Fact ExistsChartEverywhere] [Fact PotentialsSmooth] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus]
    [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact OrthogonalComplexStructureFacts] : Fact GluedFrameSmoothOnPotentialDomain := ⟨gluedFrameSmoothOnPotentialDomain⟩

end MonopoleEquations.BubbleGluing
