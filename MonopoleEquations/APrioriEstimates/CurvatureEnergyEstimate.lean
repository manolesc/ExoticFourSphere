import MonopoleEquations.APrioriEstimates.CurrentEstimatePointwiseBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CouplingWeightedCurrentEstimate
open CutoffEnergyDensityEstimate

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem integral_couplingWeightedDensitySum_eq_sum [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] (M : CompatibleMetric B) (hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential 2 2}
    (hA : M.IsConnection A) : 𝒜.IsContinuous (fun a x => couplingWeightedDensitySum (fieldStrength (M.frame a) (A a) x)) ∧
      M.frameGeometry.integral (fun a x => couplingWeightedDensitySum (fieldStrength (M.frame a) (A a) x)) =
        ∑ f, (firstRepCouplings f)⁻¹ * (8 * Real.pi ^ 2 * M.topologicalCharge f A) := by
  have hM : M.frameGeometry.IntegralProperties := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  have h := ((‹Fact HasSmoothOperations›).out M firstRepCouplings hP).isContinuous_topologicalChargeDensity hA
  have e : (fun a x => couplingWeightedDensitySum (fieldStrength (M.frame a) (A a) x)) =
      fun a x => ∑ f, (firstRepCouplings f)⁻¹ * topologicalChargeDensity f (fieldStrength (M.frame a) (A a) x) := by
    funext a x; unfold couplingWeightedDensitySum; exact Finset.sum_congr rfl fun f _ => div_eq_inv_mul _ _
  rw [e]
  refine ⟨⟨fun a b x hx => Finset.sum_congr rfl fun f _ => congrArg _ ((h f).1 a b x hx),
    fun a => continuousOn_finsetSum _ fun f _ => continuousOn_const.mul ((h f).2 a)⟩, ?_⟩
  rw [hM.integral_finset_sum Finset.univ (f := fun f a x => (firstRepCouplings f)⁻¹ * topologicalChargeDensity f (fieldStrength (M.frame a) (A a) x))
    fun f _ => isContinuous_const_mul _ (h f)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hM.integral_const_mul]
  have hpi : (8 * Real.pi ^ 2) ≠ 0 := by positivity
  unfold CompatibleMetric.topologicalCharge
  rw [mul_div_cancel₀ _ hpi]

theorem integral_le_of_le_indicator [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {F : 𝒜.LocalFamily ℝ} (hF : 𝒜.IsContinuous F) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {k l : ℝ}
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, F a x ≤ k * S.indicator 1 ((𝒜.chart a).symm x) + l * T.indicator 1 ((𝒜.chart a).symm x)) :
    G.integral F ≤ k * G.frameVolumeMeasure.real S + l * G.frameVolumeMeasure.real T := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hM : G.IntegralProperties := (‹Fact IntegralPropertiesHold›).out G
  have := hM.isFiniteMeasure_volume
  have i1 : Integrable (S.indicator (1 : X → ℝ)) G.frameVolumeMeasure := (integrable_const _).indicator hS
  have i2 : Integrable (T.indicator (1 : X → ℝ)) G.frameVolumeMeasure := (integrable_const _).indicator hT
  calc G.integral F ≤ ∫ p, (k * S.indicator 1 p + l * T.indicator 1 p) ∂G.frameVolumeMeasure := by
        refine integral_mono (hM.integrable_globalize hF) ((i1.const_mul k).add (i2.const_mul l)) fun p => ?_
        have := h _ _ ((𝒜.chart (𝒜.chartIndex p)).map_source (A.mem_chart_chartIndex_source p))
        rwa [(𝒜.chart (𝒜.chartIndex p)).left_inv (A.mem_chart_chartIndex_source p)] at this
    _ = _ := by
        rw [integral_add (i1.const_mul k) (i2.const_mul l), integral_const_mul, integral_const_mul,
          integral_indicator_one hS, integral_indicator_one hT]

end CouplingWeightedCurrentEstimate
open CouplingWeightedCurrentEstimate CutoffEnergyDensityEstimate

theorem curvatureEnergyEstimate_holds [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]
    [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact CutoffIntegrationByPartsIdentities] [Fact TopologicalChargeIndepConnection] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact DoubletFirstMomentNormSqDecomp]
    [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact ScalarsCurrentsChartIndependent] [Fact ReferencePotentialBounds] : DefectBoundOfSeedOutsideCutoff := by
  intro δ₀ n hT C K₀
  obtain ⟨C', -, hRef⟩ := (‹Fact ReferencePotentialBounds›).out C
  have hG : 0 ≤ sqNormBound K₀ C' := by unfold sqNormBound; positivity
  set k := estimateConstant (Real.exp (C / 2)) C K₀ (sqNormBound K₀ C') with hk
  have hk0 : 0 < k := estimateConstant_pos hG
  refine ⟨k * (1 + |C|), by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω Y ζ R W ε v hA hε0 c χ O hε1 hc hχ h01 hY hO hOs hρ hL hK
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (‹Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary›).out
  have hM : S.metric.frameGeometry.IntegralProperties := (‹Fact IntegralPropertiesHold›).out S.metric.frameGeometry
  obtain ⟨hpot, hR, hRb⟩ := hRef S hP hA.qualitative
  have hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => χ p * ζ p ^ 2) := hχ.mul (hA.contMDiff_cutoff.pow 2)
  have hs : tsupport (fun p => χ p * ζ p ^ 2) ⊆ Ω := fun p hp => by
    have h1 : p ∈ tsupport ζ := tsupport_sq_subset (tsupport_mul_subset_right hp)
    refine hA.qualitative.tsupport_cutoff_subset (subset_tsupport _ ?_)
    rw [Function.mem_support, (hA.seedCutoff_eventuallyEq_one p h1).eq_of_nhds]; exact one_ne_zero
  obtain ⟨⟨c1, i1⟩, c2, i2⟩ := integral_currentTerms_eq_zero S.metric hP hA.qualitative.isOpen hA.qualitative.normalizesImagIOn hη hs hA.qualitative.contMDiff_conformalFactor hc
  obtain ⟨c3, i3⟩ := integral_couplingWeightedDensitySum_eq_sum S.metric hP hc.isConnection
  obtain ⟨c4, i4⟩ := integral_couplingWeightedDensitySum_eq_sum S.metric hP hpot
  have hlev := (‹Fact TopologicalChargeIndepConnection›).out S.metric hP hc.isConnection hpot
  simp only [hlev] at i3
  rw [← i4] at i3
  obtain ⟨cf, -, cu⟩ := ((‹Fact ScalarsCurrentsChartIndependent›).out δ₀ n hT X 𝒜 B S Ω hA.qualitative).1 c hc
  obtain ⟨cd, cr, -⟩ := cu _ hη.continuous hs
  have cf' := isContinuous_mul (A.continuous_localize hχ.continuous) cf
  have c5 := isContinuous_add cd cf'
  have c6 := isContinuous_add (isContinuous_const_mul 12 c1) (isContinuous_const_mul (16 * Real.exp (C / 2)) c2)
  have c7 := isContinuous_const_mul 6 (isContinuous_sub c3 c4)
  have c8 := isContinuous_const_mul k cr
  have hζm : MeasurableSet {p | ζ p ≠ 1} :=
    (isOpen_ne_fun hA.contMDiff_cutoff.continuous continuous_const).measurableSet
  have H := integral_le_of_le_indicator S.metric.frameGeometry (isContinuous_sub c5 (isContinuous_add (isContinuous_sub c6 c7) c8))
    (isClosed_tsupport χ).measurableSet hζm (k := k * ε) (l := k) fun a x hx => by
      have := localDefectDensity_add_antiSelfDualFieldStrengthSq_le hT S hA hε0 hε1 hc hχ h01 hY hO hOs hρ hL hK hR hRb hx
      rw [← hk] at this
      linarith
  rw [hM.integral_sub c5 (isContinuous_add (isContinuous_sub c6 c7) c8), hM.integral_add cd cf', hM.integral_add (isContinuous_sub c6 c7) c8,
    hM.integral_sub c6 c7, hM.integral_add (isContinuous_const_mul 12 c1) (isContinuous_const_mul (16 * Real.exp (C / 2)) c2),
    hM.integral_const_mul, hM.integral_const_mul, hM.integral_const_mul, hM.integral_const_mul, hM.integral_sub c3 c4,
    i1, i2, i3] at H
  have := hM.isFiniteMeasure_volume
  have m1 : S.metric.frameGeometry.frameVolumeMeasure.real (tsupport χ) ≤ |C| :=
    ((measureReal_mono hY).trans hA.volume_le).trans (le_abs_self C)
  have m2 : S.metric.frameGeometry.frameVolumeMeasure.real {p | ζ p ≠ 1} ≤ v := hA.volume_cutoff_ne_one_le
  have hv : 0 ≤ v := measureReal_nonneg.trans m2
  have hr : 0 ≤ S.weightedIntegral (fun p => χ p * ζ p ^ 2) (S.sqResidual c) := hM.integral_nonneg fun a x _ =>
    mul_nonneg (mul_nonneg (h01 _).1 (sq_nonneg _)) (by unfold ConformalStructureData.sqResidual; positivity)
  have m3 := mul_le_mul_of_nonneg_left m1 (mul_nonneg hk0.le hε0)
  have m4 := mul_le_mul_of_nonneg_left m2 hk0.le
  have m5 : 0 ≤ k * |C| * v := by positivity
  have m6 := mul_nonneg (mul_nonneg hk0.le (abs_nonneg C)) hr
  have m7 := mul_nonneg hk0.le hε0
  unfold ConformalStructureData.cutoffDefectEnergy
  unfold ConformalStructureData.weightedIntegral at *
  linarith

instance instFactGlobalUnitaryGaugeEstimate
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]
    [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact CutoffIntegrationByPartsIdentities] [Fact TopologicalChargeIndepConnection] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact DoubletFirstMomentNormSqDecomp]
    [Fact LocalUnitaryGaugeExistsUnique] [Fact SeedAndUnitaryGaugeReduction] [Fact ScalarsCurrentsChartIndependent] [Fact ReferencePotentialBounds] : Fact DefectBoundOfSeedOutsideCutoff := ⟨curvatureEnergyEstimate_holds⟩

end MonopoleEquations
