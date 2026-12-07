import MonopoleEquations.APrioriEstimates.CutoffResidualBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

namespace IntegralEstimateHypotheses
variable {S : ConformalStructureData B} {Ω Y : Set X} {ζ lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)}
  {C j R K₁ W ε v δ₁ δ δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} {c : Configuration 𝒜 2 2 RepresentationSpace}
  (H : IntegralEstimateHypotheses S Ω Y ζ lam Xp C j R K₁ W ε v δ₁ δ δ₀ n c)
include H

theorem integral_localize [Fact AtlasPropertiesHold] (u : X → ℝ) : S.metric.frameGeometry.integral (𝒜.localize u) = ∫ p, u p ∂S.metric.frameGeometry.frameVolumeMeasure := by
  unfold OrthonormalFrameMetric.integral; rw [(finiteAtlas_properties 𝒜).globalize_localize]

theorem integral_localize_stepCutoff_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] :
    S.metric.frameGeometry.integral (𝒜.localize fun p => stepCutoff (j + 3) (S.depth p)) ≤ C := by
  have hM := frameGeometry_integralProperties (B := B) S
  have := hM.isFiniteMeasure_volume
  have hj := H.level_add_ten_le_maxDepth
  have hF : MeasurableSet {p | S.depth p ≤ j + 4} := (isClosed_le H.continuous_depth continuous_const).measurableSet
  have hint : Integrable (fun p => stepCutoff (j + 3) (S.depth p)) S.metric.frameGeometry.frameVolumeMeasure := by
    have := hM.integrable_globalize ((finiteAtlas_properties 𝒜).continuous_localize (H.continuous_stepCutoff_depth (j + 3)))
    rwa [(finiteAtlas_properties 𝒜).globalize_localize] at this
  rw [H.integral_localize]
  calc ∫ p, stepCutoff (j + 3) (S.depth p) ∂S.metric.frameGeometry.frameVolumeMeasure ≤ ∫ p, {p | S.depth p ≤ j + 4}.indicator 1 p ∂S.metric.frameGeometry.frameVolumeMeasure := by
        refine integral_mono hint ((integrable_const (1 : ℝ)).indicator hF) fun p => ?_
        by_cases h : S.depth p ≤ j + 4
        · rw [indicator_of_mem (show p ∈ {p | S.depth p ≤ j + 4} from h)]; exact stepCutoff_le_one _ _
        · rw [indicator_of_notMem (show p ∉ {p | S.depth p ≤ j + 4} from h), stepCutoff_eq_zero_of_add_one_le (by linarith)]
    _ = S.metric.frameGeometry.frameVolumeMeasure.real {p | S.depth p ≤ j + 4} := integral_indicator_one hF
    _ ≤ S.metric.frameGeometry.frameVolumeMeasure.real Y :=
        measureReal_mono (fun p hp => H.mem_boundedDepthSet_of_depth_le (le_trans hp (by linarith))) (measure_ne_top _ _)
    _ ≤ C := H.aPrioriHypotheses.quantitativeControl.volume_le

theorem isContinuous_mul_unitaryGaugeNormSqDensity [Fact ScalarsCurrentsChartIndependent] {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (hugf : S.IsUnitaryGaugeOver c {p | 0 < S.depth p} δ₀ α φ) {u : X → ℝ} (hu : Continuous u)
    (hts : tsupport u ⊆ {p | 0 < S.depth p}) : 𝒜.IsContinuous fun a x => 𝒜.localize u a x * S.unitaryGaugeNormSqDensity α φ a x := by
  obtain ⟨hα2, hφ2, hB2, -⟩ :=
    ((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n H.tube X 𝒜 B S Ω H.admissible).2 c _ α φ H.isSmoothConfiguration H.isOpen_setOf_depth_pos H.setOf_depth_pos_subset_domain hugf |>.1 u hu hts
  exact isContinuous_congr (isContinuous_add (isContinuous_add hα2 hB2) hφ2) fun a x => by simp only [ConformalStructureData.unitaryGaugeNormSqDensity]; ring

theorem tsupport_smoothStepUp_add_one_depth_subset (b : ℝ) (hb : 0 ≤ b) : tsupport (fun p => smoothStepUp (b + 1) (S.depth p)) ⊆ {p | 0 < S.depth p} :=
  (tsupport_subset_of_isClosed (isClosed_le continuous_const H.continuous_depth) (F := {p | b + 3 / 4 ≤ S.depth p}) fun p hp => by
    by_contra h
    exact hp (smoothStepUp_eq_zero_of_le_sub (by simp only [mem_ofPred_eq, not_le] at h; linarith))).trans
    fun p hp => by simp only [mem_ofPred_eq] at hp ⊢; linarith

theorem weightedIntegral_sqResidual_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact ScalarsCurrentsChartIndependent] [Fact SeedAndUnitaryGaugeReduction] [Fact CutoffInterpolationResidualBound]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties] {c' : Configuration 𝒜 2 2 RepresentationSpace} {α : Fin 𝒜.numCharts → GaugePotential 2 2}
    {φ : 𝒜.LocalFamily RepresentationSpace} (hugf : S.IsUnitaryGaugeOver c {p | 0 < S.depth p} δ₀ α φ)
    (hugsol : ∀ a, IsUnitaryGaugeSolution (S.metric.frame a) (𝒜.chartTargetOver {p | 0 < S.depth p} a) (𝒜.localize S.conformalFactor a) (𝒜.localize lam a) (α a) (φ a))
    (hsmall : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a, ‖φ a x‖ < δ) (hcfg : S.metric.IsSmoothConfiguration c')
    (heq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a x = 1 →
      c'.potential a x = c.potential a x ∧ c'.matterField a x = c.matterField a x)
    (hloc : ∀ a, ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver {p | 0 < S.depth p} a)).IsLocallyGaugeEquivalent
        (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • α a y)
        fun y => firstRepBasePointAtOne + 𝒜.localize (fun p => stepCutoff (j + 1) (S.depth p)) a y • φ a y)
    {KZ : ℝ} (hKZ : 0 ≤ KZ)
    (hZ : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 1 ≤ S.depth p ∧ S.depth p ≤ j + 3} a, ‖α a x‖ ≤ KZ)
    (hδP : δ₁ ≤ residualBoundScale) {cs : ℝ} (hcs0 : 0 ≤ cs) (hcs : ∀ t, |deriv Real.smoothTransition t| ≤ cs) :
    S.weightedIntegral (fun p => stepCutoff (j + 3) (S.depth p) * ζ p ^ 2) (S.sqResidual c') ≤
      2 * ε + (8 + 3 * residualBoundConstant ^ 2 * (cs + KZ + 1) ^ 2 + ‖diagonalImagUnit‖ ^ 2) * ε ^ 2 * C +
      3 * residualBoundConstant ^ 2 * (cs + KZ + 1) ^ 2 * S.weightedIntegral (fun p => smoothStepUp (j + 1) (S.depth p)) (S.unitaryGaugeNormSqDensity α φ) := by
  obtain ⟨om, homc, homi, hom⟩ := H.aPrioriHypotheses.isInteriorPerturbation.exists_small_bound
  have hM := frameGeometry_integralProperties (B := B) S
  have hj := H.two_le_order
  set Q := 3 * residualBoundConstant ^ 2 * (cs + KZ + 1) ^ 2 with hQ
  set K := 8 + Q + ‖diagonalImagUnit‖ ^ 2 with hK
  have hL : 𝒜.IsContinuous fun a x => 𝒜.localize (fun p => stepCutoff (j + 3) (S.depth p) * ζ p ^ 2) a x * S.sqResidual c' a x :=
    (((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n H.tube X 𝒜 B S Ω H.admissible).1 c' hcfg).2.2 _
      ((H.continuous_stepCutoff_depth _).mul (H.continuous_weight.pow 2)) (H.tsupport_stepCutoff_mul_weight_sq_subset_domain _) |>.2.1
  have hU2 := H.isContinuous_mul_unitaryGaugeNormSqDensity hugf (H.continuous_smoothStepUp_depth (j + 1)) (H.tsupport_smoothStepUp_add_one_depth_subset j (by linarith))
  have hom2 : 𝒜.IsContinuous (𝒜.localize fun p => om p ^ 2) := (finiteAtlas_properties 𝒜).continuous_localize (homc.pow 2)
  have hχc : 𝒜.IsContinuous (𝒜.localize fun p => stepCutoff (j + 3) (S.depth p)) := (finiteAtlas_properties 𝒜).continuous_localize (H.continuous_stepCutoff_depth _)
  have h2 := isContinuous_const_mul 2 hom2
  have h3 := isContinuous_const_mul (K * ε ^ 2) hχc
  have h4 := isContinuous_const_mul Q hU2
  have h1 := hM.integral_mono hL (isContinuous_add (isContinuous_add h2 h3) h4)
    (H.cutoff_mul_sqResidual_le hugsol hsmall hcfg heq hloc hKZ hZ hδP hcs0 hcs hom)
  rw [hM.integral_add (isContinuous_add h2 h3) h4, hM.integral_add h2 h3, hM.integral_const_mul, hM.integral_const_mul,
    hM.integral_const_mul] at h1
  have e1 : S.metric.frameGeometry.integral (𝒜.localize fun p => om p ^ 2) ≤ ε := by rw [H.integral_localize]; exact homi
  have e2 := H.integral_localize_stepCutoff_le
  have hKε : 0 ≤ K * ε ^ 2 := by have := residualBoundConstant_pos; positivity
  unfold ConformalStructureData.weightedIntegral
  nlinarith

theorem tsupport_smoothStepUp_one_depth_subset : tsupport (fun p => smoothStepUp 1 (S.depth p)) ⊆ {p | 0 < S.depth p} := by
  have := H.tsupport_smoothStepUp_add_one_depth_subset 0 le_rfl; simpa using this

theorem weightedIntegral_distSeedOrbit_sq_le_of_isUnitaryGauge [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact ScalarsCurrentsChartIndependent] {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (hugf : S.IsUnitaryGaugeOver c {p | 0 < S.depth p} δ₀ α φ) :
    S.weightedIntegral (fun p => smoothStepUp 1 (S.depth p)) (fun a x => distSeedOrbit (c.matterField a x) ^ 2) ≤ S.weightedIntegral (fun p => smoothStepUp 1 (S.depth p)) (S.unitaryGaugeNormSqDensity α φ) := by
  have hM := frameGeometry_integralProperties (B := B) S
  have hL := ((((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n H.tube X 𝒜 B S Ω H.admissible).1 c H.isSmoothConfiguration).2.2 _ (H.continuous_smoothStepUp_depth 1)
    (H.tsupport_smoothStepUp_one_depth_subset.trans H.setOf_depth_pos_subset_domain)).2.2.1
  refine hM.integral_mono hL (H.isContinuous_mul_unitaryGaugeNormSqDensity hugf (H.continuous_smoothStepUp_depth 1) H.tsupport_smoothStepUp_one_depth_subset) fun a x hx => ?_
  show smoothStepUp 1 (S.depth ((𝒜.chart a).symm x)) * distSeedOrbit (c.matterField a x) ^ 2 ≤ smoothStepUp 1 (S.depth ((𝒜.chart a).symm x)) * S.unitaryGaugeNormSqDensity α φ a x
  rcases lt_or_ge 0 (S.depth ((𝒜.chart a).symm x)) with h | h
  · rw [← (hugf.norm_lt_and_norm_eq_distSeedOrbit a x ⟨hx, h⟩).2]
    refine mul_le_mul_of_nonneg_left ?_ (smoothStepUp_nonneg _ _)
    unfold ConformalStructureData.unitaryGaugeNormSqDensity; nlinarith [sq_nonneg ‖α a x‖, sq_nonneg ‖seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x‖]
  · rw [smoothStepUp_eq_zero_of_le_sub (by linarith)]; simp

theorem weightedIntegral_localDefectDensity_nonneg_and_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact ScalarsCurrentsChartIndependent] [Fact SeedOrbitPolynomialBound] :
    0 ≤ S.weightedIntegral (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) (S.localDefectDensity c) ∧
    S.weightedIntegral (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) (S.localDefectDensity c) ≤ S.cutoffDefectEnergy ζ (fun p => stepCutoff j (S.depth p)) c := by
  have hM := frameGeometry_integralProperties (B := B) S
  have h1 := ((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n H.tube X 𝒜 B S Ω H.admissible).1 c H.isSmoothConfiguration
  have hu := fun b => (H.continuous_stepCutoff_depth b).mul (H.continuous_weight.pow 2)
  have hj := H.two_le_order
  refine ⟨hM.integral_nonneg fun a x _ => mul_nonneg (mul_nonneg (stepCutoff_nonneg _ _) (sq_nonneg _))
    (localDefectDensity_nonneg _ _ _ _), ?_⟩
  unfold ConformalStructureData.cutoffDefectEnergy
  have e1 : S.weightedIntegral (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) (S.localDefectDensity c) ≤
      S.weightedIntegral (fun p => stepCutoff j (S.depth p) * ζ p ^ 2) (S.localDefectDensity c) :=
    hM.integral_mono (h1.2.2 _ (hu 2) (H.tsupport_stepCutoff_mul_weight_sq_subset_domain 2)).1 (h1.2.2 _ (hu j) (H.tsupport_stepCutoff_mul_weight_sq_subset_domain j)).1 fun a x _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (stepCutoff_mono hj) (sq_nonneg _))
        (localDefectDensity_nonneg _ _ _ _)
  have e2 : 0 ≤ S.weightedIntegral (fun p => stepCutoff j (S.depth p)) (S.antiSelfDualFieldStrengthSq c) :=
    hM.integral_nonneg fun a x _ => mul_nonneg (stepCutoff_nonneg _ _) (sq_nonneg _)
  linarith

end IntegralEstimateHypotheses
end

end LocalIntegralEstimate
end MonopoleEquations
