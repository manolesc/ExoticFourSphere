import MonopoleEquations.APrioriEstimates.ExponentialDecayPointwiseBounds
open scoped RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ExponentialDecayWeight
open CutoffFieldDivergence

theorem hasAssociatedBundleCocycles [h : Fact HasAssociatedBundleCocycles] : HasAssociatedBundleCocycles := h.out

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isVectorFieldOn_currents_of_isUnitaryGaugeSolution [Fact DivergenceCurrentCoercivity] [Fact SelfDualCurrentDivergenceBound] [Fact ScalarsCurrentsChartIndependent] [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] [Fact HasAssociatedBundleCocycles]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {δ₀ δ : ℝ} {n} (hT : OrbitTubularNeighborhood δ₀ n) {S : ConformalStructureData B} {Ω : Set X} (hS : S.Admissible Ω) {c lam α φ}
    (hz : S.IsUnitaryGaugeSolutionOnPositive c lam δ₀ δ α φ) :
    IsVectorFieldOn S.metric.frameGeometry {p | 0 < S.depth p} (sourceCurrentFamily α φ) ∧ IsVectorFieldOn S.metric.frameGeometry {p | 0 < S.depth p} (nonlinearCurrentFamily S α φ) ∧
      IsVectorFieldOn S.metric.frameGeometry {p | 0 < S.depth p} (gradNormSqFamily S φ) := by
  obtain ⟨_, -, _, -, _, -, hD⟩ := (Fact.out : DivergenceCurrentCoercivity)
  obtain ⟨_, -, _, -, _, -, hW⟩ := (Fact.out : SelfDualCurrentDivergenceBound)
  have hO : IsOpen {p | 0 < S.depth p} := isOpen_lt continuous_const hS.contMDiff_depth.continuous
  have hc := (((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n hT X 𝒜 B S Ω hS).2 c _ α φ hz.isSmoothConfiguration hO (setOf_depth_pos_subset_of_admissible hS) hz.isUnitaryGauge).2
  refine ⟨⟨fun a => (hD _ _ _ _ _ _ (hz.isUnitaryGaugeSolution a)).1, fun a b x hx => (hc a b x hx).1⟩,
    ⟨fun a => (hW _ _ _ _ _ _ (hz.isUnitaryGaugeSolution a)).1, fun a b x hx => ?_⟩, ?_⟩
  · simp only [nonlinearCurrentFamily, localize_transition S.conformalFactor hx.1]
    exact (hc a b x hx).2 _
  · refine isVectorFieldOn_covariantDeriv S.metric.frameGeometry hO (fun a => (hz.isUnitaryGauge.isUnitaryGauge a).contDiffOn_spinor.norm_sq ℝ) fun a b x hx => ?_
    have hv := (hasAssociatedBundleCocycles (B := B) (TransitionCocycle.trivial 𝒜 ℝ) (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)).positiveActionCocycle_isOrthogonalCocycle
    rw [(hz.isUnitaryGauge.apply_eq_cocycle_apply_transition a b x hx).1, hv.norm_apply_eq a b x hx.1]

theorem integral_stepCutoff_depth_le_of_quantitativeControl [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] {C : ℝ} {S : ConformalStructureData B} {Ω Y : Set X} {ζ : X → ℝ} {R W ε v : ℝ}
    (h : S.QuantitativeControl Ω Y ζ C R W ε v) : S.metric.frameGeometry.integral (𝒜.localize fun p => stepCutoff (R - 2) (S.depth p)) ≤ |C| := by
  have hM := integralPropertiesHold S.metric.frameGeometry
  have := hM.isFiniteMeasure_volume
  have hτ := h.qualitative.contMDiff_depth.continuous
  have hm : MeasurableSet {p | S.depth p ≤ R} := (isClosed_le hτ continuous_const).measurableSet
  rw [OrthonormalFrameMetric.integral, (atlasPropertiesHold 𝒜).globalize_localize]
  calc ∫ p, stepCutoff (R - 2) (S.depth p) ∂S.metric.frameGeometry.frameVolumeMeasure
      ≤ ∫ p, {p | S.depth p ≤ R}.indicator (fun _ => (1 : ℝ)) p ∂S.metric.frameGeometry.frameVolumeMeasure := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => stepCutoff_nonneg _ _)
          ((integrable_const _).indicator hm) (Filter.Eventually.of_forall fun p => ?_)
        by_cases hp : S.depth p ≤ R
        · simp only [indicator_of_mem (show p ∈ {p | S.depth p ≤ R} from hp)]; exact stepCutoff_le_one _ _
        · simp only [indicator_of_notMem (show p ∉ {p | S.depth p ≤ R} from hp)]
          exact (stepCutoff_eq_zero (by linarith [not_le.1 hp])).le
    _ = (S.metric.frameGeometry.frameVolumeMeasure {p | S.depth p ≤ R}).toReal := by
        rw [integral_indicator hm]; simp [Measure.real]
    _ ≤ (S.metric.frameGeometry.frameVolumeMeasure Y).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h.sublevel_subset)
    _ ≤ |C| := h.volume_le.trans (le_abs_self C)

theorem weighted_le_of_pointwise_estimates {m0 L A κ' E1 E2 χ ud U p2 up wn c ε D : ℝ} (hm0 : 0 < m0) (hL : 0 < L)
    (hκ : L * κ' ≤ m0 / 2) (hp : 0 ≤ p2) (hU : p2 ≤ U) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : ud ^ 2 ≤ A * wn + κ' * χ ^ 2) (h2 : χ ^ 2 ≤ E2) (h3 : E1 * up ≤ χ ^ 2)
    (h : m0 * (χ ^ 2 * U) ≤ D + L * (ud ^ 2 * p2 + (χ * c * ε) ^ 2)) :
    m0 / 2 * E1 * (up * U) ≤ D + L * A * (wn * p2) + L * E2 * ε ^ 2 * c := by
  have hU0 : 0 ≤ U := hp.trans hU
  have a1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ L * p2 by positivity)
  have a2 : L * κ' * (χ ^ 2 * p2) ≤ m0 / 2 * (χ ^ 2 * U) :=
    mul_le_mul hκ (mul_le_mul_of_nonneg_left hU (sq_nonneg _)) (by positivity) (by positivity)
  have a3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ m0 / 2 * U by positivity)
  have a4 : χ ^ 2 * c ^ 2 ≤ E2 * c := mul_le_mul h2 (by nlinarith) (sq_nonneg _) ((sq_nonneg _).trans h2)
  have a5 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ L * ε ^ 2 by positivity)
  linarith

end ExponentialDecayWeight
open ExponentialDecayWeight CutoffFieldDivergence

set_option maxHeartbeats 800000 in
theorem exponentialDecayInPinnedSet [Fact DivergenceCurrentCoercivity] [Fact SelfDualCurrentDivergenceBound] [Fact NormSqDivCovariantDerivLowerBound] [Fact ScalarsCurrentsChartIndependent] [Fact ChartBoundsImplyCurvatureBounds]
    [Fact SeedAndUnitaryGaugeReduction] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact ScalarIdentities]
    [Fact IntegralDivergenceEqZero] [Fact LocalIsometryNaturality] [Fact HasAssociatedBundleCocycles] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ExponentialDecayInPinnedSet := by
  intro δ₀ n hT C
  obtain ⟨δ, hδ, m0, hm0, L, hL, K₁, Λ, s, hk⟩ := exists_weighted_normSq_le_divergence_terms C
  obtain ⟨cs, hcs0, hcs⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ > 0, κ ≤ 1 ∧ L * (2 * (κ * (1 + cs)) ^ 2) ≤ m0 / 2 := by
    refine ⟨min 1 (m0 / 2 / (L * (2 * (1 + cs) ^ 2))), by positivity, min_le_left _ _, ?_⟩
    have h1 := min_le_left 1 (m0 / 2 / (L * (2 * (1 + cs) ^ 2)))
    have h2 := min_le_right 1 (m0 / 2 / (L * (2 * (1 + cs) ^ 2)))
    have h0 : 0 < min 1 (m0 / 2 / (L * (2 * (1 + cs) ^ 2))) := by positivity
    generalize min 1 (m0 / 2 / (L * (2 * (1 + cs) ^ 2))) = κ at *
    rw [le_div_iff₀ (by positivity)] at h2
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ κ * (L * (2 * (1 + cs) ^ 2)) by positivity)
    linarith
  obtain ⟨A, hA0, eA⟩ : ∃ A > 0, A = 2 * (4 * cs * Real.exp 1) ^ 2 := ⟨_, by positivity, rfl⟩
  refine ⟨δ, hδ, 2 * κ, by positivity, K₁, 2 / m0 * (L * A + L * Real.exp 2 * |C|), by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω Y ζ R W ε v hA hε j lam c α φ hj hR hεδ hl hz i hi hij
  have hM := integralPropertiesHold S.metric.frameGeometry
  have hτ := hA.qualitative.contMDiff_depth
  have hO : IsOpen {p | 0 < S.depth p} := isOpen_lt continuous_const hτ.continuous
  obtain ⟨c1, c2, c3⟩ := isVectorFieldOn_currents_of_isUnitaryGaugeSolution hT hA.qualitative hz
  have s1 : tsupport (fun p => exponentialWeight κ i (S.depth p) ^ 2) ⊆ {p | 0 < S.depth p} :=
    tsupport_comp_subset_setOf_pos (u := fun t => exponentialWeight κ i t ^ 2) hτ.continuous fun t ht => by
      rw [exponentialWeight_eq_zero κ i (by linarith)]; simp
  have s2 : tsupport (fun p => (exponentialWeight κ i (S.depth p) * stepCutoff (R - 2) (S.depth p)) ^ 2) ⊆ {p | 0 < S.depth p} :=
    tsupport_comp_subset_setOf_pos (u := fun t => (exponentialWeight κ i t * stepCutoff (R - 2) t) ^ 2) hτ.continuous fun t ht => by
      rw [exponentialWeight_eq_zero κ i (by linarith)]; simp
  have m1 := ((contDiff_exponentialWeight κ i).pow 2).contMDiff.comp hτ
  have m2 := (((contDiff_exponentialWeight κ i).mul (contDiff_stepCutoff (R - 2))).pow 2).contMDiff.comp hτ
  obtain ⟨f1, i1⟩ := isContinuous_divergenceSmul_and_integral_eq_zero S.metric.frameGeometry hO m1 s1 c1
  obtain ⟨f2, i2⟩ := isContinuous_divergenceSmul_and_integral_eq_zero S.metric.frameGeometry hO m2 s2 c2
  obtain ⟨f3, i3⟩ := isContinuous_divergenceSmul_and_integral_eq_zero S.metric.frameGeometry hO m1 s1 c3
  have hc := (((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n hT X 𝒜 B S Ω hA.qualitative).2 c _ α φ hz.isSmoothConfiguration hO (setOf_depth_pos_subset_of_admissible hA.qualitative) hz.isUnitaryGauge).1
  obtain ⟨u1, u2, u3, -⟩ := hc (fun p => smoothStepUp (i + 1 / 4) (S.depth p))
    ((contDiff_smoothStepUp _).continuous.comp hτ.continuous)
    (tsupport_comp_subset_setOf_pos hτ.continuous fun t ht => smoothStepUp_eq_zero (by linarith))
  obtain ⟨-, f4, -⟩ := hc (fun p => smoothWindow (1 / 2) 1 (S.depth p) ^ 2)
    (((((contDiff_smoothStepUp (1 / 2)).continuous.mul ((contDiff_smoothStepUp (-1)).continuous.comp continuous_neg))).pow 2).comp
      hτ.continuous)
    (tsupport_comp_subset_setOf_pos (u := fun t => smoothWindow (1 / 2) 1 t ^ 2) hτ.continuous fun t ht => by
      rw [smoothWindow, smoothStepUp_eq_zero (by linarith)]; simp)
  have f5 := (atlasPropertiesHold 𝒜).continuous_localize ((contDiff_stepCutoff (R - 2)).continuous.comp hτ.continuous)
  have f0 : 𝒜.IsContinuous fun a x => 𝒜.localize (fun p => smoothStepUp (i + 1 / 4) (S.depth p)) a x * S.unitaryGaugeNormSqDensity α φ a x := by
    simpa only [ConformalStructureData.unitaryGaugeNormSqDensity, mul_add] using isContinuous_add (isContinuous_add u1 u3) u2
  have g1 := isContinuous_const_mul (-1) f1
  have g2 := isContinuous_const_mul Λ f2
  have g3 := isContinuous_const_mul s f3
  have hcontLA := isContinuous_const_mul (L * A) f4
  have g5 := isContinuous_const_mul (L * Real.exp (2 * κ * (i + 1)) * ε ^ 2) f5
  have main := hM.integral_mono (isContinuous_const_mul (m0 / 2 * Real.exp (2 * κ * i)) f0)
    (isContinuous_add (isContinuous_add (isContinuous_add (isContinuous_add g1 g2) g3) hcontLA) g5) (fun a x hx => by
      by_cases h : x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a
      · have h1 := hk X 𝒜 B S Ω Y ζ R W ε v hA hε j δ₀ lam c α φ hεδ hl hz (exponentialWeight κ i) (exponentialWeightDeriv κ i)
          (hasDerivAt_exponentialWeight κ i) (exponentialWeight_nonneg κ i) (fun t ht => exponentialWeightDeriv_eq_zero_of_add_one_le κ hi (by linarith)) a x h
        rw [← neg_one_mul] at h1
        refine weighted_le_of_pointwise_estimates hm0 hL hκ2 (sq_nonneg _) ?_ (stepCutoff_nonneg _ _) (stepCutoff_le_one _ _)
          (eA ▸ exponentialWeightDeriv_sq_le hcs hκ.le hκ1 hi _) (exponentialWeight_sq_le_exp hκ.le _ _) (exp_mul_smoothStepUp_le_exponentialWeight_sq hκ.le hi _) h1
        simp only [ConformalStructureData.unitaryGaugeNormSqDensity]
        exact le_add_of_nonneg_left (by positivity)
      · have h0 : S.depth ((𝒜.chart a).symm x) ≤ 0 := not_lt.1 fun h' => h ⟨hx, h'⟩
        have e0 : 𝒜.localize (fun p => smoothStepUp (i + 1 / 4) (S.depth p)) a x = 0 := smoothStepUp_eq_zero (by linarith)
        have e1 : 0 ≤ 𝒜.localize (fun p => smoothWindow (1 / 2) 1 (S.depth p) ^ 2) a x := sq_nonneg _
        have e2 : 0 ≤ 𝒜.localize (stepCutoff (R - 2) ∘ S.depth) a x := stepCutoff_nonneg _ _
        have z1 := divergenceSmul_eq_zero_of_not_mem_chartTargetOver S.metric.frameGeometry (sourceCurrentFamily α φ) s1 hx h
        have z2 := divergenceSmul_eq_zero_of_not_mem_chartTargetOver S.metric.frameGeometry (nonlinearCurrentFamily S α φ) s2 hx h
        have z3 := divergenceSmul_eq_zero_of_not_mem_chartTargetOver S.metric.frameGeometry (gradNormSqFamily S φ) s1 hx h
        erw [e0, z1, z2, z3]
        simp only [mul_zero, zero_mul, zero_add]
        positivity)
  rw [hM.integral_add (isContinuous_add (isContinuous_add (isContinuous_add g1 g2) g3) hcontLA) g5,
    hM.integral_add (isContinuous_add (isContinuous_add g1 g2) g3) hcontLA, hM.integral_add (isContinuous_add g1 g2) g3, hM.integral_add g1 g2]
    at main
  simp only [hM.integral_const_mul] at main
  rw [i1, i2, i3] at main
  have hv := integral_stepCutoff_depth_le_of_quantitativeControl hA
  have hS0 : 0 ≤ S.windowedMatterNormSq φ := hM.integral_nonneg fun a x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change m0 / 2 * Real.exp (2 * κ * i) * S.weightedIntegral (fun p => smoothStepUp (i + 1 / 4) (S.depth p)) (S.unitaryGaugeNormSqDensity α φ) ≤
    -1 * 0 + Λ * 0 + s * 0 + L * A * S.windowedMatterNormSq φ + L * Real.exp (2 * κ * (i + 1)) * ε ^ 2 *
      S.metric.frameGeometry.integral (𝒜.localize fun p => stepCutoff (R - 2) (S.depth p)) at main
  have x1 : Real.exp (-(2 * κ) * i) * Real.exp (2 * κ * i) = 1 := by
    rw [← Real.exp_add]; simp
  have x2 : Real.exp (-(2 * κ) * i) * Real.exp (2 * κ * (i + 1)) ≤ Real.exp 2 * Real.exp (2 * κ * j) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have y1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ L * Real.exp (2 * κ * (i + 1)) * ε ^ 2 by positivity)
  have y2 := mul_le_mul_of_nonneg_left (main.trans (add_le_add_right y1 _)) (Real.exp_pos (-(2 * κ) * i)).le
  have y3 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ L * ε ^ 2 * |C| by positivity)
  have p1 : 0 ≤ L * Real.exp 2 * |C| * Real.exp (-(2 * κ) * i) * S.windowedMatterNormSq φ := by positivity
  have p2 : 0 ≤ L * A * Real.exp (2 * κ * j) * ε ^ 2 := by positivity
  generalize S.weightedIntegral (fun p => smoothStepUp (i + 1 / 4) (S.depth p)) (S.unitaryGaugeNormSqDensity α φ) = I at *
  have y4 : m0 / 2 * I = Real.exp (-(2 * κ) * i) * (m0 / 2 * Real.exp (2 * κ * i) * I) := by
    linear_combination -(m0 / 2 * I) * x1
  have y5 : m0 / 2 * I ≤ (L * A + L * Real.exp 2 * |C|) *
      (Real.exp (-(2 * κ) * i) * S.windowedMatterNormSq φ + Real.exp (2 * κ * j) * ε ^ 2) := by linarith
  have y6 := mul_le_mul_of_nonneg_left y5 (show 0 ≤ 2 / m0 by positivity)
  rw [← mul_assoc, show 2 / m0 * (m0 / 2) = 1 by field_simp, one_mul] at y6
  linarith

instance instFactExponentialDecayInPinnedSet
    [Fact DivergenceCurrentCoercivity] [Fact SelfDualCurrentDivergenceBound] [Fact NormSqDivCovariantDerivLowerBound] [Fact ScalarsCurrentsChartIndependent] [Fact ChartBoundsImplyCurvatureBounds]
    [Fact SeedAndUnitaryGaugeReduction] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact ScalarIdentities]
    [Fact IntegralDivergenceEqZero] [Fact LocalIsometryNaturality] [Fact HasAssociatedBundleCocycles] [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact ExponentialDecayInPinnedSet := ⟨exponentialDecayInPinnedSet⟩

end MonopoleEquations
