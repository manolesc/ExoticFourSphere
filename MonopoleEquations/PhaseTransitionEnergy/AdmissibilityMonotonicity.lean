import MonopoleEquations.PhaseTransitionEnergy.ControlledNeckCharts
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace AdmissibilityMonotonicity

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem hasUniformBounds_mono {M : CompatibleMetric B} {f : X → ℝ} {C C' : ℝ} (h : M.HasUniformBounds f C) (hC : C ≤ C') : M.HasUniformBounds f C' :=
  ⟨fun p => (h.abs_le p).trans hC, fun a x hx i j k l => (h.abs_curvatureTensor_le a x hx i j k l).trans hC,
    fun a x hx => (h.norm_covariantDeriv_le a x hx).trans hC, fun a x hx => (h.abs_traceSecondCovariantDeriv_le a x hx).trans hC⟩

theorem hasPhaseTransitionCost_mono [MeasurableSpace X] {M : CompatibleMetric B} {Ω : Set X} {ζ : X → ℝ} {lam lam' : ℝ}
    (h : M.HasPhaseTransitionCost Ω ζ lam) (hl : lam' ≤ lam) : M.HasPhaseTransitionCost Ω ζ lam' :=
  fun U hU => hl.trans (h U hU)
end

theorem tsupport_subset_of_quantitativeControl {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜} [MeasurableSpace X] {S : ConformalStructureData B} {Ω Y : Set X} {ζ : X → ℝ}
    {C R W ε v : ℝ} (hA : S.QuantitativeControl Ω Y ζ C R W ε v) : tsupport ζ ⊆ Ω := by
  intro p hp
  have h1 : S.cutoff p = 1 := (hA.seedCutoff_eventuallyEq_one p hp).eq_of_nhds
  apply hA.qualitative.tsupport_cutoff_subset
  apply subset_tsupport
  rw [Function.mem_support, h1]
  exact one_ne_zero

theorem twistSelfDualCurvature_le_one_add {e : Frame} {f : RealFourSpace → ℝ} {ε : ℝ} {x : RealFourSpace} (h : e.IsApproxParallelComplexStructureAt f ε x) :
    e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x 0 ≤ 1 + ε := by
  have h1 := h.2.1
  have h2 := PiLp.norm_apply_le (e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x - unitSelfDualI) 0
  have h3 : (e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x - unitSelfDualI) 0 = e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x 0 - 1 := by
    simp [unitSelfDualI]
  rw [h3, Real.norm_eq_abs] at h2
  linarith [le_abs_self (e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x 0 - 1)]

theorem det_inverse_comp_smul_pos (e : RealFourSpace →L[ℝ] RealFourSpace) (he : e.IsInvertible) (c : ℝ) (hc : 0 < c) :
    0 < (e.inverse ∘L (c • e)).det := by
  have h1 : e.inverse ∘L (c • e) = c • ContinuousLinearMap.id ℝ RealFourSpace := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.IsInvertible.inverse_comp_self he]
  rw [h1, ContinuousLinearMap.det]
  have h2 : ((c • ContinuousLinearMap.id ℝ RealFourSpace : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = c • LinearMap.id := rfl
  rw [h2, LinearMap.det_smul, LinearMap.det_id, mul_one]
  positivity

theorem measure_sub_measure_ne_one_le_integral_sq {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {ζ : X → ℝ} (hc : Continuous ζ) (h01 : ∀ p, 0 ≤ ζ p ∧ ζ p ≤ 1)
    (hfin : μ univ ≠ ⊤) :
    (μ univ).toReal - (μ {p | ζ p ≠ 1}).toReal ≤ ∫ p, ζ p ^ 2 ∂μ := by
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hfin⟩
  have hS : MeasurableSet {p | ζ p = 1} := (isClosed_eq hc continuous_const).measurableSet
  have hadd := measure_add_measure_compl (μ := μ) hS
  have hcompl : ({p | ζ p = 1}ᶜ : Set X) = {p | ζ p ≠ 1} := rfl
  rw [hcompl] at hadd
  have htr : (μ univ).toReal = (μ {p | ζ p = 1}).toReal + (μ {p | ζ p ≠ 1}).toReal := by
    rw [← hadd, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hint : Integrable (fun p => ζ p ^ 2) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := h01 p
    nlinarith
  have hind : ∫ p, {p | ζ p = 1}.indicator (fun _ => (1 : ℝ)) p ∂μ = (μ {p | ζ p = 1}).toReal := by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one, measureReal_def]
  have hle : ∫ p, {p | ζ p = 1}.indicator (fun _ => (1 : ℝ)) p ∂μ ≤ ∫ p, ζ p ^ 2 ∂μ := by
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hS) hint fun p => ?_
    by_cases hp : p ∈ {p | ζ p = 1}
    · rw [indicator_of_mem hp]
      have : ζ p = 1 := hp
      simp [this]
    · rw [indicator_of_notMem hp]
      exact sq_nonneg _
  rw [hind] at hle
  linarith

end AdmissibilityMonotonicity

open AdmissibilityMonotonicity in
theorem existsSandwichOfPhaseGap_holds [Fact ExistsComparisonPathOfPhaseTransitionCost] [Fact TopologicalChargeApproxCutoffVolume] [Fact UniformBoundsOfChartBounds]
    [Fact ScalarCurvatureBoundedOfConformalRescaling] [Fact ExistsConnection] [Fact TopologicalChargeIndepMetric] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ExistsSandwichOfPhaseGap := by
  intro C hC
  obtain ⟨C1, hC1, hQB⟩ := (Fact.out : UniformBoundsOfChartBounds) C
  obtain ⟨C2, hC2, hSC⟩ := (Fact.out : ScalarCurvatureBoundedOfConformalRescaling) (max C C1)
  obtain ⟨C3, hC3, hLR⟩ := (Fact.out : TopologicalChargeApproxCutoffVolume) (max C C1)
  have hCf0 : 0 < max (max (max C C1) C2) (16 * Real.pi ^ 2 * C) :=
    lt_of_lt_of_le hC2 (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨η0, hη0, hSW⟩ := (Fact.out : ExistsComparisonPathOfPhaseTransitionCost) _ hCf0
  refine ⟨min 1 (min (η0 / (C3 + 2)) (1 / (2 * C * (C3 + 1)))),
    lt_min one_pos (lt_min (by positivity) (by positivity)), ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B₁ S M' Ω ζ R W ε v l hstar hA hT hε hvol hl0 hl1 hev hPG hconf
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hv0 : 0 ≤ v := le_trans ENNReal.toReal_nonneg hA.volume_cutoff_ne_one_le
  have hCCb : C ≤ max C C1 := le_max_left _ _
  have hCbCf : max C C1 ≤ max (max (max C C1) C2) (16 * Real.pi ^ 2 * C) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2Cf : C2 ≤ max (max (max C C1) C2) (16 * Real.pi ^ 2 * C) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hπCf : 16 * Real.pi ^ 2 * C ≤ max (max (max C C1) C2) (16 * Real.pi ^ 2 * C) :=
    le_max_right _ _
  have hBdd1 : S.metric.HasUniformBounds S.conformalFactor C1 := hQB S hA.qualitative.contMDiff_conformalFactor fun p =>
    let ⟨Q, hQ, _⟩ := hA.exists_boundedChart p (mem_univ p); ⟨Q, hQ⟩
  have hBddb : S.metric.HasUniformBounds S.conformalFactor (max C C1) := hasUniformBounds_mono hBdd1 (le_max_right _ _)
  have hdζ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ≤ C :=
    fun a x hx => hA.norm_deriv_cutoff_le a x ⟨hx, trivial⟩
  have hvolC : (S.metric.frameGeometry.frameVolumeMeasure univ).toReal ≤ C := hA.volume_le
  have hsupp : tsupport ζ ⊆ Ω := tsupport_subset_of_quantitativeControl hA
  have hkv : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (tsupport ζ) a, (S.metric.frame a).IsApproxParallelComplexStructureAt (𝒜.localize S.conformalFactor a) ε x :=
    fun a x hx => hA.approx_logPotential_on_support a x ⟨hx.1, hx.2, trivial⟩
  have hη1 : min 1 (min (η0 / (C3 + 2)) (1 / (2 * C * (C3 + 1)))) ≤ 1 := min_le_left _ _
  have hη2 : min 1 (min (η0 / (C3 + 2)) (1 / (2 * C * (C3 + 1)))) ≤
      η0 / (C3 + 2) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη3 : min 1 (min (η0 / (C3 + 2)) (1 / (2 * C * (C3 + 1)))) ≤
      1 / (2 * C * (C3 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hη0' : 0 ≤ min 1 (min (η0 / (C3 + 2)) (1 / (2 * C * (C3 + 1)))) :=
    le_min zero_le_one (le_min (by positivity) (by positivity))
  have hevη : v + ε ≤ min 1 (min (η0 / (C3 + 2)) (1 / (2 * C * (C3 + 1)))) := by
    have := mul_le_mul_of_nonneg_left hl1 hη0'
    linarith
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨A0, hA0⟩ := (Fact.out (p := ExistsConnection)) S.metric hP
  have hLev := hLR S.metric hP hA.qualitative.hasDiagonalTransitions hA.qualitative.isOpen hA.qualitative.normalizesImagIOn hA.contMDiff_cutoff hA.cutoff_nonneg_and_le_one hsupp hA.qualitative.contMDiff_conformalFactor hBddb
    (fun a x hx => (hdζ a x hx).trans hCCb) hε hε1 hkv (hvolC.trans hCCb) hA.volume_cutoff_ne_one_le A0 hA0
  obtain ⟨hLinr, hL01, hLabs⟩ := hLev
  have hfin : S.metric.frameGeometry.frameVolumeMeasure univ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hvol
    have : 0 < 1 / C := by positivity
    linarith
  have hint := measure_sub_measure_ne_one_le_integral_sq S.metric.frameGeometry.frameVolumeMeasure hA.contMDiff_cutoff.continuous hA.cutoff_nonneg_and_le_one hfin
  have hab := abs_le.1 hLabs
  have hs1 : (v + ε) * (2 * C * (C3 + 1)) ≤ 1 := by
    have h := hevη.trans hη3
    rwa [le_div_iff₀ (by positivity)] at h
  have hs2 : (v + ε) * (C3 + 2) ≤ η0 := by
    have h := hevη.trans hη2
    rwa [le_div_iff₀ (by positivity)] at h
  have hlev8 : 1 / (2 * C) ≤ 8 * Real.pi ^ 2 * S.metric.topologicalCharge (.inl 1) A0 := by
    have e1 : 1 / (2 * C) = 1 / C - 1 / (2 * C) := by field_simp; ring
    have e2 : (C3 + 1) * (v + ε) ≤ 1 / (2 * C) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have e3 : v + C3 * (v + ε) ≤ (C3 + 1) * (v + ε) := by nlinarith
    have k1 := hab.1
    have k2 : (S.metric.frameGeometry.frameVolumeMeasure univ).toReal - v ≤ ∫ p, ζ p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure := by linarith [hA.volume_cutoff_ne_one_le]
    have k3 : 1 / (2 * C) ≤ (S.metric.frameGeometry.frameVolumeMeasure univ).toReal - v - C3 * (v + ε) := by linarith
    linarith
  have hℓ0 : 0 < S.metric.topologicalCharge (.inl 1) A0 := by
    have : 0 < 1 / (2 * C) := by positivity
    have hπ : 0 < Real.pi ^ 2 := by positivity
    nlinarith
  have hvβ : v ≤ (C3 + 1) * (v + ε) := by nlinarith
  refine hSW l hl0 hl1 S.metric M'
    (Ω := Ω) (ζ := ζ) (f := S.conformalFactor) (β := (C3 + 1) * (v + ε)) (ε := ε)
    (ℓ := S.metric.topologicalCharge (.inl 1) A0) hstar hA.qualitative.hasDiagonalTransitions hT ?_ ?_ hconf ?_ ?_ ?_ ?_
  · exact ⟨hA.qualitative.isOpen, hA.qualitative.normalizesImagIOn, hA.contMDiff_cutoff, hA.qualitative.contMDiff_conformalFactor, hA.cutoff_nonneg_and_le_one, hsupp,
      fun p => (hBdd1.abs_le p).trans ((le_max_right _ _).trans hCbCf),
      fun a x hx => (hdζ a x hx).trans (hCCb.trans hCbCf), ⟨hε, hε1⟩,
      fun a x hx => ⟨(hkv a x hx).1, twistSelfDualCurvature_le_one_add (hkv a x hx)⟩, hvolC.trans (hCCb.trans hCbCf),
      le_trans hA.volume_cutoff_ne_one_le hvβ, by linarith [hab.2]⟩
  · exact hPG
  · intro a x hx
    have := hSC S.metric M' hA.qualitative.contMDiff_conformalFactor hBddb hconf a x hx
    have := neg_abs_le ((M'.frame a).scalarCurvature x)
    linarith
  · have h := le_trans (by linarith : v + ε ≤ min 1 (min (η0 / (C3 + 2)) (1 / (2 * C * (C3 + 1)))) * l)
      (mul_le_mul_of_nonneg_right hη2 hl0.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    linarith
  · rw [div_le_iff₀ hCf0]
    have h16 : 16 * Real.pi ^ 2 * C * S.metric.topologicalCharge (.inl 1) A0 ≤
        max (max (max C C1) C2) (16 * Real.pi ^ 2 * C) * S.metric.topologicalCharge (.inl 1) A0 :=
      mul_le_mul_of_nonneg_right hπCf hℓ0.le
    have h2 : 1 ≤ 2 * C * (8 * Real.pi ^ 2 * S.metric.topologicalCharge (.inl 1) A0) := by
      have := mul_le_mul_of_nonneg_left hlev8 (by positivity : (0 : ℝ) ≤ 2 * C)
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith
  · intro A hA'
    have hdet : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < ((S.metric.frame a).coframe x ∘L M'.frame a x).det := by
      intro a x hx
      have hinv := (S.metric.frame_isSmoothOn a).isInvertible x hx
      rw [hconf a x hx, Frame.coframe]
      exact det_inverse_comp_smul_pos _ hinv _ (Real.exp_pos _)
    have heq := (((Fact.out (p := TopologicalChargeIndepMetric)) hP).1 S.metric M' A0 hA0).2 hdet A hA'
    refine ⟨fun j => ?_, fun b => ?_⟩
    · rw [heq]
      fin_cases j
      · exact hL01.symm.le
      · exact le_rfl
    · rw [heq, hLinr b]

instance instFactExistsSandwichOfPhaseGap
    [Fact ExistsComparisonPathOfPhaseTransitionCost] [Fact TopologicalChargeApproxCutoffVolume] [Fact UniformBoundsOfChartBounds] [Fact ScalarCurvatureBoundedOfConformalRescaling] [Fact ExistsConnection]
    [Fact TopologicalChargeIndepMetric] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact ExistsSandwichOfPhaseGap := ⟨existsSandwichOfPhaseGap_holds⟩

open AdmissibilityMonotonicity in
theorem existsComparisonPathOfQuantitativeControl_holds [Fact ExistsSandwichOfPhaseGap] [Fact PhaseTransitionCostOfLineFamily] : ExistsComparisonPathOfQuantitativeControl := by
  intro K₀ K C₀ C hK₀ hK hKK hC₀ hOP hC
  obtain ⟨c, hc, hLG⟩ := (Fact.out : PhaseTransitionCostOfLineFamily) K₀ K C₀ C hK₀ hK hKK hC₀ hOP hC
  obtain ⟨η, hη, hG⟩ := (Fact.out : ExistsSandwichOfPhaseGap) C hC
  have hm : 0 < min c 1 := lt_min hc one_pos
  refine ⟨η * min c 1, mul_pos hη hm, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B₁ S M' Ω ζ R W ε v l hstar hA hT hε hvol hl0 hl1 hev hloop hconf
  have hsupp : tsupport ζ ⊆ Ω := tsupport_subset_of_quantitativeControl hA
  exact hG S M' hstar hA hT hε hvol (mul_pos hm hl0) (mul_le_one₀ (min_le_right _ _) hl0.le hl1)
    (by rw [← mul_assoc]; exact hev)
    (hasPhaseTransitionCost_mono (hLG S.metric hA.qualitative.isOpen hA.qualitative.normalizesImagIOn hA.contMDiff_cutoff.continuous hsupp hl0 hl1 hloop)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hl0.le)) hconf

instance instFactExistsAdmissibleSandwich [Fact ExistsSandwichOfPhaseGap] [Fact PhaseTransitionCostOfLineFamily] :
    Fact ExistsComparisonPathOfQuantitativeControl := ⟨existsComparisonPathOfQuantitativeControl_holds⟩

end MonopoleEquations
