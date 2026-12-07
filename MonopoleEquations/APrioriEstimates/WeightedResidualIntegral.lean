import MonopoleEquations.APrioriEstimates.VolumeDensityBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace OrbitDefectEstimate

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isPinnedSolutionOn_univ_of_isPerturbedSolution [Fact PinnedPerturbationAdmissible] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω : Set X}
    (hok : S.Admissible Ω) (σ : ℝ) (c : Configuration 𝒜 2 2 RepresentationSpace) (h : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n σ fun _ => 1) c) :
    S.IsPinnedSolutionOn n σ (fun _ => 1) univ c := by
  have hpath : IsSmoothStructureFamily (fun _ : ℝ => S) := by
    refine ⟨fun a => ?_, hok.contMDiff_conformalFactor.comp contMDiff_snd, hok.contMDiff_cutoff.comp contMDiff_snd,
      hok.contMDiff_depth.comp contMDiff_snd⟩
    exact (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiffOn_snd (fun z hz => hz.2)
  have hP := (Fact.out : PinnedPerturbationAdmissible) δ₀ n hT X 𝒜 B (fun _ => S) Ω (fun _ => σ) (fun _ _ => 1) hpath
    (fun _ => hok) contDiff_const contMDiff_const (fun _ _ h => absurd rfl h)
  exact hP.2.2.2.2 0 0 c univ isOpen_univ (fun _ _ _ => Eventually.of_forall fun _ => rfl)
    (by rwa [add_zero])

theorem tsupport_one_mul_sq_subset {ζ : X → ℝ} : tsupport (fun p => 1 * ζ p ^ 2) ⊆ tsupport ζ := by
  refine closure_mono fun p hp => ?_
  intro h0
  apply hp
  simp [h0]

theorem tsupport_subset_of_quantitativeControl (S : ConformalStructureData B) {Ω Y : Set X} {ζ : X → ℝ} {C R W ε v : ℝ}
    (hA : S.QuantitativeControl Ω Y ζ C R W ε v) : tsupport ζ ⊆ Ω := by
  intro p hp
  have hρ : S.cutoff p = 1 := (hA.seedCutoff_eventuallyEq_one p hp).self_of_nhds
  refine hA.qualitative.tsupport_cutoff_subset (subset_tsupport _ ?_)
  rw [Function.mem_support, hρ]; exact one_ne_zero

theorem localize_cutoff_sq_mul_sqResidual_le [Fact SeedAndUnitaryGaugeReduction] (S : ConformalStructureData B) {Ω : Set X} {ζ : X → ℝ} {C R W ε v σ K0 : ℝ}
    {n : RepresentationSpace → RankTwoGaugeAlgebra} (hA : S.QuantitativeControl Ω univ ζ C R W ε v) (hK0 : 0 ≤ K0)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hn : ∀ v, ‖n v‖ ≤ 2) (c : Configuration 𝒜 2 2 RepresentationSpace)
    (hsol : S.IsPinnedSolutionOn n σ (fun _ => 1) univ c) (hΦ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K0) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => 1 * ζ p ^ 2) a x * S.sqResidual c a x ≤
      (((∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖) * ‖bifundamentalDoubletFirstRep.quaternionMul‖ * K0) ^ 2 + 4) * ε ^ 2 := by
  intro a x hx
  set p := (𝒜.chart a).symm x with hp
  have hres0 : 0 ≤ S.sqResidual c a x := by unfold ConformalStructureData.sqResidual; positivity
  by_cases hz : ζ p = 0
  · have : 𝒜.localize (fun p => 1 * ζ p ^ 2) a x = 0 := by
      simp only [FiniteAtlas.localize, Function.comp_apply, ← hp, hz]; ring
    rw [this, zero_mul]; positivity
  have hpt : p ∈ tsupport ζ := subset_tsupport _ hz
  have hρ : S.cutoff p = 1 := (hA.seedCutoff_eventuallyEq_one p hpt).self_of_nhds
  have hkv := hA.approx_logPotential_on_support a x ⟨hx, hpt, trivial⟩
  have hP := hsol a
  have hxU : x ∈ ((S.metric.localConfiguration c a).restrict (𝒜.chartTargetOver univ a)).domain := ⟨hx, trivial⟩
  have heqD := hP.chiralOperator_eq x hxU
  have heqF := fun b => hP.curvatureResidual_eq b x hxU
  simp only [LocalConfiguration.restrict, CompatibleMetric.localConfiguration] at heqD heqF
  obtain ⟨-, -, -, -, -, -, hsymb, -⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) (S.metric.frame a) ∅ (𝒜.localize S.conformalFactor a)
    ⟨isOpen_empty, contDiffOn_empty, by simp⟩ contDiffOn_empty
  have hloc : 𝒜.localize S.cutoff a x = 1 := hρ
  have h1 : ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x)‖ ≤
      (∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖) * ‖bifundamentalDoubletFirstRep.quaternionMul‖ * K0 * ε := by
    rw [hsymb, heqD, chiralEquationRhs_sub]
    simp only [hloc, mul_one]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    calc -(σ - 1) * ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.quaternionMul ((S.metric.frame a).connectionFormJKPart x i) (c.matterField a x))‖
        ≤ 1 * ((∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖) * ‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖(S.metric.frame a).connectionFormJKPart x‖ * ‖c.matterField a x‖) := by
          gcongr; · linarith
          exact norm_sum_symbol_quaternionMul_le _ _
      _ ≤ (∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖) * ‖bifundamentalDoubletFirstRep.quaternionMul‖ * K0 * ε := by
          rw [one_mul, mul_assoc _ ‖_‖ ‖_‖, mul_comm ‖(S.metric.frame a).connectionFormJKPart x‖, ← mul_assoc]
          gcongr
          · exact hΦ a x hx
          · exact hkv.1
  have h2 : ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x‖ ≤ 2 * ε := by
    have hs : ∀ b, bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x b =
        (σ • (quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x - unitSelfDualI)) b • n (c.matterField a x) := by
      intro b
      have := heqF b
      simp only [LocalConfiguration.curvatureResidual, curvatureEquationRhs, FiniteAtlas.localize, Function.comp_apply] at this
      rw [this]
      simp only [← hp, hρ, one_pow, sub_self, zero_smul, zero_add, mul_one, one_mul, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      rfl
    refine (norm_selfDualTensor_le_of_eq_smul _ _ _ hs).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ0]
    have hph : ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x - unitSelfDualI‖ ≤ ε := hkv.2.1
    calc σ * ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x - unitSelfDualI‖ * ‖n (c.matterField a x)‖ ≤ 1 * ε * 2 := by
          have hn' := hn (c.matterField a x)
          have hε0 : 0 ≤ ε := (norm_nonneg _).trans hph
          gcongr
      _ = 2 * ε := by ring
  have hres : S.sqResidual c a x ≤ (((∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖) * ‖bifundamentalDoubletFirstRep.quaternionMul‖ * K0) ^ 2 + 4) * ε ^ 2 := by
    unfold ConformalStructureData.sqResidual
    have e1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  have hu0 : 0 ≤ 𝒜.localize (fun p => 1 * ζ p ^ 2) a x := by
    simp only [FiniteAtlas.localize, Function.comp_apply]; positivity
  have hu1 : 𝒜.localize (fun p => 1 * ζ p ^ 2) a x ≤ 1 := by
    simp only [FiniteAtlas.localize, Function.comp_apply, ← hp, one_mul]
    have := hA.cutoff_nonneg_and_le_one p
    nlinarith
  calc 𝒜.localize (fun p => 1 * ζ p ^ 2) a x * S.sqResidual c a x ≤ 1 * S.sqResidual c a x := by gcongr
    _ ≤ _ := by rw [one_mul]; exact hres

theorem familyIntegral_const [Fact IntegralPropertiesHold] (S : ConformalStructureData B) (M : ℝ) :
    S.metric.frameGeometry.integral (fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => M) = (S.metric.frameGeometry.frameVolumeMeasure univ).toReal * M := by
  show ∫ _p, M ∂S.metric.frameGeometry.frameVolumeMeasure = _
  have := (Fact.out (p := IntegralPropertiesHold)) S.metric.frameGeometry
  rw [integral_const, smul_eq_mul, Measure.real]

theorem weightedIntegral_sqResidual_le [Fact IntegralPropertiesHold] [Fact ScalarsCurrentsChartIndependent] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B)
    {Ω : Set X} {ζ : X → ℝ} {C R W ε v M : ℝ} (hA : S.QuantitativeControl Ω univ ζ C R W ε v) (hM : 0 ≤ M)
    (c : Configuration 𝒜 2 2 RepresentationSpace) (hc : S.metric.IsSmoothConfiguration c)
    (hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (fun p => 1 * ζ p ^ 2) a x * S.sqResidual c a x ≤ M) :
    S.weightedIntegral (fun p => 1 * ζ p ^ 2) (S.sqResidual c) ≤ M * |C| := by
  have hG : S.metric.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) S.metric.frameGeometry
  have hcf := ((((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n hT X 𝒜 B S Ω hA.qualitative).1 c hc).2.2 (fun p => 1 * ζ p ^ 2)
    (continuous_const.mul (hA.contMDiff_cutoff.continuous.pow 2)) (tsupport_one_mul_sq_subset.trans (tsupport_subset_of_quantitativeControl S hA))).2.1
  have hcM : 𝒜.IsContinuous (fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => M) :=
    ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩
  calc S.weightedIntegral (fun p => 1 * ζ p ^ 2) (S.sqResidual c) ≤ S.metric.frameGeometry.integral (fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => M) :=
        hG.integral_mono hcf hcM hpt
    _ = (S.metric.frameGeometry.frameVolumeMeasure univ).toReal * M := familyIntegral_const S M
    _ ≤ |C| * M := by gcongr; exact hA.volume_le.trans (le_abs_self C)
    _ = M * |C| := mul_comm _ _

end OrbitDefectEstimate
end MonopoleEquations
