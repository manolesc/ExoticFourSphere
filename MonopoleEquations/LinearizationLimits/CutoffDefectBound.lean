import MonopoleEquations.LinearizationLimits.EnergyEstimateIntegralSplitting
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseEnergyEstimate

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem differentiableAt_of_contDiffOn_chartTarget {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Fact AtlasPropertiesHold] {f : RealFourSpace → W} {c : Fin 𝒜.numCharts}
    (hf : ContDiffOn ℝ ∞ f (𝒜.chartTarget c)) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget c) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (((isAdmissible_of_fact 𝒜).isOpen_chartTarget c).mem_nhds hx)).differentiableAt (by simp)

theorem isContinuous_norm_sq_covariantDeriv_localize [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) {β : X → ℝ}
    (hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β) :
    𝒜.IsContinuous fun c x => ‖covariantDeriv (M0.frame c) (0 : Connection ℝ) (𝒜.localize β c) x‖ ^ 2 := by
  set G := M0.frameGeometry
  have hC := (‹Fact HasSmoothSectionCalculus›).out G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hK := (‹Fact HasMetricConnectionCalculus›).out G
  have hv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := hC.trivial_isOrthogonalCocycle
  have hs : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection (𝒜.localize β) := hC.trivial_isSmoothSection_iff.mpr ⟨(isAdmissible_of_fact 𝒜).isSmooth_localize hβ, (isAdmissible_of_fact 𝒜).isCompatible_localize β⟩
  have h1 := (hK.2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hv (hK.2.1 (W := ℝ))).isSmoothSection_covariantDeriv hs
  exact isContinuous_norm_sq_of_isSmoothSection G (hC.cotangentTensor_isOrthogonalCocycle hv) h1

theorem isContinuous_norm_sq_localize_one_sub [Fact AtlasPropertiesHold] {β : X → ℝ} (hβ : Continuous β) :
    𝒜.IsContinuous fun c x => ‖𝒜.localize (fun q => 1 - β q) c x‖ ^ 2 :=
  (isAdmissible_of_fact 𝒜).continuous_localize (f := fun q => ‖1 - β q‖ ^ 2) (by fun_prop)

theorem add_sq_le_two_mul_sq_add_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem integral_le_const_mul_of_le [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {H h : 𝒜.LocalFamily ℝ} (hH : 𝒜.IsContinuous H) (h1 : 𝒜.IsContinuous h) (c : ℝ)
    (hle : ∀ a, ∀ x ∈ 𝒜.chartTarget a, H a x ≤ c * h a x) : G.integral H ≤ c * G.integral h :=
  ((integralProperties_of_fact G).integral_mono hH (isContinuous_const_mul h1 c) hle).trans (le_of_eq ((integralProperties_of_fact G).integral_const_mul c h))

theorem l2NormSq_cutoff_defects_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus]
    (hP : P.IsQuaternionicUnitary) {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0) {m : ℝ} {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M0.IsConnection A)
    {β : X → ℝ} (hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β) {f u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hf : B0.positiveFieldCocycle.IsSmoothSection f)
    (hu : B0.positiveFieldCocycle.IsSmoothSection u)
    (heq : ∀ c, ∀ x ∈ 𝒜.chartTarget c, m • u c x + P.adjointChiralCodiffOperator (M0.frame c) (A c) (P.unperturbedDeformationOperator (M0.frame c) (A c) (u c)) x = f c x)
    {Cf Bu Bχ : ℝ} (hCf : 𝒜.IsNormBoundedBy f Cf) (hBu : 𝒜.IsNormBoundedBy u Bu) (hBχ : 𝒜.IsNormBoundedBy (M0.localDeformationOperator A u) Bχ) :
    M0.l2NormSq (f - (m • (fun c x => 𝒜.localize β c x • u c x) +
        M0.localDeformationAdjoint A (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x))) ≤
      2 * Cf ^ 2 * M0.l2NormSq (𝒜.localize fun q => 1 - β q) +
        2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * Bχ) ^ 2 * M0.l2NormSq (fun c => covariantDeriv (M0.frame c) (0 : Connection ℝ) (𝒜.localize β c)) ∧
    M0.l2NormSq ((fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x) - M0.localDeformationOperator A (fun c x => 𝒜.localize β c x • u c x)) ≤
      ((∑ i, ‖P.deformationSymbol i‖) * Bu) ^ 2 * M0.l2NormSq (fun c => covariantDeriv (M0.frame c) (0 : Connection ℝ) (𝒜.localize β c)) := by
  obtain ⟨hWp, hWneg, -, -, -, -, -, -, hA'⟩ := (‹Fact DeformationOperatorGlobalProperties›).out r s V X P 𝒜 B0 M0 hP
  obtain ⟨-, -, hdp, hdm, -⟩ := hA' A hA
  have hCp := (‹Fact HasSmoothSectionCalculus›).out M0.frameGeometry B0.positiveFieldCocycle B0.positiveFieldCocycle
  have hCm := (‹Fact HasSmoothSectionCalculus›).out M0.frameGeometry B0.negativeFieldCocycle B0.negativeFieldCocycle
  have hAt := isAdmissible_of_fact 𝒜
  have hlf : 𝒜.IsCompatible (𝒜.localize β) := hAt.isCompatible_localize β
  have hls : 𝒜.IsSmooth (𝒜.localize β) := hAt.isSmooth_localize hβ
  have hdpu := hdp u hu
  have hχ : B0.negativeFieldCocycle.IsSmoothSection (𝒜.indicatorTarget (M0.localDeformationOperator A u)) := hCm.isSmoothSection_indicatorTarget hdpu
  have hσa : B0.positiveFieldCocycle.IsSmoothSection (fun c x => 𝒜.localize β c x • u c x) := hCp.isSmoothSection_smul hlf hls hu
  have hσb : B0.negativeFieldCocycle.IsSmoothSection (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x) := hCm.isSmoothSection_smul hlf hls hχ
  have hF : B0.positiveFieldCocycle.IsSmoothSection (f - (m • (fun c x => 𝒜.localize β c x • u c x) +
      M0.localDeformationAdjoint A (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x))) :=
    hCp.isSmoothSection_sub hf (hCp.isSmoothSection_add (hCp.isSmoothSection_smul (f := fun _ _ => m) (fun _ _ _ _ => rfl) (fun _ => contDiffOn_const) hσa)
      (hdm _ hσb))
  have hG : B0.negativeFieldCocycle.IsSmoothSection ((fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x) -
      M0.localDeformationOperator A (fun c x => 𝒜.localize β c x • u c x)) := hCm.isSmoothSection_sub hσb (hdp _ hσa)
  have hχeq : ∀ c, ∀ x ∈ 𝒜.chartTarget c, (fun y => 𝒜.localize β c y • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c y) =ᶠ[𝓝 x]
      fun y => 𝒜.localize β c y • M0.localDeformationOperator A u c y := fun c x hx => by
    filter_upwards [(hAt.isOpen_chartTarget c).mem_nhds hx] with y hy
    simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hy]
  have hcm : 0 ≤ ∑ i, ‖P.adjointDeformationSymbol i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hcp : 0 ≤ ∑ i, ‖P.deformationSymbol i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  constructor
  · refine integral_le_add_of_le M0.frameGeometry (isContinuous_norm_sq_of_isSmoothSection M0.frameGeometry hWp hF) (isContinuous_norm_sq_localize_one_sub hβ.continuous) (isContinuous_norm_sq_covariantDeriv_localize M0 hβ) _ _
      fun c x hx => ?_
    have hdβ : DifferentiableAt ℝ (𝒜.localize β c) x := differentiableAt_of_contDiffOn_chartTarget (hls c) hx
    have hdD : DifferentiableAt ℝ (M0.localDeformationOperator A u c) x := differentiableAt_of_contDiffOn_chartTarget (hdpu.1 c) hx
    have hσbd : DifferentiableAt ℝ (fun y => 𝒜.localize β c y • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c y) x := differentiableAt_of_contDiffOn_chartTarget (hσb.1 c) hx
    have hDD : P.adjointChiralCodiffOperator (M0.frame c) (A c) (M0.localDeformationOperator A u c) x = f c x - m • u c x := eq_sub_of_add_eq' (heq c x hx)
    have e1 : M0.localDeformationAdjoint A (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x) c x =
        𝒜.localize β c x • (f c x - m • u c x) -
          ∑ i, (M0.frame c).directionalDeriv i (𝒜.localize β c) x • P.adjointDeformationSymbol i (M0.localDeformationOperator A u c x) := by
      simp only [CompatibleMetric.localDeformationAdjoint]
      rw [adjointChiralCodiffOperator_congr_of_eventuallyEq P hP _ _ (hχeq c x hx) hσbd, adjointChiralCodiffOperator_smul P hP _ _ hdβ hdD, hDD]
    have hFx : (f - (m • (fun c x => 𝒜.localize β c x • u c x) +
        M0.localDeformationAdjoint A (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x))) c x =
        (1 - 𝒜.localize β c x) • f c x + ∑ i, (M0.frame c).directionalDeriv i (𝒜.localize β c) x • P.adjointDeformationSymbol i (M0.localDeformationOperator A u c x) := by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      rw [e1]
      module
    have hl : ‖𝒜.localize (fun q => 1 - β q) c x‖ = |1 - 𝒜.localize β c x| := Real.norm_eq_abs _
    have hS := norm_sum_directionalDeriv_smul_le (M0.frame c) P.adjointDeformationSymbol (𝒜.localize β c) x (M0.localDeformationOperator A u c x)
    have hfB := hCf c x hx
    have hDB := hBχ c x hx
    have hcov := norm_nonneg (covariantDeriv (M0.frame c) (0 : Connection ℝ) (𝒜.localize β c) x)
    rw [hFx, hl]
    have h1 : ‖(1 - 𝒜.localize β c x) • f c x + ∑ i, (M0.frame c).directionalDeriv i (𝒜.localize β c) x • P.adjointDeformationSymbol i (M0.localDeformationOperator A u c x)‖ ≤
        |1 - 𝒜.localize β c x| * Cf + (∑ i, ‖P.adjointDeformationSymbol i‖) * Bχ * ‖covariantDeriv (M0.frame c) (0 : Connection ℝ) (𝒜.localize β c) x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hfB (abs_nonneg _)
      · refine hS.trans ?_
        have := mul_le_mul_of_nonneg_left hDB (mul_nonneg hcm hcov)
        nlinarith
    have h0 := norm_nonneg ((1 - 𝒜.localize β c x) • f c x +
      ∑ i, (M0.frame c).directionalDeriv i (𝒜.localize β c) x • P.adjointDeformationSymbol i (M0.localDeformationOperator A u c x))
    have h2 := pow_le_pow_left₀ h0 h1 2
    refine h2.trans ((add_sq_le_two_mul_sq_add_two_mul_sq _ _).trans (le_of_eq ?_))
    ring
  · refine integral_le_const_mul_of_le M0.frameGeometry (isContinuous_norm_sq_of_isSmoothSection M0.frameGeometry hWneg hG) (isContinuous_norm_sq_covariantDeriv_localize M0 hβ) _ fun c x hx => ?_
    have hdβ : DifferentiableAt ℝ (𝒜.localize β c) x := differentiableAt_of_contDiffOn_chartTarget (hls c) hx
    have hdu : DifferentiableAt ℝ (u c) x := differentiableAt_of_contDiffOn_chartTarget (hu.1 c) hx
    have hGx : ((fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x) -
        M0.localDeformationOperator A (fun c x => 𝒜.localize β c x • u c x)) c x =
        -∑ i, (M0.frame c).directionalDeriv i (𝒜.localize β c) x • P.deformationSymbol i (u c x) := by
      show 𝒜.localize β c x • 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x -
        P.unperturbedDeformationOperator (M0.frame c) (A c) (fun y => 𝒜.localize β c y • u c y) x = _
      rw [show 𝒜.indicatorTarget (M0.localDeformationOperator A u) c x = M0.localDeformationOperator A u c x from Set.indicator_of_mem hx _,
        deformationOperator_smul P hP _ _ hdβ hdu]
      simp only [CompatibleMetric.localDeformationOperator]
      abel
    rw [hGx, norm_neg]
    have hS := norm_sum_directionalDeriv_smul_le (M0.frame c) P.deformationSymbol (𝒜.localize β c) x (u c x)
    have hcov := norm_nonneg (covariantDeriv (M0.frame c) (0 : Connection ℝ) (𝒜.localize β c) x)
    have h1 : ‖∑ i, (M0.frame c).directionalDeriv i (𝒜.localize β c) x • P.deformationSymbol i (u c x)‖ ≤
        (∑ i, ‖P.deformationSymbol i‖) * Bu * ‖covariantDeriv (M0.frame c) (0 : Connection ℝ) (𝒜.localize β c) x‖ := by
      refine hS.trans ?_
      have := mul_le_mul_of_nonneg_left (hBu c x hx) (mul_nonneg hcp hcov)
      exact this.trans (le_of_eq (by ring))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans (le_of_eq ?_)
    ring

end ShiftedInverseEnergyEstimate
end MonopoleEquations
