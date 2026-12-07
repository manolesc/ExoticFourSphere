import MonopoleEquations.PhaseTransitionEnergy.EnergyBudgetEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace EnergyBudget

set_option maxHeartbeats 1600000 in
theorem energyBudgetBound_of_estimates [Fact CutoffWeightedEnergyEstimate] [Fact CutoffIntegrationByPartsIdentities] [Fact TopologicalChargeLeMomentMapIntegral] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations]
    [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] : EnergyBudgetBound := by
  intro r s V _ _ _ P φ₀ C S Λ hP hΛ
  have hKE := @Fact.out CutoffWeightedEnergyEstimate _
  have hLL := @Fact.out TopologicalChargeLeMomentMapIntegral _
  have hWI := @Fact.out CutoffIntegrationByPartsIdentities _
  have hMs := @Fact.out IntegralPropertiesHold _
  have hMt := @Fact.out HasSmoothOperations _
  have hAt := @Fact.out AtlasPropertiesHold _
  have hBd := @Fact.out HasAssociatedBundleCocycles _
  have hCo := @Fact.out HasSmoothSectionCalculus _
  obtain ⟨K, hK0, hKey⟩ := hKE
  obtain ⟨C'', hC''0, hLev⟩ := hLL P φ₀ S hP
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 < q ∧ Λ * q ≤ 1 / 2 := by
    refine ⟨1 / (2 * Λ + 1), by positivity, ?_⟩
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hk1 : 0 ≤ (K * Real.exp (C - -C)) := mul_nonneg hK0.le (Real.exp_pos _).le
  have hk2 : 0 ≤ (K * (1 + q⁻¹) * Real.exp (C - -C)) :=
    mul_nonneg (mul_nonneg hK0.le (by have := inv_pos.2 hq0; linarith)) (Real.exp_pos _).le
  have hKt : 0 ≤ 2 * (K * Real.exp (C - -C)) + Λ * (K * (1 + q⁻¹) * Real.exp (C - -C)) :=
    add_nonneg (mul_nonneg zero_le_two hk1) (mul_nonneg hΛ hk2)
  refine ⟨((2 * (K * Real.exp (C - -C)) + Λ * (K * (1 + q⁻¹) * Real.exp (C - -C))) * C ^ 2 * S ^ 2 + C'' + (2 * (K * Real.exp (C - -C)) + Λ * (K * (1 + q⁻¹) * Real.exp (C - -C))) * |C| * S ^ 2 + 2 * S ^ 2 * |C| + 1), ?_, ?_⟩
  · have h1 := mul_nonneg (mul_nonneg hKt (sq_nonneg C)) (sq_nonneg S)
    have h2 := mul_nonneg (mul_nonneg hKt (abs_nonneg C)) (sq_nonneg S)
    have h3 : 0 ≤ 2 * S ^ 2 * |C| := by positivity
    linarith
  intro X _ _ _ _ _ _ _ 𝒜 B M Ω ζ f β ε ℓ t u hKV ht ht0 hsol hS
  have hA : 𝒜.IsAdmissible := hAt 𝒜
  have hG : M.frameGeometry.IntegralProperties := hMs M.frameGeometry
  have := hG.isFiniteMeasure_volume
  have hMA : M.HasSmoothGaugeOperations t := hMt M t hP
  have hκ : B.positiveActionCocycle.IsOrthogonalCocycle := (hBd (B := B) B.positiveActionCocycle hP).positiveActionCocycle_isOrthogonalCocycle
  have hCoc : TransitionCocycle.SmoothSectionCalculus M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle := hCo M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have hcfg : M.IsSmoothConfiguration u := hsol.1
  have hN : 𝒜.IsContinuous (fun a x => ‖u.matterField a x‖ ^ 2) := (hCoc.isSmooth_norm_sq hκ hcfg.isSmoothSection).2.1
  have hζc : Continuous ζ := hKV.contMDiff_cutoff.continuous
  have hζ2 : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2) := hA.continuous_localize (f := fun p => ζ p ^ 2) (hζc.pow 2)
  have hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ζ p ^ 2) := hKV.contMDiff_cutoff.pow 2
  have hηs : tsupport (fun p => ζ p ^ 2) ⊆ Ω := (tsupport_sq_subset ζ).trans hKV.tsupport_cutoff_subset
  obtain ⟨⟨hc1, -, hcw, hcW1, hcφ, -⟩, -, -⟩ :=
    hWI M (1 / 4 : ℝ) hP hKV.isOpen hKV.normalizesImagIOn hη hηs hKV.contMDiff_conformalFactor hcfg
  have c1 : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2) := hc1
  have cw : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * M.antiholomorphicMomentDensity (1 / 4) f u a x) := hcw
  have cW1 : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * P.antiholomorphicPartNormSq (M.twistedCovariantDeriv (1 / 4) f u a x)) := hcW1
  have cφ : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2) := isContinuous_mul hcφ hN
  have c0 : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * ‖u.matterField a x‖ ^ 2) := isContinuous_mul hζ2 hN
  have cmu : 𝒜.IsContinuous (fun a x => 𝒜.localize ζ a x ^ 2 * P.weightedMomentMapNormSq t (u.matterField a x)) := isContinuous_mul hζ2 (hMA.smooth_weightedMomentMapNormSq hcfg.isSmoothSection)
  have hbud : ∀ a, ∀ x ∈ 𝒜.chartTarget a, M.energyBudgetDensity t Λ ζ f u a x =
      1 / 2 * (𝒜.localize ζ a x ^ 2 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2) + -2 * (𝒜.localize ζ a x ^ 2 * ‖u.matterField a x‖ ^ 2) +
      1 * (𝒜.localize ζ a x ^ 2 * P.weightedMomentMapNormSq t (u.matterField a x)) + Λ * (𝒜.localize ζ a x ^ 2 * M.antiholomorphicMomentDensity (1 / 4) f u a x) +
      -Λ * (𝒜.localize ζ a x ^ 2 * P.antiholomorphicPartNormSq (M.twistedCovariantDeriv (1 / 4) f u a x)) := by
    intro a x hx
    have heq := (hsol.2 a).fieldStrength_eq x hx
    simp only [CompatibleMetric.energyBudgetDensity, CompatibleMetric.antiholomorphicMomentDensity, QuaternionicRepresentation.weightedPerpMomentMapNormSq]
    rw [heq, inner_scaledMomentMap_momentMap, inner_scaledMomentMap_momentMap]
    ring
  have cbud := isContinuous_add (isContinuous_add (isContinuous_add (isContinuous_add (isContinuous_const_mul (1 / 2) c1)
    (isContinuous_const_mul (-2) c0)) (isContinuous_const_mul 1 cmu)) (isContinuous_const_mul Λ cw)) (isContinuous_const_mul (-Λ) cW1)
  have hIb := (hG.integral_congr (fun a x hx => hbud a x hx)).trans
    (integral_linear_combination_five hG c1 c0 cmu cw cW1 (1 / 2) (-2) 1 Λ (-Λ))
  have hfb : ∀ p ∈ Ω, -C ≤ f p ∧ f p ≤ C := fun p _ => abs_le.mp (hKV.abs_conformalFactor_le p)
  have hsolO : ∀ a, P.IsConformallyRescaledSolutionOn t (𝒜.localize f a) (M.frame a) (𝒜.chartTargetOver Ω a) (u.potential a) (u.matterField a) := fun a =>
    have h := hsol.2 a
    have hs : 𝒜.chartTargetOver Ω a ⊆ 𝒜.chartTarget a := inter_subset_left
    ⟨h.contDiffOn_potential.mono hs, h.contDiffOn_section.mono hs, fun x hx => h.fieldStrength_eq x (hs hx), fun x hx => h.chiralOperator_eq x (hs hx)⟩
  obtain ⟨-, hk1', hk2'⟩ :=
    hKey M hP ht hKV.isOpen hKV.normalizesImagIOn hKV.contMDiff_cutoff hKV.tsupport_cutoff_subset hKV.contMDiff_conformalFactor hfb hcfg hsolO
  have hb : 1 / 2 * M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2) + -1 * M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2) + 1 * M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * P.weightedMomentMapNormSq t (u.matterField a x)) ≤ (K * Real.exp (C - -C)) * M.frameGeometry.integral (fun a x => (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2) := by
    rw [← integral_linear_combination_three hG c1 cφ cmu]
    refine Eq.trans_le ?_ hk1'
    congr 1; funext a x; ring
  have hc := hk2' q hq0
  have hd := hLev M hζc (fun p => hKV.cutoff_mem_Icc p) hKV.volume_cutoff_ne_one_le ht ht0 hsol hS
  have hZ2 : ∀ a x, 𝒜.localize ζ a x ^ 2 ≤ 1 := fun a x => pow_le_one₀ (hKV.cutoff_mem_Icc _).1 (hKV.cutoff_mem_Icc _).2
  have hNS : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u.matterField a x‖ ^ 2 ≤ S ^ 2 :=
    fun a x hx => pow_le_pow_left₀ (norm_nonneg _) (hS a x hx) 2
  have he : M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2) ≤ (1 + ε) * M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * ‖u.matterField a x‖ ^ 2) := by
    rw [← hG.integral_const_mul]
    refine hG.integral_mono cφ (isContinuous_const_mul _ c0) fun a x hx => ?_
    by_cases hp : (𝒜.chart a).symm x ∈ tsupport ζ
    · have h1 := (hKV.connectionForm_and_twistCurvature_le a x ⟨hx, hp⟩).2
      have h2 : 0 ≤ 𝒜.localize ζ a x ^ 2 * ‖u.matterField a x‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 h2]
    · have hz : 𝒜.localize ζ a x = 0 := show ζ ((𝒜.chart a).symm x) = 0 from image_eq_zero_of_notMem_tsupport hp
      simp [hz]
  have hW1 : 0 ≤ M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * P.antiholomorphicPartNormSq (M.twistedCovariantDeriv (1 / 4) f u a x)) :=
    hG.integral_nonneg fun a x _ => mul_nonneg (sq_nonneg _) (antiholomorphicPartNormSq_nonneg P _)
  have hI1 : 0 ≤ M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * ‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2) := hG.integral_nonneg fun a x _ => by positivity
  have hg : M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * ‖u.matterField a x‖ ^ 2) ≤ S ^ 2 * C := by
    have h := integral_le_integral_of_le_comp_chart_symm (G := M.frameGeometry) hA (integrable_const (S ^ 2))
      (f := fun a x => 𝒜.localize ζ a x ^ 2 * ‖u.matterField a x‖ ^ 2) (fun a x _ => by positivity)
      (fun a x hx => (mul_le_of_le_one_left (sq_nonneg _) (hZ2 a x)).trans (hNS a x hx))
    rw [integral_const, smul_eq_mul, measureReal_def] at h
    nlinarith [mul_le_mul_of_nonneg_right hKV.volume_univ_le (sq_nonneg S)]
  have hmeas : MeasurableSet {p | ζ p ≠ 1} := (isOpen_ne_fun hζc continuous_const).measurableSet
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2 ≤
      {p | ζ p ≠ 1}.indicator (fun _ => C ^ 2 * S ^ 2) ((𝒜.chart a).symm x) + ε * S ^ 2 := by
    intro a x hx
    have hN0 : 0 ≤ ‖u.matterField a x‖ ^ 2 := sq_nonneg _
    have hNS' := hNS a x hx
    have hε0 := hKV.tolerance_mem_Icc.1
    have hDC : ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hKV.norm_covariantDeriv_cutoff_le a x hx) 2
    have hKp : 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2 ≤ ε := by
      by_cases hp : (𝒜.chart a).symm x ∈ tsupport ζ
      · have hk := (hKV.connectionForm_and_twistCurvature_le a x ⟨hx, hp⟩).1
        have hk2 : ‖(M.frame a).connectionFormJKPart x‖ ^ 2 ≤ ε := by
          have := mul_le_mul hk hk (norm_nonneg _) hε0
          have := mul_le_of_le_one_left hε0 hKV.tolerance_mem_Icc.2
          nlinarith
        exact (mul_le_of_le_one_left (sq_nonneg _) (hZ2 a x)).trans hk2
      · have hz : 𝒜.localize ζ a x = 0 := show ζ ((𝒜.chart a).symm x) = 0 from image_eq_zero_of_notMem_tsupport hp
        simp [hz, hε0]
    have hKp0 : 0 ≤ 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2 := by positivity
    by_cases h1 : ζ ((𝒜.chart a).symm x) = 1
    · have hc0 : covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x = 0 := covariantDeriv_eq_zero_of_forall_le fun y => by
        show ζ ((𝒜.chart a).symm y) ≤ ζ ((𝒜.chart a).symm x)
        rw [h1]; exact (hKV.cutoff_mem_Icc _).2
      rw [Set.indicator_of_notMem (by simpa using h1), hc0]
      have := mul_le_mul hKp hNS' hN0 hε0
      simp only [norm_zero]
      nlinarith
    · rw [Set.indicator_of_mem (show (𝒜.chart a).symm x ∈ {p | ζ p ≠ 1} from h1)]
      nlinarith [mul_le_mul hDC hNS' hN0 (sq_nonneg C), mul_le_mul hKp hNS' hN0 hε0]
  have hE : M.frameGeometry.integral (fun a x => (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2) ≤ C ^ 2 * S ^ 2 * β + ε * S ^ 2 * C := by
    have hi1 : Integrable (fun p => {p | ζ p ≠ 1}.indicator (fun _ => C ^ 2 * S ^ 2) p) M.frameGeometry.frameVolumeMeasure :=
      (integrable_const (μ := M.frameGeometry.frameVolumeMeasure) (C ^ 2 * S ^ 2)).indicator hmeas
    have hi : Integrable (fun p => {p | ζ p ≠ 1}.indicator (fun _ => C ^ 2 * S ^ 2) p + ε * S ^ 2)
        M.frameGeometry.frameVolumeMeasure := hi1.add (integrable_const (ε * S ^ 2))
    have h := integral_le_integral_of_le_comp_chart_symm (G := M.frameGeometry) hA hi
      (f := fun a x => (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ^ 2 + 𝒜.localize ζ a x ^ 2 * ‖(M.frame a).connectionFormJKPart x‖ ^ 2) * ‖u.matterField a x‖ ^ 2) (fun a x _ => by positivity) hpt
    rw [integral_add hi1 (integrable_const _), integral_indicator_const _ hmeas, integral_const,
      smul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def] at h
    have h1 := mul_le_mul_of_nonneg_right hKV.volume_cutoff_ne_one_le (by positivity : (0 : ℝ) ≤ C ^ 2 * S ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hKV.volume_univ_le (mul_nonneg hKV.tolerance_mem_Icc.1 (sq_nonneg S))
    linarith
  have hβ : 0 ≤ β := le_trans ENNReal.toReal_nonneg hKV.volume_cutoff_ne_one_le
  refine ⟨isContinuous_of_eq_on_chartTarget hA cbud hbud, ?_⟩
  exact energyBudget_arith_le hk1 hk2 hΛ hβ hKV.tolerance_mem_Icc.1 hC''0.le hq hIb hb hc hd he hW1 hI1 hg hE

end EnergyBudget

theorem energyBudgetBound [Fact CutoffWeightedEnergyEstimate] [Fact CutoffIntegrationByPartsIdentities] [Fact TopologicalChargeLeMomentMapIntegral] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations]
    [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] : EnergyBudgetBound := EnergyBudget.energyBudgetBound_of_estimates

instance instFactEnergyBudgetBound
    [Fact CutoffWeightedEnergyEstimate] [Fact CutoffIntegrationByPartsIdentities] [Fact TopologicalChargeLeMomentMapIntegral] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations]
    [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] : Fact EnergyBudgetBound := ⟨energyBudgetBound⟩

end MonopoleEquations
