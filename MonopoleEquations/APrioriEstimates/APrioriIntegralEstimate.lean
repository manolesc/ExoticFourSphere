import MonopoleEquations.APrioriEstimates.AbsorptionInequalities
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
open LocalIntegralEstimate

set_option maxHeartbeats 800000 in
theorem aPrioriIntegralEstimate [Fact ExponentialDecayInPinnedSet] [Fact PinnedEnergyLeDensityIntegral] [Fact DefectBoundOfSeedOutsideCutoff] [Fact UniformBoundOfPerturbedSolution] [Fact PotentialBoundOnTransitionZone] [Fact CutoffInterpolationResidualBound]
    [Fact GlobalUnitaryGaugePatching] [Fact LocalUnitaryGaugeExistsUnique] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent] [Fact SeedAndUnitaryGaugeReduction] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties] [Fact SeedOrbitPolynomialBound] : APrioriIntegralEstimates := by
  intro δ₀ n hT C
  obtain ⟨K0, hK0, hC0⟩ := (Fact.out : UniformBoundOfPerturbedSolution) δ₀ n hT C
  obtain ⟨K2, hK2, hKey⟩ := (Fact.out : DefectBoundOfSeedOutsideCutoff) δ₀ n hT C (max K0 (‖firstRepBasePointAtOne‖ + 1))
  obtain ⟨δA, hδA, m, hm, K₁, KA, hKA, hAg⟩ := (Fact.out : ExponentialDecayInPinnedSet) δ₀ n hT C
  obtain ⟨δL, hδL, KL, hKL, hLow⟩ := (Fact.out : PinnedEnergyLeDensityIntegral) δ₀ n hT C
  obtain ⟨δZ, hδZ, hZB⟩ := (Fact.out : PotentialBoundOnTransitionZone)
  obtain ⟨KZ, hKZ, hZ⟩ := hZB δ₀ n hT C
  obtain ⟨cs, hcs0, hcs⟩ := exists_abs_deriv_smoothTransition_le
  set Q := 3 * residualBoundConstant ^ 2 * (cs + KZ + 1) ^ 2 with hQ
  set Kε := 8 + Q + ‖diagonalImagUnit‖ ^ 2 with hKε
  have hQ0 : 0 ≤ Q := by positivity
  have hKε0 : 0 ≤ Kε := by positivity
  set Θ := K2 * (Q * KA * KL) with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  set j := max 2 (Real.log (2 * Θ + 1) / m) with hjdef
  have hj2 : 2 ≤ j := le_max_left _ _
  have hexp : Real.exp (-m * j) ≤ 1 / (2 * Θ + 1) := by
    have h1 : Real.log (2 * Θ + 1) ≤ m * j := by
      have := le_max_right 2 (Real.log (2 * Θ + 1) / m)
      rw [← hjdef] at this
      have := (div_le_iff₀ hm).1 this
      linarith
    rw [one_div, ← Real.exp_log (show 0 < 2 * Θ + 1 by positivity), ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  set F := Real.exp (m * j) with hF
  set Kd := 2 * K2 * (4 + Kε * max C 0 + Q * KA * F) with hKd
  have hKd0 : 0 ≤ Kd := by positivity
  set δ₁ := min (min δA δL) (min (min δZ residualBoundScale) 1) with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min (lt_min hδA hδL) (lt_min (lt_min hδZ residualBoundScale_pos) one_pos)
  have hδA' : δ₁ ≤ δA := (min_le_left _ _).trans (min_le_left _ _)
  have hδL' : δ₁ ≤ δL := (min_le_left _ _).trans (min_le_right _ _)
  have hδZ' : δ₁ ≤ δZ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδP' : δ₁ ≤ residualBoundScale := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1' : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ₁, hδ₁pos, j, K₁, max (max K0 Kd) (KA * KL * Kd + KA * F), hj2,
    lt_of_lt_of_le hK0 ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω Y ζ lam Xp R W ε v c δ hpin hδ hδ0 hdom hsol
  have H : IntegralEstimateHypotheses S Ω Y ζ lam Xp C j R K₁ W ε v δ₁ δ δ₀ n c :=
    ⟨hpin, hδ, hδ0, hdom, hsol, hT, hj2, hδ1', hδ₁pos⟩
  have hε0 := H.eps_nonneg
  have hε1 := H.eps_le_one
  have hv0 := H.volumeBound_nonneg
  have hjR := H.level_add_ten_le_maxDepth
  obtain ⟨α, φ, hugf, hugsol, hsmall, c', hcfg', heq', hloc'⟩ := H.exists_unitaryGauge_and_interpolated_configuration
  have hugz : ∀ δ', δ₁ ≤ δ' → S.IsUnitaryGaugeSolutionOnPositive c lam δ₀ δ' α φ := fun δ' h =>
    ⟨H.isSmoothConfiguration, hugf, fun a x hx => by linarith [hsmall a x hx], hugsol⟩
  have hNear : S.IsNearSeedOrbit c {p | 0 ≤ S.depth p} 1 := fun a x hx =>
    (hdom.2 a x hx).trans_le (by linarith [hT.radius_pos_and_le.2])
  have hG : ∀ p ∉ {p | 0 ≤ S.depth p}, p ∈ Y ∧ lam =ᶠ[𝓝 p] fun _ => 1 := by
    intro p hp
    simp only [mem_ofPred_eq, not_le] at hp
    refine ⟨H.mem_boundedDepthSet_of_depth_le (by linarith), ?_⟩
    filter_upwards [(isOpen_lt H.continuous_depth continuous_const).mem_nhds (show S.depth p < 0 from hp)] with q hq
    have hq' : S.depth q < 0 := hq
    exact hpin.isCouplingBoost.eq_one_of_depth_le q (by linarith)
  have hC0' := hC0 X 𝒜 B S Ω Y ζ R W ε v hpin.quantitativeControl hε0 1 lam Xp c _ zero_le_one le_rfl
    hpin.isCouplingBoost.contMDiff H.mem_domain_of_lam_ne_one hpin.isInteriorPerturbation hsol hNear hG
  have hχsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => stepCutoff (j + 3) (S.depth p)) :=
    Real.smoothTransition.contDiff.comp_contMDiff (contMDiff_const.sub H.admissible.contMDiff_depth)
  have hχY : tsupport (fun p => stepCutoff (j + 3) (S.depth p)) ⊆ Y := by
    refine (tsupport_subset_of_isClosed (isClosed_le H.continuous_depth continuous_const) (F := {p | S.depth p ≤ j + 4}) fun p hp => ?_).trans
      fun p hp => H.mem_boundedDepthSet_of_depth_le (le_trans hp (by linarith))
    by_contra h
    simp only [mem_ofPred_eq, not_le] at h
    exact hp (stepCutoff_eq_zero_of_add_one_le (by linarith))
  have hχO : tsupport (fun p => 1 - stepCutoff (j + 3) (S.depth p)) ⊆ {p | j + 2 < S.depth p} := by
    refine (tsupport_subset_of_isClosed (isClosed_le continuous_const H.continuous_depth) (F := {p | j + 3 ≤ S.depth p}) fun p hp => ?_).trans
      fun p hp => by simp only [mem_ofPred_eq] at hp ⊢; linarith
    by_contra h
    simp only [mem_ofPred_eq, not_le] at h
    exact hp (by rw [stepCutoff_eq_one_of_le h.le]; ring)
  have hD1 := hKey X 𝒜 B S Ω Y ζ R W ε v hpin.quantitativeControl hε0 c' _ _ hε1 hcfg' hχsm
    (fun p => ⟨stepCutoff_nonneg _ _, stepCutoff_le_one _ _⟩) hχY (isOpen_lt continuous_const H.continuous_depth) hχO
    (fun p hp => H.admissible.cutoff_eq_one_of_neg_one_le_depth p (by simp only [mem_ofPred_eq] at hp; linarith)) (H.isLocallyGaugeEquivalent_seed_of_depth_gt hloc')
    (H.norm_matterField_selfDualFieldStrength_le_max hC0' hcfg' heq' hloc' hsmall)
  have hD01 := H.cutoffDefectEnergy_le_of_eq_near hcfg' heq'
  have hZ' := hZ X 𝒜 B S Ω Y ζ R W ε v hpin.quantitativeControl hε0 j lam c α φ hjR hpin.isCouplingBoost.contMDiff
    (fun p hp => hpin.isCouplingBoost.eq_one_of_depth_le p hp) (hugz δZ hδZ') H.isPinnedSolutionOn_setOf_depth_pos
  have hR := H.weightedIntegral_sqResidual_le hugf hugsol hsmall hcfg' heq' hloc' hKZ.le hZ' hδP' hcs0 hcs
  have hA1 := hAg X 𝒜 B S Ω Y ζ R W ε v hpin.quantitativeControl hε0 j lam c α φ hj2 hjR
    (H.eps_le_pinchingRadius.trans hδA') hpin.isCouplingBoost (hugz δA hδA') (j + 3 / 4) (by linarith) (by linarith)
  rw [show j + 3 / 4 + 1 / 4 = j + 1 by ring] at hA1
  have hA3 := hAg X 𝒜 B S Ω Y ζ R W ε v hpin.quantitativeControl hε0 j lam c α φ hj2 hjR
    (H.eps_le_pinchingRadius.trans hδA') hpin.isCouplingBoost (hugz δA hδA') (3 / 4) le_rfl (by linarith)
  rw [show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num] at hA3
  have hL1 := hLow X 𝒜 B S Ω Y ζ R W ε v hpin.quantitativeControl hε0 lam c α φ (by linarith) hε1 (hugz δL hδL')
  obtain ⟨hI0, hI⟩ := H.weightedIntegral_localDefectDensity_nonneg_and_le
  have hS0 : 0 ≤ S.windowedMatterNormSq φ :=
    (frameGeometry_integralProperties (B := B) S).integral_nonneg fun a x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE : Real.exp (-m * (j + 3 / 4)) ≤ Real.exp (-m * j) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsmall' : K2 * (Q * KA * KL * Real.exp (-m * (j + 3 / 4))) ≤ 1 / 2 := by
    have h1 : K2 * (Q * KA * KL * Real.exp (-m * (j + 3 / 4))) ≤ Θ * (1 / (2 * Θ + 1)) := by
      rw [hΘ, show K2 * (Q * KA * KL * Real.exp (-m * (j + 3 / 4))) =
        K2 * (Q * KA * KL) * Real.exp (-m * (j + 3 / 4)) by ring]
      exact mul_le_mul_of_nonneg_left (hE.trans hexp) hΘ0
    have h2 : Θ * (1 / (2 * Θ + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hmain0 := le_mul_add_of_absorption_chain hD01 hD1 hR hA1
    hL1 hI hI0 hK2.le hQ0 hKA.le hKL.le (Real.exp_pos _).le (Real.exp_pos _).le hε0 hε1 hv0 hKε0
    (le_max_left C 0) (le_max_right C 0) hsmall'
  have hmain : S.cutoffDefectEnergy ζ (fun p => stepCutoff j (S.depth p)) c ≤ Kd * (v + ε) := by rw [hKd]; exact hmain0
  have hE3 : Real.exp (-m * (3 / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine ⟨fun a x hx => (hC0' a x hx).1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_, ?_⟩
  · exact hmain.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (by linarith))
  · have h3 := le_mul_add_of_bound_chain (H.weightedIntegral_distSeedOrbit_sq_le_of_isUnitaryGauge hugf) hA3
      hE3 (Real.exp_pos _).le hS0 hL1 hI hmain hKA.le hKL.le
      (Real.exp_pos _).le hε0 hε1 hv0
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

instance instFactAprioriIntegralEstimate
    [Fact ExponentialDecayInPinnedSet] [Fact PinnedEnergyLeDensityIntegral] [Fact DefectBoundOfSeedOutsideCutoff] [Fact UniformBoundOfPerturbedSolution] [Fact PotentialBoundOnTransitionZone] [Fact CutoffInterpolationResidualBound]
    [Fact GlobalUnitaryGaugePatching] [Fact LocalUnitaryGaugeExistsUnique] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent] [Fact SeedAndUnitaryGaugeReduction] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties] [Fact SeedOrbitPolynomialBound] : Fact APrioriIntegralEstimates := ⟨aPrioriIntegralEstimate⟩

end MonopoleEquations
