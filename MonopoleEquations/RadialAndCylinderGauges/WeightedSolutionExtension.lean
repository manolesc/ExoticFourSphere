import MonopoleEquations.RadialAndCylinderGauges.BranchedCoverMetricSolution
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverPerturbedEquations
open PlanarFieldEquations

theorem continuous_volumeDensity {m : WarpedMetric} (hm : m.IsSmoothPositiveOn Set.univ) : Continuous m.volumeDensity := by
  have hσ : Continuous m.logConformalFactor := (contDiffOn_univ.mp hm.contDiffOn_logConformalFactor).continuous
  have hP : Continuous m.firstFiberWarp := (contDiffOn_univ.mp hm.contDiffOn_firstFiberWarp).continuous
  have hQ : Continuous m.secondFiberWarp := (contDiffOn_univ.mp hm.contDiffOn_secondFiberWarp).continuous
  show Continuous fun z => Real.exp (2 * m.logConformalFactor z) * (m.firstFiberWarp z * m.secondFiberWarp z)
  fun_prop

theorem integrable_defectDensity_branchedCoverMetric [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] [Fact PlaneIntegrabilityEquivalence] [Fact PointwiseSumOfSquaresIdentity]
    [Fact BranchedCoverMetricProperties] {t₀ t' : ℝ} (ht₀ : 0 < t₀) (ht' : 0 < t') {e : ℂ → BoundedPolynomialMap}
    (he : ∀ z, (e z).IsEquivariant) (hsym : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1))
    {c' : ℂ → FieldSpace} (hc' : ContDiffOn ℝ ∞ c' puncturedPlane) {y : Fin 4 → ℝ} (hg : IsSmoothUnitaryGauge Set.univ (torusExpIm (-y)))
    {cU : ℂ → FieldSpace} (hcU : ContDiff ℝ ∞ cU) (hGc : toCylinderFrameOfBranched cU = planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c'))
    (hint : IntegrableOn (fun z => planarDefectDensity t₀ t' (warpedMetric 0) c' z * (warpedMetric 0).volumeDensity z) puncturedPlane) :
    Integrable fun u => planarDefectDensity t₀ t' branchedCoverMetric cU u * branchedCoverMetric.volumeDensity u := by
  have hmU : branchedCoverMetric.IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCoverMetricProperties).1
  let Fz : ℂ → ℝ := fun z => planarDefectDensity t₀ t' (warpedMetric 0) c' z * (warpedMetric 0).volumeDensity z
  let Fu : ℂ → ℝ := fun u => planarDefectDensity t₀ t' branchedCoverMetric cU u * branchedCoverMetric.volumeDensity u
  let F : ℂ → ℝ := fun w => Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2
  have hC1 := (Fact.out : EquationsChartCompatibility) t₀ t' e c' c' hc' hc' he
  have hC2 := (Fact.out : EquationsChartCompatibility) t₀ t' e cU cU hcU.contDiffOn hcU.contDiffOn he
  obtain ⟨-, -, -, hz⟩ := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ cylinderMetric_zero_isSmoothPositiveOn_univ (torusExpIm (-y)) hg (toCylinderFrame c')
    (contDiff_toCylinderFrame_of_contDiffOn hc').contDiffOn
  have hFu : ∀ w, F w = Fu (expTwoThirds w) * (2 / 3 * ‖expTwoThirds w‖) ^ 2 := by
    intro w
    obtain ⟨-, -, -, -, -, -, -, -, -, hD, -⟩ := hz w (Set.mem_univ _)
    have a1 := hC1.2.1 0 ⟨le_rfl, zero_le_one⟩ w
    have a2 := hC2.2.2 hsym w
    have hd := hD t₀ t'
    rw [← hGc] at hd
    simp only [F, Fz, Fu]
    rw [← a1.2.2.2.1, ← a2.2.2.2.1, hd, mul_assoc, mul_assoc, ← a1.2.2.2.2, ← a2.2.2.2.2]
  have hFuc : Continuous Fu := by
    have hd : Continuous (planarDefectDensity t₀ t' branchedCoverMetric cU) := contDiffOn_univ.mp
      ((Fact.out : PointwiseSumOfSquaresIdentity) branchedCoverMetric Set.univ hmU t₀ t' cU ht₀ ht' hcU.contDiffOn).2.2.1 |>.continuous
    exact hd.mul (continuous_volumeDensity hmU)
  have hexpU : Continuous expTwoThirds := Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcont : Continuous F := by
    have e : F = fun w => Fu (expTwoThirds w) * (2 / 3 * ‖expTwoThirds w‖) ^ 2 := funext hFu
    rw [e]
    exact (hFuc.comp hexpU).mul ((continuous_const.mul (continuous_norm.comp hexpU)).pow 2)
  have h2 : ∀ v, F (v + 2 * piMulI) = F v := by
    intro v; simp only [F, exp_add_two_mul_piMulI]
  have hper : ∀ w, F (w + piMulI) = F w := by
    intro w
    calc F (w + piMulI) = F (w + piMulI + 2 * piMulI) := (h2 _).symm
      _ = F (w + 3 * piMulI) := by congr 1; ring
      _ = F w := by rw [hFu, hFu, expTwoThirds_add_three_mul_piMulI]
  exact ((Fact.out : PlaneIntegrabilityEquivalence) F Fz Fu hcont hper (fun w => rfl) hFu).1 hint

theorem norm_snd_le_two_of_eq_toBranchedFrame [Fact FrameChangeActionProperties] [Fact BranchedCoverMetricProperties] {R₁ : ℝ} (hR : 2 ≤ R₁) {c' cU : ℂ → FieldSpace} {y : Fin 4 → ℝ}
    (hb : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖(c' z).snd‖ ≤ 2) (hext : ∀ u, u ≠ 0 → cU u = toBranchedFrame y c' u) :
    ∀ u : ℂ, R₁ ^ (2 / 3 : ℝ) ≤ ‖u‖ → ‖(cU u).snd‖ ≤ 2 := by
  intro u hu
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; linarith [one_lt_rpow_two_thirds_of_two_le hR]
  rw [hext u hu0, norm_toBranchedFrame_snd]
  apply hb
  rw [((Fact.out : BranchedCoverMetricProperties).2.1 u).1]
  calc R₁ = (R₁ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by linarith)]; norm_num
    _ ≤ ‖u‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hu (by norm_num)

end BranchedCoverPerturbedEquations
open BranchedCoverPerturbedEquations PlanarFieldEquations

theorem weightedSolutionExtendsToUPlane_holds [Fact ExistsTemporalGaugeNearOrigin] [Fact BranchedFrameDecayBounds] [Fact BranchedOriginRemovable] [Fact WeightedGaugeGroupAction] [Fact TorusGaugeCylinderProperties]
    [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact PlaneIntegrabilityEquivalence] [Fact WeightedSolutionDefectIntegrable] [Fact TypeClassificationProperties] [Fact GaugeActionCoordFormulas] [Fact BranchedCoverMetricProperties]
    [Fact AdmissiblePerturbationOperations] [Fact FrameChangeActionProperties] [Fact FieldEquationsCoordFormulas] [Fact PointwiseSumOfSquaresIdentity] : WeightedSolutionExtendsToUPlane := by
  intro t₀ t' ht₀ ht' R₁ R₂ e hR₁ hP y hy c hc
  have hTT := mem_allTypes_of_mem_positiveClassTypes hy
  have hI : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have he : ∀ z, (e z).IsEquivariant := hP.isEquivariant
  have hsym := eq_conjugate_rotationLift_neg_of_admissiblePerturbation hP
  have hWG := (Fact.out : WeightedGaugeGroupAction) 0 hI y
  obtain ⟨g, hg, -, s₁, hs₁⟩ := (Fact.out : ExistsTemporalGaugeNearOrigin) 0 hI y c hc.1.weightedConfiguration
  have hN : BoundedWeightedSolution t₀ t' 0 y R₁ e (planarGaugeAction (warpedMetric 0) g c) :=
    (hWG.2.2.2.2.2.2.2.2 t₀ t' R₁ e c _ he (by linarith) ⟨g, hg, fun z _ => rfl⟩ hc).1
  have hcfg : WeightedConfiguration 0 y (planarGaugeAction (warpedMetric 0) g c) := hN.1.weightedConfiguration
  obtain ⟨hsm', heqv', -⟩ := hWG.2.2.2.2.2.2.2.1 _ hcfg
  obtain ⟨ρ, hρ, hρ8, h1, h2, h3, h4, h5, hrad⟩ := (Fact.out : BranchedFrameDecayBounds) y hTT _ s₁ hcfg hs₁
  have hgi : IsSmoothUnitaryGauge Set.univ (torusExpIm (-y)) := ((Fact.out : TorusGaugeCylinderProperties) (-y)).2.1
  obtain ⟨-, -, -, hT⟩ := ((Fact.out : TorusGaugeCylinderProperties) y).2.2 _ hsm' heqv'
  obtain ⟨hFsm, hFcu, hExtP⟩ := hT hTT
  have hsol' : ∀ z ∈ puncturedPlane, perturbedEquations (doubletCouplings t₀ t') (warpedMetric 0) e (planarGaugeAction (warpedMetric 0) g c) z = 0 := hN.1.perturbedEquations_eq_zero
  have hsolF := perturbedEquations_branchedCoverMetric_eq_zero he hsym hsm' hsol' hgi hFsm hFcu
  have hsmall : ∀ u : ℂ, ‖u‖ < 1 → polynomialToBranchedFrame e u = 0 := fun u hu =>
    polynomialToBranchedFrame_eq_zero_of_norm_le hR₁ hP (le_of_lt (lt_trans hu (one_lt_rpow_two_thirds_of_two_le hR₁)))
  have hpb : ∀ u ∈ puncturedDisc (2 * ρ), ‖u‖ < 1 := by
    intro u hu
    have := mem_ball_zero_iff.mp hu.1
    linarith
  obtain ⟨cU, hcU, hcUeq⟩ := (Fact.out : BranchedOriginRemovable) (doubletCouplings t₀ t') (toBranchedFrame y (planarGaugeAction (warpedMetric 0) g c)) ρ hρ hρ8 hFsm
    h1 h2 h3 h4 h5 (fun u hu => ⟨hrad u hu, by
      rw [← perturbedEquations_eq_fieldEquations_of_eq_zero (hsmall u (hpb u hu))]; exact hsolF u hu.2⟩)
  have hExt : IsBranchedExtension y (planarGaugeAction (warpedMetric 0) g c) cU := ⟨hcU, hcUeq⟩
  obtain ⟨hcUT, -, hEq3⟩ := hExtP cU hExt
  have hsolU := perturbedEquations_branchedCoverMetric_eq_zero he hsym hsm' hsol' hgi hcU.contDiffOn hcUT
  refine ⟨planarGaugeAction (warpedMetric 0) g c, cU, ⟨g, hg, fun z _ => rfl⟩, hExt, ((Fact.out : TypeClassificationProperties).2.1 y).1, hcU, hEq3,
    ?_, norm_snd_le_two_of_eq_toBranchedFrame hR₁ hN.2 hcUeq, ?_⟩
  · intro u
    by_cases hu : u = 0
    · subst hu
      rw [perturbedEquations_eq_fieldEquations_of_eq_zero (hsmall 0 (by simp))]
      have hcont := (contDiff_fieldEquations (Fact.out : BranchedCoverMetricProperties).1 (doubletCouplings t₀ t') hcU).continuous.continuousAt (x := (0 : ℂ))
      have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), fieldEquations (doubletCouplings t₀ t') branchedCoverMetric cU u = 0 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
          with u hu0 hu1
        rw [← perturbedEquations_eq_fieldEquations_of_eq_zero (hsmall u (mem_ball_zero_iff.mp hu1))]
        exact hsolU u hu0
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun u h => h.symm))
    · exact hsolU u hu
  · exact integrable_defectDensity_branchedCoverMetric (by linarith) (by linarith) he hsym hsm' hgi hcU hcUT
      ((Fact.out : WeightedSolutionDefectIntegrable) t₀ t' ht₀ ht' R₁ R₂ e hR₁ hP 0 y _ ((Fact.out : TypeClassificationProperties).2.2.1 y hTT).2.1 hN.1)

instance instFactWeightedSolutionExtendsToUPlane
    [Fact ExistsTemporalGaugeNearOrigin] [Fact BranchedFrameDecayBounds] [Fact BranchedOriginRemovable] [Fact WeightedGaugeGroupAction] [Fact TorusGaugeCylinderProperties]
    [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact PlaneIntegrabilityEquivalence] [Fact WeightedSolutionDefectIntegrable] [Fact TypeClassificationProperties] [Fact GaugeActionCoordFormulas] [Fact BranchedCoverMetricProperties]
    [Fact AdmissiblePerturbationOperations] [Fact FrameChangeActionProperties] [Fact FieldEquationsCoordFormulas] [Fact PointwiseSumOfSquaresIdentity] : Fact WeightedSolutionExtendsToUPlane := ⟨weightedSolutionExtendsToUPlane_holds⟩

end MonopoleEquations
