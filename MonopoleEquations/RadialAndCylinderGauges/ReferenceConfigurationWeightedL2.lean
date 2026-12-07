import MonopoleEquations.RadialAndCylinderGauges.ReferenceConfigurationAsymptotics
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace DefectDensityGaugeInvariance
open PlanarFieldEquations

theorem negationLift_eq_rotationLift_neg_pi [Fact FrameChangeActionProperties] : negationLift = rotationLift (-Real.pi) imaginaryUnitGauge := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h

theorem imaginaryUnitGauge_mem_unitary [Fact FrameChangeActionProperties] : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h

theorem defectDensity_mul_volumeDensity_neg [Fact FrameChangeActionProperties] [Fact ConformalCoordChangeCovariance] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] (t₀ t' : ℝ) {c : ℂ → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hceq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) (z : ℂ) :
    planarDefectDensity t₀ t' (warpedMetric 0) c (-z) * (warpedMetric 0).volumeDensity (-z) = planarDefectDensity t₀ t' (warpedMetric 0) c z * (warpedMetric 0).volumeDensity z := by
  by_cases hz : z = 0
  · rw [hz, neg_zero]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hChg := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 h0).2.2.2.1
  obtain ⟨-, hpt⟩ := (Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ hChg imaginaryUnitGauge imaginaryUnitGauge_mem_unitary c hc
  obtain ⟨hvol, -, hdfc, -⟩ := hpt z hz
  have hloc : ∀ᶠ x in 𝓝 z, (warpedMetric 0).logConformalFactor x = (warpedMetric 0).logConformalFactor x ∧ (warpedMetric 0).firstFiberWarp x = (warpedMetric 0).firstFiberWarp x ∧ (warpedMetric 0).secondFiberWarp x = (warpedMetric 0).secondFiberWarp x ∧
      fieldPullback (fun z => -z) (fun _ => rotationLift (-Real.pi) imaginaryUnitGauge) c x = c x := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with x hx
    refine ⟨rfl, rfl, rfl, ?_⟩
    show fieldSymmetryAction (rotationLift (-Real.pi) imaginaryUnitGauge) (c (-x)) = c x
    rw [← negationLift_eq_rotationLift_neg_pi, ← hceq x hx]
  have hd := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.2 _ _ _ _ z hloc).2.1 t₀ t'
  rw [(hdfc t₀ t').2] at hd
  rw [hd, hvol]
  simp

theorem integrableOn_defectDensity_mul_volumeDensity [Fact PlaneIntegrabilityEquivalence] [Fact EquationsChartCompatibility] [Fact GaugeActionCoordFormulas] [Fact PointwiseSumOfSquaresIdentity] [Fact ConformalCoordChangeCovariance] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties]
    [Fact SeedReferenceProperties] [Fact BranchedCylinderCoverProperties] {t₀ t' : ℝ} (ht : 0 < t₀) (ht' : 0 < t') {e : ℂ → BoundedPolynomialMap} (he : ∀ z, (e z).IsEquivariant)
    (hrot : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1)) {cU : ℂ → FieldSpace} (hcU : ContDiff ℝ ∞ cU)
    (hfin : Integrable fun u => planarDefectDensity t₀ t' branchedCoverMetric cU u * branchedCoverMetric.volumeDensity u) {k : ℂ → GaugeAmbientAlgebra 2 2} (hk : IsSmoothUnitaryGauge Set.univ k)
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hceq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)))
    (hcf : toCylinderFrame c = planarGaugeAction (cylinderMetric 0) k (toCylinderFrameOfBranched cU)) :
    IntegrableOn (fun z => planarDefectDensity t₀ t' (warpedMetric 0) c z * (warpedMetric 0).volumeDensity z) puncturedPlane := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcUo : ContDiffOn ℝ ∞ cU puncturedPlane := hcU.contDiffOn
  have hX : ContDiff ℝ ∞ (toCylinderFrameOfBranched cU) := ((Fact.out : BranchedCylinderCoverProperties).2.1 cU).2.2.2.1 hcUo
  have hmC : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source
  obtain ⟨-, hCz, -⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e c c hc hc he
  obtain ⟨-, -, hU3⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e cU cU hcUo hcUo he
  set Fz : ℂ → ℝ := fun z => planarDefectDensity t₀ t' (warpedMetric 0) c z * (warpedMetric 0).volumeDensity z with hFz
  have hFw : ∀ w, Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2 = planarDefectDensity t₀ t' (cylinderMetric 0) (toCylinderFrameOfBranched cU) w * (cylinderMetric 0).volumeDensity w := by
    intro w
    obtain ⟨-, -, -, hd, hv⟩ := hCz 0 h0 w
    rw [hFz]; dsimp only
    rw [← hd, hv, hcf, defectDensity_gaugeAction hmC hk hX.contDiffOn (Set.mem_univ w)]; ring
  have hcont : Continuous fun w => Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2 := by
    have e : (fun w => Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2) =
        fun w => planarDefectDensity t₀ t' (cylinderMetric 0) (toCylinderFrameOfBranched cU) w * (cylinderMetric 0).volumeDensity w := funext hFw
    rw [e]
    have h1 := (((Fact.out : PointwiseSumOfSquaresIdentity) (cylinderMetric 0) Set.univ hmC t₀ t' (toCylinderFrameOfBranched cU) ht ht' hX.contDiffOn).2.2.1).continuousOn
    have hσ := hmC.contDiffOn_logConformalFactor.continuousOn; have hP := hmC.contDiffOn_firstFiberWarp.continuousOn; have hQ := hmC.contDiffOn_secondFiberWarp.continuousOn
    rw [continuousOn_univ] at h1 hσ hP hQ
    exact h1.mul ((Real.continuous_exp.comp (continuous_const.mul hσ)).mul (hP.mul hQ))
  have hper : ∀ w, Fz (Complex.exp (w + piMulI)) * ‖Complex.exp (w + piMulI)‖ ^ 2 =
      Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2 := by
    intro w
    have : Complex.exp (w + piMulI) = -Complex.exp w := by
      rw [Complex.exp_add, show piMulI = (Real.pi : ℂ) * Complex.I from rfl, Complex.exp_pi_mul_I]; ring
    rw [this, norm_neg, hFz]; dsimp only; rw [defectDensity_mul_volumeDensity_neg t₀ t' hc hceq]
  have h2 : ∀ w, Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2 =
      (fun u => planarDefectDensity t₀ t' branchedCoverMetric cU u * branchedCoverMetric.volumeDensity u) (expTwoThirds w) * (2 / 3 * ‖expTwoThirds w‖) ^ 2 := by
    intro w
    obtain ⟨-, -, -, hd, hv⟩ := hU3 hrot w
    rw [hFw, hd, hv]; ring
  exact ((Fact.out : PlaneIntegrabilityEquivalence) _ Fz _ hcont hper (fun w => rfl) h2).2 hfin

theorem eventually_hyperbolicPlaneProductMetric_eq_warpedMetric_zero [Fact InterpolatedMetricFamilyProperties] (c : ℂ → FieldSpace) {z : ℂ} (hz : 1 < ‖z‖) :
    ∀ᶠ x in 𝓝 z, hyperbolicPlaneProductMetric.logConformalFactor x = (warpedMetric 0).logConformalFactor x ∧ hyperbolicPlaneProductMetric.firstFiberWarp x = (warpedMetric 0).firstFiberWarp x ∧ hyperbolicPlaneProductMetric.secondFiberWarp x = (warpedMetric 0).secondFiberWarp x ∧ c x = c x := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hO : IsOpen {x : ℂ | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hO.mem_nhds hz] with x hx
  obtain ⟨h1, h2, h3⟩ := (((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 h0).2.2.2.2 x).1 (le_of_lt hx)
  exact ⟨by rw [h1]; rfl, by rw [h2]; rfl, by rw [h3]; rfl, rfl⟩

theorem volumeDensity_warpedMetric_zero_eq_coshWeight [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : 1 ≤ ‖z‖) : (warpedMetric 0).volumeDensity z = coshWeight z := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := (((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 h0).2.2.2.2 z).1 hz
  simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, h1, h2, h3, coshWeight, mul_zero, Real.exp_zero, one_mul]

theorem allDerivsWeightedL2AwayFromOrigin_sub_referenceConfiguration [Fact AwayFromOriginCalculus] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] {t₀ t' δ : ℝ}
    (hTail : ∀ (R : ℝ) (c : ℂ → FieldSpace), 1 ≤ R → ContDiffOn ℝ ∞ c {z | R < ‖z‖} →
      (∀ z : ℂ, R < ‖z‖ → fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 ∧ InSlice δ (spinorField c z)) →
      IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) {z | R < ‖z‖} →
      ∃ R' d, 0 < d ∧ ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' d j C (c - hyperbolicProductSeed))
    (y : Fin 4 → ℝ) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    (hsf : ∀ z : ℂ, R₀ < ‖z‖ → fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 ∧ InSlice δ (spinorField c z))
    (hint : IntegrableOn (fun z => planarDefectDensity t₀ t' (warpedMetric 0) c z * (warpedMetric 0).volumeDensity z) puncturedPlane) : AllDerivsWeightedL2AwayFromOrigin (c - referenceConfiguration 0 y) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsub : {z : ℂ | R₀ < ‖z‖} ⊆ puncturedPlane := by
    intro z hz h0'
    simp only [Set.mem_singleton_iff] at h0'
    simp only [Set.mem_setOf_eq, h0', norm_zero] at hz; linarith
  have hmeas : MeasurableSet {z : ℂ | R₀ < ‖z‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hint' : IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) {z | R₀ < ‖z‖} := by
    refine (hint.mono_set hsub).congr_fun (fun z hz => ?_) hmeas
    have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hR₀ hz
    have hd := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.2 _ _ _ _ z (eventually_hyperbolicPlaneProductMetric_eq_warpedMetric_zero c hz1)).2.1 t₀ t'
    simp only; rw [hd, volumeDensity_warpedMetric_zero_eq_coshWeight hz1.le]
  obtain ⟨R', d, hd, hj⟩ := hTail R₀ c hR₀ (hc.mono hsub) hsf hint'
  have hcr := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 0 h0 y)
  refine ((Fact.out : AwayFromOriginCalculus) FieldSpace FieldSpace FieldSpace).2.1 (c - referenceConfiguration 0 y) (c - hyperbolicProductSeed) R₀ d (hc.sub hcr.1) hd.le
    (fun z hz => ?_) (fun j => ⟨R', hj j⟩)
  simp only [Pi.sub_apply]; rw [hcr.2.1 z (hR₀.trans hz.le)]

end DefectDensityGaugeInvariance
end MonopoleEquations
