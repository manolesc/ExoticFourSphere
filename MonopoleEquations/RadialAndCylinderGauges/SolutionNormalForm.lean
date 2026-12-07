import MonopoleEquations.RadialAndCylinderGauges.ReferenceConfigurationWeightedL2
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DefectDensityGaugeInvariance

theorem solutionNormalForm_holds [Fact ExistsSliceGaugeAtInfinity] [Fact TorusGaugeGluing] [Fact ExteriorSolutionExpDecay] [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties]
    [Fact EquationsChartCompatibility] [Fact PlaneIntegrabilityEquivalence] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact GaugeActionCoordFormulas]
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BranchedCoverMetricProperties] [Fact FrameChangeActionProperties] [Fact ConformalCoordChangeCovariance] [Fact PointwiseSumOfSquaresIdentity] [Fact TypeClassificationProperties] [Fact ScaledDerivBigOCalculus] :
    SolutionNormalForm := by
  intro t₀ t' ht₀ ht' R₁ R₂ e hR₁ he h cU hU
  obtain ⟨δ, hδ, hTail⟩ := (Fact.out : ExteriorSolutionExpDecay) t₀ t' ht₀ ht'
  obtain ⟨h3, hFar⟩ := (Fact.out : ExistsSliceGaugeAtInfinity) t₀ t' ht₀ ht' R₁ R₂ e hR₁ he h cU hU
  obtain ⟨S, k₀, γ, hγ, hk₀, hst₀, hSl⟩ := hFar δ hδ
  obtain ⟨y, hyT, p, hp, k, hk, hst, hkl, hkr, hkper⟩ :=
    (Fact.out : TorusGaugeGluing) h γ S k₀ hU.unitary_mem hγ h3 hk₀ hst₀
  have hcUo : ContDiffOn ℝ ∞ cU puncturedPlane := hU.contDiff.contDiffOn
  set X := toCylinderFrameOfBranched cU with hXdef
  have hX : ContDiff ℝ ∞ X := ((Fact.out : BranchedCylinderCoverProperties).2.1 cU).2.2.2.1 hcUo
  have hXper : IsGaugePeriodic h X := (((Fact.out : BranchedCylinderCoverProperties).2.1 cU).2.2.2.2 h hU.unitary_mem).1 hU.isThreefoldEquivariant
  set f := planarGaugeAction (cylinderMetric 0) k X with hfdef
  have hmC : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source
  have hmU : branchedCoverMetric.IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCoverMetricProperties).1
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf : ContDiff ℝ ∞ f :=
    contDiffOn_univ.1 ((Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hmC k hk X hX.contDiffOn).1
  have hfper : IsGaugePeriodic (star imaginaryUnitGauge) f :=
    ((Fact.out : CylinderCoverProperties).2.2.2.2.2 0 h0 h γ k X hU.unitary_mem hγ hk hst hX hXper).1
  set c := ofCylinderFrame f with hcdef
  obtain ⟨hc, hcf, hceq⟩ := (Fact.out : CylinderCoverProperties).2.2.1 f hf hfper
  set Gu : ℂ → GaugeAmbientAlgebra 2 2 := fun w => torusExpIm (-y) w * k w with hGudef
  have hTg : ∀ y', IsSmoothUnitaryGauge Set.univ (torusExpIm y') := fun y' => ((Fact.out : TorusGaugeCylinderProperties) y').2.1
  have hGu : IsSmoothUnitaryGauge Set.univ Gu :=
    ⟨(hTg (-y)).contDiffOn.mul hk.contDiffOn, fun w hw => mul_mem ((hTg (-y)).mem_unitary w hw) (hk.mem_unitary w hw)⟩
  have hGuper : ∀ w, Gu (w + 3 * piMulI) = Gu w := hkper
  have hGup : ∀ w : ℂ, w.re ≤ S - 1 → Gu w = p := by
    intro w hw
    simp only [hGudef, hkl w hw, ← mul_assoc, torusExpIm_neg_mul]
    exact one_mul p
  set gu : ℂ → GaugeAmbientAlgebra 2 2 := fun u => if u = 0 then p else Gu (3 / 2 * Complex.log u) with hgudef
  obtain ⟨hGuO, hGulog⟩ := (Fact.out : BranchedCylinderCoverProperties).2.2.2.1 Gu hGu hGuper
  have hgu : IsSmoothUnitaryGauge Set.univ gu := isSmoothUnitaryGauge_comp_log_extend hp hGu hGuO hGup
  have hguexp : ∀ w, gu (expTwoThirds w) = Gu w := fun w => by
    have hne : expTwoThirds w ≠ 0 := Complex.exp_ne_zero _
    simp only [hgudef]; rw [if_neg hne]; exact hGulog w
  set cU' := planarGaugeAction branchedCoverMetric gu cU with hcU'def
  have hGF := (Fact.out : GaugeActionCoordFormulas)
  have hguO : IsSmoothUnitaryGauge puncturedPlane gu := ⟨hgu.contDiffOn.mono (Set.subset_univ _), fun u _ => hgu.mem_unitary u trivial⟩
  have hXU : toCylinderFrameOfBranched cU' = planarGaugeAction (cylinderMetric 0) Gu X := by
    rw [hcU'def, (Fact.out : BranchedCylinderCoverProperties).2.2.2.2 gu cU hguO hcUo]
    congr 1; funext w; exact hguexp w
  have hGuX : planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) f = planarGaugeAction (cylinderMetric 0) Gu X := by
    funext w; exact ((hGF (cylinderMetric 0) Set.univ hmC (torusExpIm (-y)) (hTg (-y)) X hX.contDiffOn).2.1 k hk w trivial).symm
  have hext : IsBranchedExtension y c cU' := by
    refine ⟨contDiffOn_univ.1 (hGF branchedCoverMetric Set.univ hmU gu hgu cU hU.contDiff.contDiffOn).1, fun u hu => ?_⟩
    have e3 := (((Fact.out : TorusGaugeCylinderProperties) y).2.2 c hc hceq).2.2.1 u hu
    rw [e3.1, hcf, hGuX, ← hXU, ((Fact.out : BranchedCylinderCoverProperties).2.1 cU').1 u hu]
  have hueq : GaugeEquivalent cU' cU := by
    refine ⟨fun u => star (gu u), isSmoothUnitaryGauge_star hgu, ?_⟩
    funext u
    have hsm : ContDiffOn ℝ ∞ cU Set.univ := hU.contDiff.contDiffOn
    rw [hcU'def, ← (hGF branchedCoverMetric Set.univ hmU _ (isSmoothUnitaryGauge_star hgu) cU hsm).2.1 gu hgu u trivial]
    have : ((fun u => star (gu u)) * gu) = 1 := by
      funext v; exact Unitary.star_mul_self_of_mem (hgu.mem_unitary v trivial)
    rw [this, (hGF branchedCoverMetric Set.univ hmU _ (isSmoothUnitaryGauge_star hgu) cU hsm).2.2.1 u trivial]
  have hrot : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1) := fun z => by
    have := he.eq_conj_rotation z; rwa [exp_neg_pi_mul_I, neg_one_mul] at this
  have hsol : ∀ z ∈ puncturedPlane, perturbedEquations (doubletCouplings t₀ t') (warpedMetric 0) e c z = 0 := by
    intro z hz
    have hz0 : z ≠ 0 := hz
    have hw : Complex.exp (Complex.log z) = z := Complex.exp_log hz0
    obtain ⟨hEq, -, hU3⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e cU cU hcUo hcUo he.isEquivariant
    have h1 : perturbedEquations (doubletCouplings t₀ t') (cylinderMetric 0) (polynomialToCylinderFrame e) X (Complex.log z) = 0 := by
      rw [(hU3 hrot _).1, hU.eqn_eq_zero, map_zero]
    obtain ⟨-, hCz, -⟩ := (Fact.out : EquationsChartCompatibility) t₀ t' e c c hc hc he.isEquivariant
    have h2 := (hCz 0 h0 (Complex.log z)).1
    rw [hcf, hw, hfdef, perturbedEquations_gaugeAction hmC hk hX.contDiffOn trivial _ _ (hEq _), h1, map_zero] at h2
    exact eq_zero_of_equationSymmetryAction_eq_zero (rotationLift_one_mem_unitary _) h2.symm
  have hbd : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖(c z).snd‖ ≤ 2 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h0'; rw [h0', norm_zero] at hz; linarith
    have hw : Complex.exp (Complex.log z) = z := Complex.exp_log hz0
    have e1 : spinorField c z = spinorPlaneFrame f (Complex.log z) := by rw [← hcf, ((Fact.out : CylinderCoverProperties).2.1 c).2.1, hw]
    have e2 := (((Fact.out : BranchedCylinderCoverProperties).2.1 cU).2.1 (Complex.log z)).2.1
    have e3 : ‖spinorField X (Complex.log z)‖ = ‖spinorField cU (expTwoThirds (Complex.log z))‖ := by
      rw [e2]; unfold spinorPlaneFrame; rw [norm_quaternionMul_quaternionExpJ, norm_quaternionMul_quaternionExpJ]
    show ‖spinorField c z‖ ≤ 2
    rw [e1]; unfold spinorPlaneFrame
    rw [norm_quaternionMul_quaternionExpJ, hfdef, spinorField_gaugeAction hmC hk hX.contDiffOn trivial, norm_groupAction_of_mem_unitary (hk.mem_unitary _ trivial), e3]
    apply hU.norm_snd_le_two
    rw [norm_expTwoThirds, Complex.log_re, Real.rpow_def_of_pos (by linarith)]
    calc Real.exp (Real.log R₁ * (2 / 3)) ≤ Real.exp (Real.log ‖z‖ * (2 / 3)) := by
          gcongr
      _ = Real.exp (2 / 3 * Real.log ‖z‖) := by ring_nf
  have hcfg : WeightedConfiguration 0 y c := by
    obtain ⟨hcr, -, hcrO⟩ := (Fact.out : SeedReferenceProperties).2.2.2.2.2.1 0 h0 y
    have hv : ContDiffOn ℝ ∞ (c - referenceConfiguration 0 y) puncturedPlane := hc.sub hcr
    have hveq : ∀ z ∈ puncturedPlane, (c - referenceConfiguration 0 y) z = fieldSymmetryAction negationLift ((c - referenceConfiguration 0 y) (-z)) := by
      intro z hz; simp only [Pi.sub_apply]; rw [map_sub, ← hceq z hz, ← (hcrO z hz).1]
    have hcU'c : ContDiff ℝ ∞ cU' := hext.1
    have hY : ContDiff ℝ ∞ (toCylinderFrameOfBranched cU') := ((Fact.out : BranchedCylinderCoverProperties).2.1 cU').2.2.2.1 hcU'c.contDiffOn
    have hcY : toCylinderFrame c = planarGaugeAction (cylinderMetric 0) (torusExpIm y) (toCylinderFrameOfBranched cU') := by
      rw [hXU, ← hGuX, hcf]; funext w
      have hGy := hGF (cylinderMetric 0) Set.univ hmC (torusExpIm y) (hTg y) f hf.contDiffOn
      have h1 : torusExpIm y * torusExpIm (-y) = 1 := by
        funext v; have := torusExpIm_neg_mul (-y) v; rwa [neg_neg] at this
      rw [← hGy.2.1 (torusExpIm (-y)) (hTg (-y)) w trivial, h1, hGy.2.2.1 w trivial]
    obtain ⟨ρ, hρ, htip⟩ := exists_scaledDerivBigONearOrigin_sub_referenceConfiguration (hTg y) hcU'c hY hcY hv
    have hint := integrableOn_defectDensity_mul_volumeDensity (by linarith) (by linarith) he.isEquivariant hrot hU.contDiff hU.integrable_defect hk hc hceq hcf
    have hsf : ∀ z : ℂ, max (max R₂ (Real.exp (S + 3))) 1 < ‖z‖ → fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 ∧ InSlice δ (spinorField c z) := by
      intro z hz
      have hz1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
      have hzR : R₂ < ‖z‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hz
      have hzS : Real.exp (S + 3) < ‖z‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hz
      have hz0 : z ≠ 0 := by intro h0'; rw [h0', norm_zero] at hz1; linarith
      refine ⟨?_, ?_⟩
      · have hd := (((Fact.out : SeedReferenceProperties).2.2.2.2.2.2 _ _ _ _ z (eventually_hyperbolicPlaneProductMetric_eq_warpedMetric_zero c hz1)).1 (doubletCouplings t₀ t')).1
        rw [hd]
        have := hsol z hz0
        unfold perturbedEquations at this
        rw [he.eq_zero_of_norm_le_or_ge z (Or.inr hzR.le)] at this
        simpa [BoundedPolynomialMap.eval] using this
      · have hw : Complex.exp (Complex.log z) = z := Complex.exp_log hz0
        have hre : S + 3 < (Complex.log z).re := by
          rw [Complex.log_re]; exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz0)).2 hzS
        have e1 : spinorField c z = spinorPlaneFrame f (Complex.log z) := by rw [← hcf, ((Fact.out : CylinderCoverProperties).2.1 c).2.1, hw]
        rw [e1]; unfold spinorPlaneFrame
        rw [hfdef, spinorField_gaugeAction hmC hk hX.contDiffOn trivial, ← groupAction_quaternionMul_comm, hkr _ hre.le]
        exact hSl _ (by linarith)
    have hfar := allDerivsWeightedL2AwayFromOrigin_sub_referenceConfiguration hTail y hc (le_max_right _ _) hsf hint
    exact ((Fact.out : WeightedVariationCharacterization) 0 h0).2.1 _ hv hveq ⟨ρ, hρ, htip⟩ hfar
  exact ⟨y, hyT, c, cU', ⟨⟨hcfg, hsol⟩, hbd⟩, hext, hueq⟩

instance instFactSolutionNormalForm
    [Fact ExistsSliceGaugeAtInfinity] [Fact TorusGaugeGluing] [Fact ExteriorSolutionExpDecay] [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact TorusGaugeCylinderProperties]
    [Fact EquationsChartCompatibility] [Fact PlaneIntegrabilityEquivalence] [Fact WeightedVariationCharacterization] [Fact AwayFromOriginCalculus] [Fact LeftHalfPlaneExpBoundCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact GaugeActionCoordFormulas]
    [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BranchedCoverMetricProperties] [Fact FrameChangeActionProperties] [Fact ConformalCoordChangeCovariance] [Fact PointwiseSumOfSquaresIdentity] [Fact TypeClassificationProperties] [Fact ScaledDerivBigOCalculus] :
    Fact SolutionNormalForm := ⟨solutionNormalForm_holds⟩

end MonopoleEquations
