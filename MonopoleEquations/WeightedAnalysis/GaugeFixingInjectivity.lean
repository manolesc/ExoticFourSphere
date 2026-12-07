import MonopoleEquations.WeightedAnalysis.RapidDecayCouplingScale
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingIndex
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := by
  rw [ae_iff]
  have : {a : ℂ | ¬ a ∈ originComplement} = {0} := by ext a; simp [originComplement]
  rw [this]; exact measure_singleton 0

theorem eq_zero_of_gaugeFixingCondition_eq_zero [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact RealizationFieldEquationFormulas] [Fact FluxFreeHarmonicVanishes] [Fact StandardScaleOperatorBounds] :
    ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
      ∀ s (Qs : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry), (∀ ζ, Qs ζ = 0 → ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s)
      fun x => (connectionWeight x / D.weightedPairingRatio s x) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (ζ.1 x)) z = 0) → ∀ ζ : rapidEquivariantSubmodule gaugeNegationSymmetry, Qs ζ = 0 →
    (∀ p (hp : p ∈ D.gaugeAlgebraLimitSubspace), 𝒮.sliceScale.innerForm 0 (𝒮.gaugeFixing s 0 (𝒮.infinitesimalAction s 0 (⟨p, hp⟩, 0))) ζ = 0) → ζ = 0 := by
  intro D hD 𝒮 h𝒮 s Qs hQs ζ hζ h0
  obtain ⟨-, -, -, -, -, hz6, hDp⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, hSS, -, -, -, -, -, -, -, hN, -, -, -, -, -, -, -, -, hsym⟩ := hDp D hD
  have hωpos := (Fact.out : WeightProperties).2.2.1.pos
  set zn : ℂ → GaugeAlgebra := fun x => (connectionWeight x / D.weightedPairingRatio s x) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (ζ.1 x) with hzn
  have heq : ∀ z ∈ originComplement, zn z = gaugeNegationSymmetry (zn (-z)) := by
    intro z _
    simp only [hzn, map_smul, (hz6 z).2.2.1, (hsym s z).2.2.2.2.2.2.1]
    rw [ζ.2.2.2 z]
    congr 1
    exact couplingScale_adjointAction_comm _ _
  have hrap := rapid_weighted_couplingScale D hD s ζ.1 ζ.2.1
  have harm := hQs ζ hζ
  have hflux : ∀ p ∈ D.gaugeAlgebraLimitSubspace, ∫ z, couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s)
      (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (zn z) * (D.warpedMetricAt s).volumeDensity z = 0 := by
    intro p hp
    have h1 := h0 p hp
    rw [h𝒮.sliceScale_isStandard.inner_zero_eq_integral] at h1
    have hc : D.configuration s (0 : rapidEquivariantSubmodule fieldNegationSymmetry).1 = D.referenceConfigurationAt s := by
      funext x; simp [CouplingPath.configuration, CouplingPath.variation]
    have hfn : gaugeAlgebraFunction ((⟨p, hp⟩, 0) : D.GaugeAlgebraSectionSpace) = fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x := by
      funext x; simp [gaugeAlgebraFunction]
    rw [← mul_zero (2 : ℝ), ← h1, ← integral_const_mul]
    refine integral_congr_ae (ae_mem_puncturedPlane.mono fun z hz => ?_)
    obtain ⟨-, -, -, hd⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮 s 0
    have hδ := ((hd z hz).2.2.2.2.2.1 (𝒮.infinitesimalAction s 0 (⟨p, hp⟩, 0))).2
    rw [hc] at hδ
    have hloc : D.variation s (𝒮.infinitesimalAction s 0 (⟨p, hp⟩, 0)).1 =ᶠ[𝓝 z]
        planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x := by
      refine Filter.eventuallyEq_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun x hx => ?_
      have := (hd x hx).2.2.2.2.2.2 ((⟨p, hp⟩, 0) : D.GaugeAlgebraSectionSpace)
      rw [hc, hfn] at this
      exact this
    rw [gaugeFixingCondition_congr_of_eventuallyEq _ _ _ _ _ z hloc] at hδ
    simp only [hzn]
    rw [pairing_couplingScale_mul_volumeDensity D hD s z, hδ]
  have hz0 := (Fact.out : FluxFreeHarmonicVanishes) D hD s zn heq hrap harm hflux
  have hall : Set.EqOn ζ.1 (0 : rapidEquivariantSubmodule gaugeNegationSymmetry).1 originComplement := by
    intro z hz
    have h2 := hz0 z hz
    simp only [hzn] at h2
    have hne : connectionWeight z / D.weightedPairingRatio s z ≠ 0 := (div_pos (hωpos z hz) (hN.pos s z hz)).ne'
    have h3 := (smul_eq_zero.1 h2).resolve_left hne
    have h4 : InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (ζ.1 z)) = ζ.1 z := by
      rw [couplingScale_couplingScale]
      ext α; simp only [couplingScale_apply, Pi.mul_apply]
      rw [mul_comm (D.invSqrtTwiceCoupling _), (hSS α.factor).2.1, one_mul]
    rw [← h4, h3]; simp
  exact ((Fact.out : StandardScaleOperatorBounds) GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale h𝒮.sliceScale_isStandard GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale h𝒮.sliceScale_isStandard).1 ζ 0 hall
end GaugeFixingIndex
end MonopoleEquations
