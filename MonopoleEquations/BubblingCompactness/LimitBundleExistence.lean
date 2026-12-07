import MonopoleEquations.BubblingCompactness.LimitTransitionConstruction
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open LimitConfigurationConvergence in
theorem existsLimitBundle_holds [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact GaugeLimitsDifferByTransform]
    [Fact FieldStrengthPullbackNaturality] [Fact SmoothExtensionAcrossShadowRays] [Fact CurvatureGaugeCovariant] : ExistsLimitBundle := by
  unfold ExistsLimitBundle ForallSequencesOfBundles
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M' Bn M c hP S g c' h
  choose T hTu hTc hTA hTΦ using exists_limit_gaugeTransition hP h
  let B' : LiftedPrincipalBundle P 𝒜 :=
    { liftedTransition := limitTransition B T
      contDiffOn_liftedTransition := contDiffOn_limitTransition hTu
      liftedTransition_mem_unitary := limitTransition_mem_unitary hTu
      exists_isIneffectiveCentral_mul_eq := fun a b d x hx => by
        obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b d x hx
        exact ⟨z, hz, eventually_limitTransition_cocycle h hTu hTc hx hz hev⟩ }
  refine ⟨B', ⟨fun a b x hx => ⟨rfl, rfl⟩, fun a b d x hx => ?_⟩, fun a b => hTc a b,
    fun M₁ hM₁ => ⟨⟨h.isSmooth_potential, fun a b x hx => ?_⟩, ⟨h.isSmooth_matterField, fun a b x hx => ?_⟩⟩⟩
  · obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b d x hx
    have e1 := (eventually_limitTransition_cocycle h hTu hTc hx hz hev).self_of_nhds
    have e2 := hev.self_of_nhds
    show limitTransition B T a b x * limitTransition B T b d (𝒜.transition a b x) * star (limitTransition B T a d x) = _
    rw [e1, e2, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (limitTransition_mem_unitary hTu a d x hx.2),
      Unitary.mul_star_self_of_mem (B.liftedTransition_mem_unitary a d x hx.2)]
  · rw [hM₁]; exact hTA a b hx
  · rw [hTΦ a b x hx]; rfl

instance instFactRootBundle
    [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact GaugeLimitsDifferByTransform]
    [Fact FieldStrengthPullbackNaturality] [Fact SmoothExtensionAcrossShadowRays] [Fact CurvatureGaugeCovariant] : Fact ExistsLimitBundle := ⟨existsLimitBundle_holds⟩

end MonopoleEquations
