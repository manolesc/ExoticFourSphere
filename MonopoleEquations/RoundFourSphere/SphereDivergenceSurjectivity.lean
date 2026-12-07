import MonopoleEquations.RoundFourSphere.SphereDivergenceSolution
open scoped ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
namespace SphereConformalDivergence
variable {r s : ℕ}

theorem norm_quaternionNegInv [Fact ConstantCurvatureModels] (y : RealFourSpace) : ‖quaternionNegInv y‖ = ‖y‖⁻¹ := by
  obtain ⟨h1, -, h3, -⟩ := (Fact.out (p := ConstantCurvatureModels)).toQuaternion_ofQuaternion
  unfold quaternionNegInv
  rw [← h3, h1, norm_neg, norm_inv, h3]

theorem roundConformalFactor_quaternionNegInv [Fact ConstantCurvatureModels] {y : RealFourSpace} (hy : y ≠ 0) :
    roundConformalFactor (quaternionNegInv y) = roundConformalFactor y * ‖y‖⁻¹ ^ 2 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  unfold roundConformalFactor
  rw [norm_quaternionNegInv]
  field_simp
  ring

theorem isWeightedSection_zero_pow_three_smul [Fact ConstantCurvatureModels] {ρ : RealFourSpace → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s} {u u1 : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (h : IsWeightedSection 6 ρ u u1) : IsWeightedSection 0 ρ (fun y => roundConformalFactor y ^ 3 • u y) (fun w => roundConformalFactor w ^ 3 • u1 w) where
  contDiff := (contDiff_roundConformalFactor.pow 3).smul h.contDiff
  contDiff_atInfinity := (contDiff_roundConformalFactor.pow 3).smul h.contDiff_atInfinity
  eq_norm_inv_pow_smul := fun y hy => by
    rw [h.eq_norm_inv_pow_smul y hy, pow_zero, one_smul, map_smul, smul_smul, roundConformalFactor_quaternionNegInv hy]
    congr 1; ring

theorem isWeightedSection_two_inv_smul [Fact ConstantCurvatureModels] {ρ : RealFourSpace → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s} {u u1 : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (h : IsWeightedSection 0 ρ u u1) : IsWeightedSection 2 ρ (fun y => (roundConformalFactor y)⁻¹ • u y) (fun w => (roundConformalFactor w)⁻¹ • u1 w) where
  contDiff := contDiff_invRoundConformalFactor.smul h.contDiff
  contDiff_atInfinity := contDiff_invRoundConformalFactor.smul h.contDiff_atInfinity
  eq_norm_inv_pow_smul := fun y hy => by
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [h.eq_norm_inv_pow_smul y hy, pow_zero, one_smul, map_smul, smul_smul, roundConformalFactor_quaternionNegInv hy]
    congr 1
    have := roundConformalFactor_ne_zero y
    field_simp
end SphereConformalDivergence

open SphereConformalDivergence in
theorem divCovariantDerivSurjectiveOnSphere [Fact ExistsCompactInversionChartManifold] [Fact ClutchedBundleFlatCorrespondence] [Fact ConstantCurvatureModels] [Fact MetricConformalChange]
    [Fact GaugeConformalChange] [Fact GeometricSystemExists] [Fact SliceActionHypoelliptic] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact HypoellipticLowerOrderPerturbation]
    [Fact HypoellipticConsequences] [Fact IntegrationByPartsIdentities] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact CodiffSelfDualIdentities] : DivCovariantDerivSurjectiveOnSphere := by
  intro r s v hv f f1 hf
  obtain ⟨X, _, _, _, _, _, _, _, ⟨T⟩⟩ := Fact.out (p := ExistsCompactInversionChartManifold)
  obtain ⟨⟨S⟩, -, hU, hS⟩ :=
    (Fact.out (p := ClutchedBundleFlatCorrespondence)) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 (zeroRepresentation_isQuaternionicUnitary r s) X T v hv
  obtain ⟨hpots, -, -, hAd, -⟩ := hS S
  have hsm : ContDiff ℝ ∞ Frame.stereographicSphere :=
    contDiffOn_univ.1 (Fact.out (p := ConstantCurvatureModels)).stereographicSphere_hasConstSectionalCurvature_one.1.contDiffOn
  have hw := isWeightedSection_zero_pow_three_smul hf
  let u : T.toFiniteAtlas.LocalFamily (InfinitesimalGaugeAlgebra r s) := ![fun y => roundConformalFactor y ^ 3 • f y, fun w => roundConformalFactor w ^ 3 • f1 w]
  have hmem : u ∈ S.bundle.adjointCocycle.smoothSections := (hAd u).2 hw
  obtain ⟨η, hη⟩ := exists_divCovariantDeriv_sub_two_smul_eq v T S hU (hpots v hv rfl) hsm ⟨u, hmem⟩
  have hη0 : v.IsAdjointSection 0 (η.1 T.originChartIndex) (η.1 T.infinityChartIndex) := (hAd η.1).1 η.2
  refine ⟨fun y => (roundConformalFactor y)⁻¹ • η.1 T.originChartIndex y, fun w => (roundConformalFactor w)⁻¹ • η.1 T.infinityChartIndex w, isWeightedSection_two_inv_smul hη0, fun y => ?_⟩
  have hsm0 : ContDiff ℝ ∞ (fun y => (roundConformalFactor y)⁻¹ • η.1 T.originChartIndex y) := contDiff_invRoundConformalFactor.smul hη0.contDiff
  have hc := divCovariantDeriv_stereographicSphere_sub_two_smul hv.contDiff_potential hsm0 y
  have hback : (fun y => roundConformalFactor y • (roundConformalFactor y)⁻¹ • η.1 T.originChartIndex y) = η.1 T.originChartIndex := by
    funext z; rw [smul_smul, mul_inv_cancel₀ (roundConformalFactor_ne_zero z), one_smul]
  rw [hback] at hc
  have h2 := hη T.originChartIndex y
  rw [S.frame_eq_stereographicSphere] at h2
  change divCovariantDeriv Frame.stereographicSphere (adjointConnection (fun y => roundConformalFactor y • v.potential y)) (η.1 T.originChartIndex) y - (2 : ℝ) • η.1 T.originChartIndex y =
    roundConformalFactor y ^ 3 • f y at h2
  rw [smul_smul (roundConformalFactor y) ((roundConformalFactor y)⁻¹), mul_inv_cancel₀ (roundConformalFactor_ne_zero y), one_smul, h2] at hc
  exact (smul_right_injective (InfinitesimalGaugeAlgebra r s) (pow_ne_zero 3 (roundConformalFactor_ne_zero y))) hc.symm

instance instFactDivCovariantDerivSurjectiveOnSphere
    [Fact ExistsCompactInversionChartManifold] [Fact ClutchedBundleFlatCorrespondence] [Fact ConstantCurvatureModels] [Fact MetricConformalChange]
    [Fact GaugeConformalChange] [Fact GeometricSystemExists] [Fact SliceActionHypoelliptic] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact HypoellipticLowerOrderPerturbation]
    [Fact HypoellipticConsequences] [Fact IntegrationByPartsIdentities] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact CodiffSelfDualIdentities] : Fact DivCovariantDerivSurjectiveOnSphere := ⟨divCovariantDerivSurjectiveOnSphere⟩

end MonopoleEquations
