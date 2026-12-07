import MonopoleEquations.LinearizationLimits.WordCombinationDerivLinearity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationLinearity

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem blockSqNormsDeriv_add_smul (hMS : IntegralPropertiesHold) (hCA : HasSmoothSectionCalculus) (hκP : B.positiveActionCocycle.IsOrthogonalCocycle) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (M : CompatibleMetric B)
    (c : Configuration 𝒜 r s V) (hΦ : B.positiveActionCocycle.IsSmoothSection c.matterField) {u u' : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : B.positiveActionCocycle.IsSmoothSection fun a x => (u a x).snd) (hu' : B.positiveActionCocycle.IsSmoothSection fun a x => (u' a x).snd) (k : ℝ) :
    E.blockSqNormsDeriv M c (u + k • u') = E.blockSqNormsDeriv M c u + k • E.blockSqNormsDeriv M c u' := by
  have hG := hMS M.frameGeometry
  have hC := hCA M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  funext β
  have hπΦ := hC.isSmoothSection_map (isConstantBundleMap_blockProjection hE β) hΦ
  have hf : 𝒜.IsContinuous fun a x => ⟪E.blockProjection β (c.matterField a x), E.blockProjection β (u a x).snd⟫ :=
    (hC.isSmooth_inner hκP hπΦ (hC.isSmoothSection_map (isConstantBundleMap_blockProjection hE β) hu)).1
  have hg : 𝒜.IsContinuous fun a x => ⟪E.blockProjection β (c.matterField a x), E.blockProjection β (u' a x).snd⟫ :=
    (hC.isSmooth_inner hκP hπΦ (hC.isSmoothSection_map (isConstantBundleMap_blockProjection hE β) hu')).1
  have e : (fun a x => ⟪E.blockProjection β (c.matterField a x), E.blockProjection β (u a x + k • u' a x).snd⟫) =
      fun a x => ⟪E.blockProjection β (c.matterField a x), E.blockProjection β (u a x).snd⟫ + k * ⟪E.blockProjection β (c.matterField a x), E.blockProjection β (u' a x).snd⟫ := by
    funext a x
    simp [inner_add_right, inner_smul_right]
  simp only [BlockWeightedExtension.blockSqNormsDeriv, CompatibleMetric.l2Inner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, hG.integral_add hf (isContinuous_const_mul hg k), hG.integral_const_mul]
  ring

theorem weightDeriv_add_smul_of_blockSqNormsDeriv {E : BlockWeightedExtension V} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) {u u' : 𝒜.LocalFamily (ConfigurationFibre r s V)} (k : ℝ)
    (h : E.blockSqNormsDeriv M c (u + k • u') = E.blockSqNormsDeriv M c u + k • E.blockSqNormsDeriv M c u') :
    E.weightDeriv M c (u + k • u') = E.weightDeriv M c u + k • E.weightDeriv M c u' := by
  simp only [BlockWeightedExtension.weightDeriv, h, map_add, map_smul, Pi.add_apply, Pi.smul_apply, add_smul, smul_eq_mul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem curvatureEquationDeriv_add_smul {E : BlockWeightedExtension V} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ) {u u' : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (k : ℝ) (h : E.weightDeriv M c (u + k • u') = E.weightDeriv M c u + k • E.weightDeriv M c u') (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hd : DifferentiableAt ℝ (fun y => (u a y).fst) x) (hd' : DifferentiableAt ℝ (fun y => (u' a y).fst) x) :
    E.curvatureEquationDeriv M c (u + k • u') τ a x = E.curvatureEquationDeriv M c u τ a x + k • E.curvatureEquationDeriv M c u' τ a x := by
  simp only [BlockWeightedExtension.curvatureEquationDeriv, h, Pi.add_apply, Pi.smul_apply, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd,
    WithLp.smul_snd, map_add, map_smul, add_apply, smul_apply,
    scaledMomentMap_add_smul_left, scaledMomentMap_add_smul_right, codiffSelfDualOperator]
  rw [firstOrderOperator_add_smul _ _ _ k hd hd']
  simp only [WithLp.add_snd, WithLp.smul_snd]
  module

end
end WordCombinationLinearity
end MonopoleEquations
