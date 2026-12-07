import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
def SolutionsNaturalUnderBundleIso : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), P.IsQuaternionicUnitary →
  ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V), p.IsAdmissible B → p.extension.IsAdmissible P →
  ∀ (B₁ B₂ : B.EquivalentOffFinite) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)), IsBundleIsomorphism B₁.1 B₂.1 h →
  IsBundleIsomorphism B₂.1 B₁.1 (fun a x => star (h a x)) ∧
  (∀ (B₃ : B.EquivalentOffFinite) h', IsBundleIsomorphism B₂.1 B₃.1 h' → IsBundleIsomorphism B₁.1 B₃.1 fun a x => h' a x * h a x) ∧
  ∀ z₁ : StabilizedConfiguration 𝒜 r s V p.numWords, z₁.IsSolution (B₁.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation →
    (z₁.gaugeTransform (B₁.metric 𝒟.metric) h).IsSolution (B₂.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ ∀ z₂ : StabilizedConfiguration 𝒜 r s V p.numWords,
      z₂.configuration.matterField ∈ B₂.1.positiveActionCocycle.smoothSections → z₂.EqOnTargets (z₁.gaugeTransform (B₁.metric 𝒟.metric) h) → z₂.IsSolution (B₂.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧
      z₂.normSq (B₂.metric 𝒟.metric) = z₁.normSq (B₁.metric 𝒟.metric) ∧
      p.extension.blockSqNorms (B₂.metric 𝒟.metric z₂.time) z₂.configuration = p.extension.blockSqNorms (B₁.metric 𝒟.metric z₁.time) z₁.configuration ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖z₂.configuration.matterField a x‖ = ‖z₁.configuration.matterField a x‖ ∧
        ‖selfDualFieldStrength ((𝒟.metric z₂.time).frame a) (z₂.configuration.potential a) x‖ = ‖selfDualFieldStrength ((𝒟.metric z₁.time).frame a) (z₁.configuration.potential a) x‖) ∧
      𝒜.EqOnTargets (z₂.stabilizedSection (B₂.metric 𝒟.metric)).1 (ThickenedTargetSpace.gaugeTransform P h (z₁.stabilizedSection (B₁.metric 𝒟.metric))).1 ∧
      ∀ b ε, MemThickenedRegion 𝒟 p b ε B₁ z₁ → MemThickenedRegion 𝒟 p b ε B₂ z₂
end MonopoleEquations
