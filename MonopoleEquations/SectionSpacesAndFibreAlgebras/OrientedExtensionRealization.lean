import MonopoleEquations.LinearizationLimits.GoodThickening
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickenedZeroSetRegionLifts
import MonopoleEquations.BubbleTreeModels.SliceDegree
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
def InnerProductScale.completedDomain {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (m : ℕ) (O : Set (ℝ × S)) : Set (ℝ × σ.CompletedLevel m) :=
  {z | ∃ ε > 0, ∀ z' : ℝ × S, dist (z'.1, σ.toCompletedLevel m z'.2) z < ε → z' ∈ O}
section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}
namespace DeformationPath
variable (𝒟 : DeformationPath B)
structure IsGeometricExtension (E : BlockWeightedExtension V) (σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections) (κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace E.numConstraints) : Prop where
  extensionTerm_eq : ∀ t u a, ∀ x ∈ 𝒜.chartTarget a, (σ t u).1 a x = WithLp.toLp 2
    (P.scaledMomentMap (𝒟.coupling t) (u.1 a x).snd (u.1 a x).snd -
      P.scaledMomentMap (𝒟.coupling t) (E.weightOperator (E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) (u.1 a x).snd) (u.1 a x).snd, 0)
  constraint_eq : ∀ t u j, κ t u j = E.constraint (E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) j
def extensionDomain (E : BlockWeightedExtension V) : Set (ℝ × B.configCocycle.smoothSections) := {z | (z.1, E.blockSqNorms (𝒟.metric z.1) (𝒟.configuration z.1 z.2.1)) ∈ E.domain}
def boundedRegion (E : BlockWeightedExtension V) (b δ : ℝ) : Set (ℝ × B.configCocycle.smoothSections) := {z | z ∈ 𝒟.extensionDomain E ∧ z.1 ∈ Ioo (-δ) (1 + δ) ∧
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖(𝒟.configuration z.1 z.2.1).matterField a x‖ < b + 1 ∧
    ‖selfDualFieldStrength ((𝒟.metric z.1).frame a) ((𝒟.configuration z.1 z.2.1).potential a) x‖ < b + 1}
end DeformationPath
structure OrientedExtensionRealization (𝒟 : DeformationPath B) (E : BlockWeightedExtension V) (J : Set ℝ) where
  scaledSystem : B.ScaledSystem
  isGeometric : 𝒟.IsGeometric scaledSystem
  gaugeGroup : Type
  [instGroupGaugeGroup : Group gaugeGroup]
  gaugeSystem : ParametrizedGaugeSystem (scaledSystem.configScale.CompletedLevel (7 + 1)) (scaledSystem.equationScale.CompletedLevel 7) (scaledSystem.infinitesimalScale.CompletedLevel (7 + 2)) (scaledSystem.infinitesimalScale.CompletedLevel 7) gaugeGroup
  groupToAlgebra : gaugeGroup → scaledSystem.algebraScale.CompletedLevel (7 + 2)
  isLevelCompletion : scaledSystem.IsLevelCompletion 7 J gaugeSystem groupToAlgebra
  isOpen_parameters : IsOpen J
  stabilizedLinearization : ℝ → scaledSystem.configScale.CompletedLevel (7 + 1) →L[ℝ] (scaledSystem.equationScale.CompletedLevel 7 × scaledSystem.infinitesimalScale.CompletedLevel 7) × RealCoordinateSpace E.numConstraints
  orientation : gaugeSystem.InvariantOrientation E.numConstraints stabilizedLinearization
  index_eq : ∀ t, B.deformationPair.index (𝒟.metric t).frameGeometry = E.numConstraints
  extensionTerm : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections
  constraintMap : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace E.numConstraints
  isGeometricExtension : 𝒟.IsGeometricExtension E extensionTerm constraintMap
attribute [instance] OrientedExtensionRealization.instGroupGaugeGroup
namespace OrientedExtensionRealization
variable {𝒟 : DeformationPath B} {E : BlockWeightedExtension V} {J : Set ℝ} (ℛ : OrientedExtensionRealization 𝒟 E J)
def extendedSystem := ℛ.gaugeSystem.perturbAndAugment (ThickeningData.completedPerturbation ℛ.scaledSystem 7 ℛ.extensionTerm) (ℛ.scaledSystem.configScale.smoothExtensionInto (7 + 1) ℛ.constraintMap) (ℛ.scaledSystem.configScale.completedDomain (7 + 1) (𝒟.extensionDomain E))
def HasDegree (t : ℝ) (n : ℤ) : Prop := ℛ.extendedSystem.HasDegree (augmentedLinearMap ℛ.stabilizedLinearization) t n
end OrientedExtensionRealization
end

def CompletedDomainOpenInvariant : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (𝒮 : B.ScaledSystem), 𝒟.IsGeometric 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  𝒮.IsLevelCompletion k J 𝒢 val → ∀ O, 𝒟.IsAdmissibleDomain O → 𝒢.IsOpenInvariant (𝒮.configScale.completedDomain (k + 1) O) ∧
    ∀ t u, (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ 𝒮.configScale.completedDomain (k + 1) O ↔ (t, u) ∈ O
def ExtensionDomainsAdmissible : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ E : BlockWeightedExtension V, E.IsAdmissible P → 𝒟.IsAdmissibleDomain (𝒟.extensionDomain E) ∧ ∀ b δ, 𝒟.IsAdmissibleDomain (𝒟.boundedRegion E b δ)
def ExtendedEquationZeroIffSolution : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ E : BlockWeightedExtension V, E.IsAdmissible P → (∃ σ κ, 𝒟.IsGeometricExtension E σ κ) ∧ ∀ (𝒮 : B.ScaledSystem), 𝒟.IsGeometric 𝒮 →
  ∀ σ κ, 𝒟.IsGeometricExtension E σ κ → ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ ∧ ∀ t u,
    (𝒮.equation t u + σ t u = 0 ∧ κ t u = 0) ↔ E.IsSolution (𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) (𝒟.configuration t u.1)
def ThickenedZeroIffSolution : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (𝒮 : B.ScaledSystem), 𝒟.IsGeometric 𝒮 → ∀ p : ThickeningChoice 𝒜 r s V, p.IsAdmissible B → p.extension.IsAdmissible P →
  ∀ Θ : B.SectionThickening p.numWords, 𝒟.IsGeometricThickening p Θ → ∀ σ κ, 𝒟.IsGeometricExtension p.extension σ κ → ∀ t (u : B.configCocycle.smoothSections) ξ,
  (Θ.IsExtendedZero 𝒮 σ κ p.constraintIndex t u ξ ↔ ((𝒟.thickenedState t u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation ∧ toExtendedFamily ξ = (𝒟.thickenedState t u ξ).stabilizedSection 𝒟.metric)) ∧
  (Θ.IsExtendedZero 𝒮 σ κ p.constraintIndex t u ξ → (𝒟.thickenedState t u ξ).LinearizationSurjective (𝒟.metric t) (𝒟.coupling t) → Θ.IsExtendedTransverse 𝒮 σ κ p.constraintIndex t u ξ) ∧
  (∀ (k : ℕ) (χ : Fin k → _), Θ.IsOrthonormalKernelFrame t u χ → p.IsOrthonormalSolutionBasis (𝒟.metric t) (𝒟.configuration t u.1) fun a => toExtendedFamily (χ a))
def ThickenedSolutionHasSectionRepresentative : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ p : ThickeningChoice 𝒜 r s V, p.IsAdmissible B → p.extension.IsAdmissible P → ∀ z : StabilizedConfiguration 𝒜 r s V p.numWords, z.IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation →
  ∃ (u : B.configCocycle.smoothSections) (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords), (𝒟.thickenedState z.time u ξ).EqOnTargets z ∧ (𝒟.thickenedState z.time u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation ∧
    toExtendedFamily ξ = (𝒟.thickenedState z.time u ξ).stabilizedSection 𝒟.metric ∧ toExtendedFamily ξ = z.stabilizedSection 𝒟.metric ∧
    p.extension.blockSqNorms (𝒟.metric z.time) (𝒟.configuration z.time u.1) = p.extension.blockSqNorms (𝒟.metric z.time) z.configuration
def ThickeningDimensionFormula : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ p : ThickeningChoice 𝒜 r s V, p.IsAdmissible B → ∀ Θ : B.SectionThickening p.numWords, 𝒟.IsGeometricThickening p Θ → ∀ t (u : B.configCocycle.smoothSections),
  p.IsBlockwiseSurjective (𝒟.metric t) (𝒟.configuration t u.1) → Function.Surjective (Θ.kernelOperator t u) ∧
    (p.finrankSpan (𝒟.metric t) (𝒟.configuration t u.1) : ℤ) = (𝒟.metric t).codiffSelfDualIndex B.adjointCocycle + p.numWords ∧ p.extension.numConstraints ≤ p.finrankSpan (𝒟.metric t) (𝒟.configuration t u.1) ∧
    B.deformationPair.index (𝒟.metric t).frameGeometry = (𝒟.metric t).codiffSelfDualIndex B.adjointCocycle + B.spinorPair.index (𝒟.metric t).frameGeometry ∧
    ∀ t', B.spinorPair.index (𝒟.metric t').frameGeometry = B.spinorPair.index (𝒟.metric t).frameGeometry
def TendstoAfterGaugeIsomorphism : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  𝒜.HasConvexCharts → ∀ (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (tn : ι → ℝ)
  (cn : ι → Configuration 𝒜 r s V) (B' : B.EquivalentOffFinite) (t' : ℝ) (c' : Configuration 𝒜 r s V) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)),
  (∀ᶠ n in (l : Filter ι), ((Bn n).metric 𝒟.metric (tn n)).IsSmoothConfiguration (cn n)) → TendstoModGaugeOffFinite l 𝒟.metric Bn tn cn B' t' c' ∅ g →
  ∃ h : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s), (∀ᶠ n in (l : Filter ι), IsBundleIsomorphism (Bn n).1 B'.1 (h n)) ∧ ∀ a,
    TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => gaugeTransform ((𝒟.metric (tn n)).frame a) (h n a) ((cn n).potential a)) (c'.potential a) ∧
    TendstoSmoothLocally l (𝒜.chartTarget a) (fun n x => P.groupAction (h n a x) ((cn n).matterField a x)) (c'.matterField a)
def ScaleConvergenceIffSmoothConvergence : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (κ : TransitionCocycle 𝒜 W), κ.IsOrthogonalCocycle → ∀ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ →
  (∀ (ι : Type) (l : Filter ι) (u : ι → κ.smoothSections) (v : κ.smoothSections),
    σ.TendstoInAllNorms l u v ↔ ∀ a, TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (u n).1 a) (v.1 a)) ∧
  (∀ (ι : Type) (l : Filter ι) (t : ι → ℝ) (t₀ : ℝ), Tendsto t l (𝓝 t₀) →
    ∀ a, TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => 𝒟.referencePotential (t n) a) (𝒟.referencePotential t₀ a)) ∧
  ∀ (A : Type) [PseudoMetricSpace A] (D : Set A) (u : A → κ.smoothSections) (t : A → ℝ) (C : NNReal), Bornology.IsBounded D →
    LipschitzOnWith C (fun ζ => σ.toCompletedLevel (7 + 1) (u ζ)) D → LipschitzOnWith C t D →
    ∀ a, IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) (fun ζ => (u ζ).1 a) ∧ IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) fun ζ => 𝒟.referencePotential (t ζ) a
def ExistsDeformationPathOnEquivalentBundle : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ B' : B.EquivalentOffFinite, ∃ 𝒟' : DeformationPath B'.1, 𝒟'.metric = B'.metric 𝒟.metric ∧ 𝒟'.coupling = 𝒟.coupling ∧ 𝒟'.perturbation = 𝒟.perturbation ∧
  ∀ t t' A A', (𝒟'.metric t).IsConnection A → (𝒟'.metric t').IsConnection A' → TopologicalChargeGE 𝒟 B' t A → TopologicalChargeGE 𝒟 B' t' A'
def ExistsOrientedCompletionRealization : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (E : BlockWeightedExtension V) (J : Set ℝ) (a b t₀ : ℝ), E.IsAdmissible P → P.PreservesSpinorOrientation → IsOpen J → J ⊆ Icc a b →
  B.deformationPair.index (𝒟.metric t₀).frameGeometry = E.numConstraints → Nonempty (OrientedExtensionRealization 𝒟 E J)
def OrientedCompletionRealizationZeroSet : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (E : BlockWeightedExtension V) (J : Set ℝ) (ℛ : OrientedExtensionRealization 𝒟 E J), E.IsAdmissible P → ℛ.extendedSystem.IsOrientedIndexZero (augmentedLinearMap ℛ.stabilizedLinearization) ∧
  (∀ t u, (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.extendedSystem.zeroSet ↔ t ∈ J ∧ (t, u) ∈ 𝒟.extensionDomain E ∧
    E.IsSolution (𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) (𝒟.configuration t u.1) ∧ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1)) ∧
  (∀ z ∈ ℛ.extendedSystem.zeroSet, ∃ γ u, ℛ.gaugeSystem.action z.1 γ z.2 = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∧
  ∀ t, (∀ c, E.IsSolution (𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c → (t, E.blockSqNorms (𝒟.metric t) c) ∉ E.domain) → ∀ n, ℛ.HasDegree t n ↔ n = 0
def SmallSolutionRegionIsGood : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (𝒮 : B.ScaledSystem), 𝒟.IsGeometric 𝒮 → ∀ p : ThickeningChoice 𝒜 r s V, p.IsAdmissible B → p.extension.IsAdmissible P →
  ∀ Θ : B.SectionThickening p.numWords, 𝒟.IsGeometricThickening p Θ → ∀ σ κ, 𝒟.IsGeometricExtension p.extension σ κ → ∀ (b ε δ : ℝ) (J : Set ℝ) (k' : ℕ),
  Ioo (-δ) (1 + δ) ⊆ J → -B.spinorPair.index (𝒟.metric 0).frameGeometry + 2 * p.numWords = k' →
  (∀ t u (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords), (t, u) ∈ 𝒟.boundedRegion p.extension b δ → (𝒟.thickenedState t u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation → (𝒟.thickenedState t u ξ).normSq 𝒟.metric < ε ^ 2 →
    (𝒟.metric t).StabilizerActsTrivially (𝒟.configuration t u.1) ∧ p.IsBlockwiseSurjective (𝒟.metric t) (𝒟.configuration t u.1) ∧ (𝒟.thickenedState t u ξ).LinearizationSurjective (𝒟.metric t) (𝒟.coupling t)) →
  Θ.IsRegularRegion 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ)) ε J k' ∧ ∀ t u ξ,
    Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ)) ε t u ξ ↔ (t, u) ∈ 𝒟.boundedRegion p.extension b δ ∧
      (𝒟.thickenedState t u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation ∧ toExtendedFamily ξ = (𝒟.thickenedState t u ξ).stabilizedSection 𝒟.metric ∧ (𝒟.thickenedState t u ξ).normSq 𝒟.metric < ε ^ 2
def ExistsFiniteDimensionalReductionWithDegree : Prop := ForallDeformationPathFiniteDimensional fun r s V _ _ _ _ _ _ _ _ 𝒜 _ hB 𝒟 => ∀ p b ε δ, IsGoodThickeningOnRegion 𝒟 p b ε δ →
  ∀ J, Icc (0 : ℝ) 1 ⊆ J → ∀ ℛ : OrientedExtensionRealization 𝒟 p.extension J,
  ∃ (k : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y) (K : FibredBundleSection k Y)
    (z : K.chartIndexType → Y → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : K.chartIndexType → Y → Fin k → ThickenedTargetSpace 𝒜 V p.numWords), IsFibredBundleSectionLift hB 𝒟 p b ε K z χ ∧
    ∀ a ∈ Icc (0 : ℝ) 1, ∀ n, K.HasDegree a n → ℛ.HasDegree a n
end MonopoleEquations
