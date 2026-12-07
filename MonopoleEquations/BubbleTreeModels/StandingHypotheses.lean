import MonopoleEquations.BubbleTreeModels.DeformationComplex
import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def FiniteAtlas.HasConvexCharts (𝒜 : FiniteAtlas X) : Prop := ∀ a, Convex ℝ (𝒜.chartTarget a)
abbrev LiftedPrincipalBundle.EquivalentOffFinite (B : LiftedPrincipalBundle P 𝒜) : Type := {B' : LiftedPrincipalBundle P 𝒜 // GaugeEquivalentOffFinite B B'}
def LiftedPrincipalBundle.EquivalentOffFinite.metric {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) : ℝ → CompatibleMetric B'.1 := fun t => (M t).ofSameSpinTransitions B'.2.1

namespace CompatibleMetric
variable {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
def IsIrreducible (A : Fin 𝒜.numCharts → GaugePotential r s) : Prop := ∀ π : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s),
  (∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L B.adjointCocycle a b x = B.adjointCocycle a b x ∘L π b (𝒜.transition a b x)) →
  (∀ a, IsParallel (M.frame a) (𝒜.chartTarget a) (adjointConnection (A a)) (adjointConnection (A a)) (π a)) →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x * π a x = π a x ∧ (∀ ξ η, ⟪π a x ξ, η⟫ = ⟪ξ, π a x η⟫) ∧
    ∀ c, π a x * InfinitesimalGaugeAlgebra.couplingScale c = InfinitesimalGaugeAlgebra.couplingScale c * π a x) →
  ∀ f : Fin r, (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, π a x (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) = 0) ∨
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, π a x (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) = InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))
def StabilizerActsTrivially (c : Configuration 𝒜 r s V) : Prop :=
  (∀ ξ ∈ B.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a) x = 0) → ξ = 0) ∧
  ∀ g, B.IsGaugeTransformation g → 𝒜.EqOnTargets c.potential (M.applyGauge g c).potential → 𝒜.EqOnTargets c.matterField (M.applyGauge g c).matterField →
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.IsIneffectiveCentral (1, 1, g a x)
structure IsGeneric {n : ℕ} (π : Fin n → V →L[ℝ] V) (c : Configuration 𝒜 r s V) : Prop where
  isIrreducible : M.IsIrreducible c.potential
  stabilizerActsTrivially : M.StabilizerActsTrivially c
  exists_moment_ne_zero : ∀ f : Fin r, ∃ β a, ∃ x ∈ 𝒜.chartTarget a, ∃ i m, P.momentMap (π β (c.matterField a x)) i (.inl (f, m)) ≠ 0
  exists_block_ne_zero : ∀ β, ∃ a, ∃ x ∈ 𝒜.chartTarget a, π β (c.matterField a x) ≠ 0
end CompatibleMetric

structure StandingHypotheses {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) : Prop where
  isAdmissible : P.IsQuaternionicUnitary
  hasConvexCharts : 𝒜.HasConvexCharts
  coupling_pos : ∀ t f, 0 < 𝒟.coupling t f
  finite_actionKernel : {g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1}.Finite
def TopologicalChargeGE [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (B' : B.EquivalentOffFinite) (t : ℝ)
    (A' : Fin 𝒜.numCharts → GaugePotential r s) : Prop := ∀ f, (𝒟.metric t).topologicalCharge f (𝒟.referencePotential t) ≤ (B'.metric 𝒟.metric t).topologicalCharge f A'
def TopologicalChargeGT [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (B' : B.EquivalentOffFinite) (t : ℝ)
    (A' : Fin 𝒜.numCharts → GaugePotential r s) : Prop :=
  TopologicalChargeGE 𝒟 B' t A' ∧ ∃ f, (𝒟.metric t).topologicalCharge f (𝒟.referencePotential t) < (B'.metric 𝒟.metric t).topologicalCharge f A'
def SolutionsAvoidDomainBoundary [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (E : BlockWeightedExtension V) : Prop :=
  ∀ (B' : B.EquivalentOffFinite), ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, E.IsSolution (B'.metric 𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c → TopologicalChargeGE 𝒟 B' t c.potential →
    (t, E.blockSqNorms (B'.metric 𝒟.metric t) c) ∈ closure E.domain →
    (t, E.blockSqNorms (B'.metric 𝒟.metric t) c) ∈ E.domain ∧ (B'.metric 𝒟.metric t).IsGeneric E.blockProjection c
def NoSolutionOfHigherCharge [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (E : BlockWeightedExtension V) (t : ℝ) : Prop :=
  ∀ (B' : B.EquivalentOffFinite) c, E.IsSolution (B'.metric 𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) c → (t, E.blockSqNorms (B'.metric 𝒟.metric t) c) ∈ E.domain →
    ¬ TopologicalChargeGT 𝒟 B' t c.potential

structure TendstoModGaugeOffFinite {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (Bn : ι → B.EquivalentOffFinite) (tn : ι → ℝ)
    (cn : ι → Configuration 𝒜 r s V) (B' : B.EquivalentOffFinite) (t' : ℝ) (c' : Configuration 𝒜 r s V) (S : Finset X)
    (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : Prop where
  tendsto_time : Tendsto tn l (𝓝 t')
  limit_isConfiguration : (B'.metric M t').IsSmoothConfiguration c'
  eventuallyUnitary : ∀ a, EventuallyUnitaryLocally l (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a)
  tendsto_potential : ∀ a, TendstoSmoothLocally l (𝒜.chartTargetOver (↑S)ᶜ a) (fun n => gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a)) (c'.potential a)
  tendsto_matterField : ∀ a, TendstoSmoothLocally l (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => P.groupAction (g n a x) ((cn n).matterField a x)) (c'.matterField a)
  tendsto_transition : ∀ a b, TendstoSmoothLocally l (𝒜.overlap a b ∩ 𝒜.chartTargetOver (↑S)ᶜ a)
    (fun n x => g n a x * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) x * star (g n b (𝒜.transition a b x))) (SpinGaugeMonoid.gaugePart (B'.1.liftedTransition a b))
def TendstoSectionsModGauge {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (l : Filter ι) (S : Finset X)
    (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (ρ : GaugeAmbientAlgebra r s → W → W) (u : ι → 𝒜.LocalFamily W) (u' : 𝒜.LocalFamily W) : Prop :=
  ∀ a, TendstoSmoothLocally l (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => ρ (g n a x) (u n a x)) (u' a)
structure EnergyConcentration [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (tn : ι → ℝ)
    (cn : ι → Configuration 𝒜 r s V) (t' : ℝ) (c' : Configuration 𝒜 r s V) (S : Finset X) (m : X → GaugeFactor r s → ℕ) : Prop where
  multiplicity_ne_zero : ∀ x ∈ S, m x ≠ 0
  tendsto_integral_factorNormSq : ∀ φ : X → ℝ, Continuous φ → ∀ f,
    Tendsto (fun n => (M (tn n)).frameGeometry.integral fun a x =>
      𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength ((M (tn n)).frame a) ((cn n).potential a) x)) l
      (𝓝 ((M t').frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength ((M t').frame a) (c'.potential a) x))) ∧
    Tendsto (fun n => (M (tn n)).frameGeometry.integral fun a x =>
      𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength ((M (tn n)).frame a) ((cn n).potential a) x)) l
      (𝓝 (((M t').frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength ((M t').frame a) (c'.potential a) x)) +
        ∑ x ∈ S, 8 * Real.pi ^ 2 * m x f * φ x))

def IsBoundedSolutionFamilyOnUnitInterval [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V)
    (b : ℝ) (Bn : ι → B.EquivalentOffFinite) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) : Prop :=
  ∀ᶠ n in l, (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ (z n).time ∈ Icc (0 : ℝ) 1 ∧ (z n).MatterFieldNormLt b ∧
    ‖(z n).spinorParameter‖ ≤ 1 ∧ ‖(z n).curvatureParameter‖ ≤ 1 ∧ TopologicalChargeGE 𝒟 (Bn n) (z n).time (z n).configuration.potential ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖selfDualFieldStrength ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) x‖ ≤ b
structure IsSolutionFamilyLimit [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)
    (p : ThickeningChoice 𝒜 r s V) (Bn : ι → B.EquivalentOffFinite) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (B' : B.EquivalentOffFinite) (z' : StabilizedConfiguration 𝒜 r s V p.numWords)
    (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) : Prop where
  tendstoModGauge : TendstoModGaugeOffFinite l 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' z'.time z'.configuration S g
  energyConcentration : EnergyConcentration l 𝒟.metric (fun n => (z n).time) (fun n => (z n).configuration) z'.time z'.configuration S m
  isSolution_limit : z'.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation
  tendsto_parameters : Tendsto (fun n => (z n).spinorParameter) l (𝓝 z'.spinorParameter) ∧ Tendsto (fun n => (z n).curvatureParameter) l (𝓝 z'.curvatureParameter)
  tendsto_wordValues : ∀ i, ∀ w ∈ (p.word i).subwords, TendstoSectionsModGauge l S g P.positiveGaugeAction
    (fun n => ((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration w) ((B'.metric 𝒟.metric z'.time).wordValue p.shift z'.configuration w)
  tendsto_blockSqNorms : Tendsto (fun n => p.extension.blockSqNorms ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration) l (𝓝 (p.extension.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration))
  tendsto_normSq : Tendsto (fun n => (z n).normSq ((Bn n).metric 𝒟.metric)) l (𝓝 (z'.normSq (B'.metric 𝒟.metric)))

end MonopoleEquations
