import MonopoleEquations.LinearizationLimits.OrthogonalProjectionEllipticHypotheses
import MonopoleEquations.BubbleTreeModels.ThickenedRegion
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.BubblingCompactness.LimitBundleStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

namespace QuaternionicRepresentation
variable (P : QuaternionicRepresentation r s V)
def deformationSymbol (i : Fin 4) : DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V :=
  orthogonalSumProd (P.symbol i ∘L orthogonalSumFst _ _) ((-codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s) i) ∘L orthogonalSumSnd _ _)
def adjointDeformationSymbol (i : Fin 4) : DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (P.adjointSymbol i ∘L orthogonalSumFst _ _) ((-codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i) ∘L orthogonalSumSnd _ _)
def infinitesimalActionDomain (ξ : InfinitesimalGaugeAlgebra r s) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (P.infinitesimalAction ξ ∘L orthogonalSumFst _ _) (orthogonalSumProd (InfinitesimalGaugeAlgebra.bracket ξ ∘L orthogonalSumFst _ _) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket ξ) ∘L orthogonalSumSnd _ _) ∘L orthogonalSumSnd _ _)
def infinitesimalActionTarget (ξ : InfinitesimalGaugeAlgebra r s) : DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V :=
  orthogonalSumProd (P.infinitesimalAction ξ ∘L orthogonalSumFst _ _) (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.bracket ξ) ∘L orthogonalSumSnd _ _)
def deformationOperatorPerturbation (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V := ∑ i, P.deformationSymbol i ∘L P.infinitesimalActionDomain (α i)
def adjointOperatorPerturbation (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V := -∑ i, P.adjointDeformationSymbol i ∘L P.infinitesimalActionTarget (α i)
def compositeOperatorDirectionalDeriv (e : Frame) (A α : GaugePotential r s) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace) : DeformationDomainFiber r s V :=
  P.adjointChiralCodiffOperator e A (fun y => P.deformationOperatorPerturbation (α y) (u y)) x + P.adjointOperatorPerturbation (α x) (P.unperturbedDeformationOperator e A u x)
end QuaternionicRepresentation

def CompatibleMetric.l2Inner [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (u v : 𝒜.LocalFamily W) : ℝ := M.frameGeometry.integral fun a x => ⟪u a x, v a x⟫
def CompatibleMetric.l2NormSq [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    (u : 𝒜.LocalFamily W) : ℝ := M.frameGeometry.integral fun a x => ‖u a x‖ ^ 2
def CompatibleMetric.integralNormPowFour [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    (u : 𝒜.LocalFamily W) : ℝ := M.frameGeometry.integral fun a x => ‖u a x‖ ^ 4
def FiniteAtlas.IsNormBoundedBy (𝒜 : FiniteAtlas X) {W : Type} [NormedAddCommGroup W] (u : 𝒜.LocalFamily W) (C : ℝ) : Prop :=
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u a x‖ ≤ C
namespace CompatibleMetric
variable {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
def localDeformationOperator (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : 𝒜.LocalFamily (DeformationTargetFiber r s V) := fun a => P.unperturbedDeformationOperator (M.frame a) (A a) (u a)
def localDeformationAdjoint (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationTargetFiber r s V)) : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a => P.adjointChiralCodiffOperator (M.frame a) (A a) (u a)
def localCovariantDeriv (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : 𝒜.LocalFamily (CotangentTensor (DeformationDomainFiber r s V)) :=
  fun a => covariantDeriv (M.frame a) (P.domainFiberConnection (M.frame a) (A a)) (u a)
def localSelfDualCurvature (A : Fin 𝒜.numCharts → GaugePotential r s) : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) := fun a => selfDualFieldStrength (M.frame a) (A a)
def localCurvature (A : Fin 𝒜.numCharts → GaugePotential r s) : 𝒜.LocalFamily (CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) := fun a => fieldStrength (M.frame a) (A a)
def IsSmoothConfigurationSection (c : Configuration 𝒜 r s V) : Prop := M.IsSmoothConfiguration c ∧ c.matterField ∈ B.positiveActionCocycle.smoothSections
structure RealizesOperatorsAndResolvent (m : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections)
    (Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections) (T : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections) : Prop where
  deformation_eqOn : ∀ u, 𝒜.EqOnTargets (Dp u).1 (M.localDeformationOperator A u.1)
  adjoint_eqOn : ∀ u, 𝒜.EqOnTargets (Dm u).1 (M.localDeformationAdjoint A u.1)
  resolvent_eq : ∀ (f : B.positiveFieldCocycle.smoothSections) (f' : 𝒜.LocalFamily (DeformationDomainFiber r s V)), 𝒜.EqOnTargets f' f.1 → M.shiftedCompositeOperatorInverse m A f' = (T f).1
  left_inv : ∀ u, T (m • u + Dm (Dp u)) = u
  right_inv : ∀ f, m • T f + Dm (Dp (T f)) = f
noncomputable def wordValueDeriv (m : ℝ) (c : Configuration 𝒜 r s V) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) : OperatorWord 𝒜 r s V → 𝒜.LocalFamily (DeformationDomainFiber r s V)
  | .field => fun a x => orthogonalSumMk (u a x).snd 0
  | .applyMap o w => M.shiftedCompositeOperatorInverse m c.potential fun a x => o.apply P a x (wordValueDeriv m c u w a x) -
      P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c (.applyMap o w) a) x
  | .momentMap w w' => M.shiftedCompositeOperatorInverse m c.potential fun a x =>
      orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (wordValueDeriv m c u w a x).fst (M.wordValue m c w' a x).fst +
        P.scaledMomentMap 1 (M.wordValue m c w a x).fst (wordValueDeriv m c u w' a x).fst)) -
      P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c (.momentMap w w') a) x
  | .action w w' => M.shiftedCompositeOperatorInverse m c.potential fun a x =>
      orthogonalSumMk (P.infinitesimalAction (wordValueDeriv m c u w a x).snd.fst (M.wordValue m c w' a x).fst +
        P.infinitesimalAction (M.wordValue m c w a x).snd.fst (wordValueDeriv m c u w' a x).fst) 0 -
      P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c (.action w w') a) x
  | .constant b => M.shiftedCompositeOperatorInverse m c.potential fun a x =>
      -P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c (.constant b) a) x
end CompatibleMetric
def ThickeningChoice.wordCombinationDeriv (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ : StandardInnerSpace p.numWords)
    (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => ∑ i, γ i • M.wordValueDeriv p.shift c u (p.word i) a x

namespace BlockWeightedExtension
variable (E : BlockWeightedExtension V) [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (u : 𝒜.LocalFamily (ConfigurationFibre r s V))
def blockSqNormsDeriv : Fin E.numBlocks → ℝ := fun β => 2 * M.l2Inner (fun a x => E.blockProjection β (c.matterField a x)) fun a x => E.blockProjection β (u a x).snd
def weightDeriv : V →L[ℝ] V := ∑ β, fderiv ℝ E.blockWeight (E.blockSqNorms M c) (E.blockSqNormsDeriv M c u) β • E.blockProjection β
def curvatureEquationDeriv (τ : GaugeFactor r s → ℝ) : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) := fun a x =>
  (codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (fun y => (u a y).fst) x).snd -
    P.scaledMomentMap τ (E.weightOperator (E.blockSqNorms M c) (u a x).snd) (c.matterField a x) - P.scaledMomentMap τ (E.weightOperator (E.blockSqNorms M c) (c.matterField a x)) (u a x).snd -
    P.scaledMomentMap τ (E.weightDeriv M c u (c.matterField a x)) (c.matterField a x)
end BlockWeightedExtension

namespace StabilizedConfiguration
variable [MeasurableSpace X] {p : ThickeningChoice 𝒜 r s V} {B : LiftedPrincipalBundle P 𝒜} (z : StabilizedConfiguration 𝒜 r s V p.numWords) (M : CompatibleMetric B) (τ : GaugeFactor r s → ℝ)
def linearizedFieldEquations (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) (ξ : ThickenedTargetSpace 𝒜 V p.numWords) : 𝒜.LocalFamily (EquationFibre r s V) := fun a x =>
  orthogonalSumMk (p.extension.curvatureEquationDeriv M z.configuration u τ a x - (p.wordCombinationDeriv M z.configuration z.curvatureParameter u a x).snd.snd - (p.wordCombination M z.configuration ξ.2.2 a x).snd.snd)
    (P.chiralOperator (M.frame a) (z.configuration.potential a) (fun y => (u a y).snd) x + ∑ i, P.symbol i (P.infinitesimalAction ((u a x).fst i) (z.configuration.matterField a x)) - ξ.1 a x)
def linearizedAdjointEquation (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) (ξ : ThickenedTargetSpace 𝒜 V p.numWords) : 𝒜.LocalFamily V := fun a x =>
  P.chiralOperatorAdjoint (M.frame a) (z.configuration.potential a) (ξ.1 a) x -
    ∑ i, P.adjointSymbol i (P.infinitesimalAction ((u a x).fst i) (P.chiralOperator (M.frame a) (z.configuration.potential a) (z.configuration.matterField a) x)) -
    (p.wordCombinationDeriv M z.configuration z.spinorParameter u a x).fst - (p.wordCombination M z.configuration ξ.2.1 a x).fst
def linearizedConstraints (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) (ξ : ThickenedTargetSpace 𝒜 V p.numWords) : Fin p.extension.numConstraints → ℝ := fun j =>
  fderiv ℝ p.extension.constraint (p.extension.blockSqNorms M z.configuration) (p.extension.blockSqNormsDeriv M z.configuration u) j - ξ.2.2 (p.constraintIndex j)
def LinearizedFieldEquationsSurjective : Prop := ∀ y ∈ B.equationCocycle.smoothSections, ∀ h ∈ B.positiveActionCocycle.smoothSections, ∃ u ∈ B.configCocycle.smoothSections, ∃ ξ : ThickenedTargetSpace 𝒜 V p.numWords, ξ.1 ∈ B.negativeActionCocycle.smoothSections ∧
  𝒜.EqOnTargets (z.linearizedFieldEquations M τ u ξ) y ∧ 𝒜.EqOnTargets (z.linearizedAdjointEquation M u ξ) h
def LinearizationSurjective : Prop := ∀ y ∈ B.equationCocycle.smoothSections, ∀ h ∈ B.positiveActionCocycle.smoothSections, ∀ k : Fin p.extension.numConstraints → ℝ, ∃ u ∈ B.configCocycle.smoothSections, ∃ ξ : ThickenedTargetSpace 𝒜 V p.numWords,
  ξ.1 ∈ B.negativeActionCocycle.smoothSections ∧ 𝒜.EqOnTargets (z.linearizedFieldEquations M τ u ξ) y ∧ 𝒜.EqOnTargets (z.linearizedAdjointEquation M u ξ) h ∧ z.linearizedConstraints M u ξ = k
def IsOrthogonalToRange (y : 𝒜.LocalFamily (EquationFibre r s V)) (h : 𝒜.LocalFamily V) : Prop :=
  y ∈ B.equationCocycle.smoothSections ∧ h ∈ B.positiveActionCocycle.smoothSections ∧ ∀ u ∈ B.configCocycle.smoothSections, ∀ ξ : ThickenedTargetSpace 𝒜 V p.numWords, ξ.1 ∈ B.negativeActionCocycle.smoothSections →
    M.l2Inner y (z.linearizedFieldEquations M τ u ξ) + M.l2Inner h (z.linearizedAdjointEquation M u ξ) = 0
end StabilizedConfiguration

def ForallMetric (Q : ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle P 𝒜), CompatibleMetric B → Prop) : Prop :=
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (X : Type)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜)
    (M : CompatibleMetric B), P.IsQuaternionicUnitary → Q r s V X P 𝒜 B M
def ForallSmoothMetricPath (Q : ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle P 𝒜), (ℝ → CompatibleMetric B) → Prop) : Prop :=
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (X : Type)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜)
    (M : ℝ → CompatibleMetric B), P.IsQuaternionicUnitary → CompatibleMetric.IsSmoothFamily M → Q r s V X P 𝒜 B M

def BoundedSolutionFamily [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V)
    (κ : ℝ) (Bn : ι → B.EquivalentOffFinite) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) : Prop :=
  ∀ᶠ n in l, (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ (z n).time ∈ Icc (-1 : ℝ) 2 ∧ 𝒜.IsNormBoundedBy (z n).configuration.matterField κ ∧
    ‖(z n).spinorParameter‖ ≤ 1 ∧ ‖(z n).curvatureParameter‖ ≤ 1 ∧ TopologicalChargeGE 𝒟 (Bn n) (z n).time (z n).configuration.potential ∧
    𝒜.IsNormBoundedBy ((𝒟.metric (z n).time).localSelfDualCurvature (z n).configuration.potential) κ ∧
    ∀ i, ∀ w ∈ (p.word i).subwords, 𝒜.IsNormBoundedBy (((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration w) κ
def NondegenerateOnRegion [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε δ : ℝ) : Prop :=
  ∀ B' z, MemThickenedRegion 𝒟 p b ε B' z → z.time ∈ Icc (-δ) (1 + δ) → z.MatterFieldNormLt b ∧ (B'.metric 𝒟.metric z.time).StabilizerActsTrivially z.configuration ∧
    p.IsBlockwiseSurjective (B'.metric 𝒟.metric z.time) z.configuration ∧ 𝒜.IsNormBoundedBy ((𝒟.metric z.time).localSelfDualCurvature z.configuration.potential) b ∧ z.LinearizationSurjective (B'.metric 𝒟.metric z.time) (𝒟.coupling z.time)

end MonopoleEquations
