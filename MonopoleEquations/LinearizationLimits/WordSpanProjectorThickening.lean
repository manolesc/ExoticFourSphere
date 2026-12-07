import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.LinearizationLimits.GoodThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def FunctionLinearEndomorphismIsBundleMap : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X)
  (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), κ.IsOrthogonalCocycle →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, (∀ w, ∃ u ∈ κ.smoothSections, ∀ᶠ y in 𝓝 x, u a y = w) ∧
    ∀ L : RealFourSpace →L[ℝ] ℝ, ∃ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ᶠ y in 𝓝 x, 𝒜.localize f a y = L (y - x)) ∧
  (∀ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → ∀ u ∈ κ.smoothSections, (fun a x => 𝒜.localize f a x • u a x) ∈ κ.smoothSections) ∧
  ∀ Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections, (∀ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → ∀ u v : κ.smoothSections,
      (∀ a x, v.1 a x = 𝒜.localize f a x • u.1 a x) → ∀ a x, (Q v).1 a x = 𝒜.localize f a x • (Q u).1 a x) →
    ∃ π : 𝒜.LocalFamily (W →L[ℝ] W), 𝒜.IsSmooth π ∧ (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (Q u).1 a x = π a x (u.1 a x)) ∧
      ∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L κ a b x = κ a b x ∘L π b (𝒜.transition a b x)

structure IsWordSpanProjector [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (m : ℝ) (c : Configuration 𝒜 r s V)
    (π : 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) : Prop where
  cocycle_comm : ∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L B.positiveFieldCocycle a b x = B.positiveFieldCocycle a b x ∘L π b (𝒜.transition a b x)
  isParallel : ∀ a, IsParallel (M.frame a) (𝒜.chartTarget a) (P.domainFiberConnection (M.frame a) (c.potential a)) (P.domainFiberConnection (M.frame a) (c.potential a)) (π a)
  mul_self_and_symmetric : ∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x * π a x = π a x ∧ ∀ u v, ⟪π a x u, v⟫ = ⟪u, π a x v⟫
  apply_wordValue : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x (M.wordValue m c w a x) = M.wordValue m c w a x ∧
    π a x (w.sourceTerm P (M.wordValue m c) a x) = w.sourceTerm P (M.wordValue m c) a x
  comm_op_apply : ∀ o : LinearBundleMap 𝒜 r s V, o.IsAdmissible B → ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, π a x (o.apply P a x u) = o.apply P a x (π a x u)
  apply_infinitesimalAction : (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ ξ, π a x (orthogonalSumMk 0 (orthogonalSumMk ξ 0)) = orthogonalSumMk 0 (orthogonalSumMk ξ 0)) →
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ ξ u, π a x (orthogonalSumMk (P.infinitesimalAction ξ u.fst) 0) = orthogonalSumMk (P.infinitesimalAction ξ (π a x u).fst) 0
  apply_scaledMomentMap : ∀ y ∈ B.positiveFieldCocycle.smoothSections, ∀ y' ∈ B.positiveFieldCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x (y a x) = y a x ∧ π a x (y' a x) = y' a x) →
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x (orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (y a x).fst (y' a x).fst))) =
      orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (y a x).fst (y' a x).fst))
  eq_zero_of_orthogonal : ∀ y ∈ B.positiveFieldCocycle.smoothSections, (∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → M.l2Inner y (M.wordValue m c w) = 0) →
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x (y a x) = 0

def ParallelOfCommDeformationSecondOrder : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ A, M.IsConnection A →
  ∀ π : 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V), 𝒜.IsSmooth π →
  (∀ u ∈ B.positiveFieldCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.adjointChiralCodiffOperator (M.frame a) (A a) (P.unperturbedDeformationOperator (M.frame a) (A a) fun y => π a y (u a y)) x =
    π a x (P.adjointChiralCodiffOperator (M.frame a) (A a) (P.unperturbedDeformationOperator (M.frame a) (A a) (u a)) x)) →
  ∀ a, IsParallel (M.frame a) (𝒜.chartTarget a) (P.domainFiberConnection (M.frame a) (A a)) (P.domainFiberConnection (M.frame a) (A a)) (π a)
def ExistsWordSpanProjector : Prop := ForallMetric fun _ _ _ _ _ _ _ _ _ _ _ _ _ M => ∀ m c, 0 < m → M.IsSmoothConfigurationSection c →
  ∃ π, IsWordSpanProjector M m c π
def WordSpanProjectorFixesAdjoint : Prop := ForallMetric fun _ _ V _ _ _ _ _ _ _ P 𝒜 _ M => ∀ m c π (n : ℕ) (β : Fin n → V →L[ℝ] V),
  M.IsSmoothConfigurationSection c → P.IrreducibleDecomposition n β → M.IsGeneric β c → IsWordSpanProjector M m c π → ∀ a, ∀ x ∈ 𝒜.chartTarget a,
    (∀ u, π a x (orthogonalSumMk u.fst 0) = orthogonalSumMk (π a x u).fst 0) ∧ ∀ w, π a x (orthogonalSumMk 0 w) = orthogonalSumMk 0 w
def WordValuesSpanSections : Prop := ForallMetric fun r s V _ _ _ X _ _ _ P 𝒜 B M => ConnectedSpace X → ∀ m c (n : ℕ)
  (β : Fin n → V →L[ℝ] V), 0 < m → M.IsSmoothConfigurationSection c → P.IrreducibleDecomposition n β → M.IsGeneric β c →
  ∀ y ∈ B.positiveFieldCocycle.smoothSections, (∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → M.l2Inner y (M.wordValue m c w) = 0) → y = 0

def ExistsPrimalDecomposition : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ _ 𝒜 B M => ∀ (p : ThickeningChoice 𝒜 r s V) c, p.IsAdmissible B → M.IsSmoothConfigurationSection c →
  p.IsBlockwiseSurjective M c → ∀ σ ∈ B.positiveFieldCocycle.smoothSections, ∃ χ ∈ B.negativeFieldCocycle.smoothSections, ∃ γ γ' : StandardInnerSpace p.numWords,
    𝒜.EqOnTargets σ fun a x => M.localDeformationAdjoint c.potential χ a x + orthogonalSumMk (p.wordCombination M c γ a x).fst (p.wordCombination M c γ' a x).snd
def DeformationOperatorGaugePartSurjective : Prop := ForallMetric fun _ _ _ _ _ _ _ _ _ _ P 𝒜 B M => ∀ c, M.IsSmoothConfiguration c →
  ((∀ ξ ∈ B.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a) x = 0) → ξ = 0) →
    ∀ σ ∈ B.adjointCocycle.smoothSections, ∃ u ∈ B.configCocycle.smoothSections,
      𝒜.EqOnTargets σ fun a x => (P.deformationOperator 0 (M.frame a) (c.potential a) (c.matterField a) (u a) x).fst.fst) ∧
  ∀ ξ u, B.adjointCocycle.IsSmoothSection ξ → B.configCocycle.IsSmoothSection u →
    M.l2Inner ξ (fun a x => (P.deformationOperator 0 (M.frame a) (c.potential a) (c.matterField a) (u a) x).fst.fst) =
      -M.l2Inner (fun a => P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a)) u
def LinearizationMapsSections : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) τ,
  p.IsAdmissible B → p.extension.IsAdmissible P → M.IsSmoothConfigurationSection z.configuration → (z.LinearizedFieldEquationsSurjective M τ → z.LinearizationSurjective M τ) ∧
  ∀ u ∈ B.configCocycle.smoothSections, ∀ ξ : ThickenedTargetSpace 𝒜 V p.numWords, ξ.1 ∈ B.negativeActionCocycle.smoothSections → B.equationCocycle.IsSmoothSection (z.linearizedFieldEquations M τ u ξ) ∧ B.positiveActionCocycle.IsSmoothSection (z.linearizedAdjointEquation M u ξ) ∧
    (∀ γ, p.wordCombinationDeriv M z.configuration γ u ∈ B.positiveFieldCocycle.smoothSections) ∧ (B.selfDualCocycle B.adjointCocycle).IsSmoothSection (p.extension.curvatureEquationDeriv M z.configuration u τ) ∧
    ∀ u' ∈ B.configCocycle.smoothSections, ∀ ξ' : ThickenedTargetSpace 𝒜 V p.numWords, ξ'.1 ∈ B.negativeActionCocycle.smoothSections → ∀ k : ℝ,
      𝒜.EqOnTargets (z.linearizedFieldEquations M τ (u + k • u') (ξ + k • ξ')) (z.linearizedFieldEquations M τ u ξ + k • z.linearizedFieldEquations M τ u' ξ') ∧
      𝒜.EqOnTargets (z.linearizedAdjointEquation M (u + k • u') (ξ + k • ξ')) (z.linearizedAdjointEquation M u ξ + k • z.linearizedAdjointEquation M u' ξ')
def LinearizationSurjectiveOfCokernelTrivial : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) τ,
  p.IsAdmissible B → p.extension.IsAdmissible P → M.IsSmoothConfigurationSection z.configuration → ((∀ y h, z.IsOrthogonalToRange M τ y h → y = 0 ∧ h = 0) → z.LinearizedFieldEquationsSurjective M τ) ∧
  ∃ (C : Submodule ℝ (𝒜.LocalFamily (EquationFibre r s V) × 𝒜.LocalFamily V)), FiniteDimensional ℝ C ∧ ∀ y h, z.IsOrthogonalToRange M τ y h ↔ (y, h) ∈ C
def thickeningOfWords (E : BlockWeightedExtension V) (m : ℝ) (F : List (OperatorWord 𝒜 r s V)) : ThickeningChoice 𝒜 r s V :=
  ⟨E, m, E.numConstraints + 1 + F.length, Fin.append (fun _ => .field) F.get, fun j => Fin.castAdd _ (Fin.castSucc j)⟩
def ExistsFiniteSurjectiveThickening : Prop := ForallMetric fun r s V _ _ _ X _ _ _ P 𝒜 B M => ConnectedSpace X → ∀ (E : BlockWeightedExtension V) m t c τ,
  E.IsAdmissible P → 0 < m → M.IsSmoothConfigurationSection c → M.IsGeneric E.blockProjection c → ∃ F : List (OperatorWord 𝒜 r s V), (∀ w ∈ F, w.IsAdmissible B) ∧
    (thickeningOfWords E m F).IsBlockwiseSurjective M c ∧ StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := thickeningOfWords E m F) ⟨t, c, 0, 0⟩ M τ
def ThickeningSurjectiveOfSubset : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B M => ∀ (E : BlockWeightedExtension V) m (F : List (OperatorWord 𝒜 r s V)),
  0 < m → (∀ w ∈ F, w.IsAdmissible B) → (thickeningOfWords E m F).IsAdmissible B ∧ 0 < (thickeningOfWords E m F).numWords ∧
  ∀ F' : List (OperatorWord 𝒜 r s V), (∀ w ∈ F', w.IsAdmissible B) → (∀ w ∈ F, w ∈ F') → ∀ t c τ, E.IsAdmissible P → M.IsSmoothConfigurationSection c →
    ((thickeningOfWords E m F).IsBlockwiseSurjective M c → (thickeningOfWords E m F').IsBlockwiseSurjective M c) ∧
    (StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := thickeningOfWords E m F) ⟨t, c, 0, 0⟩ M τ → StabilizedConfiguration.LinearizedFieldEquationsSurjective (p := thickeningOfWords E m F') ⟨t, c, 0, 0⟩ M τ)

def BlockWeightedExtensionIdentities : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ E : BlockWeightedExtension V, E.IsAdmissible P →
  (∀ β β', β ≠ β' → E.blockProjection β * E.blockProjection β' = 0) ∧ (∀ v, ‖v‖ ^ 2 = ∑ β, ‖E.blockProjection β v‖ ^ 2) ∧
  (∀ β ξ, E.blockProjection β * P.infinitesimalAction ξ = P.infinitesimalAction ξ * E.blockProjection β) ∧
  (∀ (k : Fin E.numBlocks → ℝ) τ v w, P.scaledMomentMap τ ((∑ β, k β • E.blockProjection β) v) w = P.scaledMomentMap τ v ((∑ β, k β • E.blockProjection β) w) ∧
    P.scaledMomentMap τ ((∑ β, k β • E.blockProjection β) v) w = ∑ β, k β • P.scaledMomentMap τ (E.blockProjection β v) (E.blockProjection β w)) ∧
  (∀ n v, ⟪E.weightOperator n v, v⟫ = ∑ β, E.blockWeight n β * ‖E.blockProjection β v‖ ^ 2 ∧ ‖E.weightOperator n v‖ ^ 2 ≤ (∑ β, E.blockWeight n β) * ⟪E.weightOperator n v, v⟫) ∧
  (∃ C, ∀ n v, ‖P.scaledMomentMap 1 (E.weightOperator n v) v‖ ≤ C * ⟪E.weightOperator n v, v⟫) ∧
  (∀ (η : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) v w, ⟪P.imQuaternionTensorAction (fun b => η b) v, w⟫ = ⟪η, P.scaledMomentMap 1 v w⟫) ∧
  ∀ (e : Frame) (A : GaugePotential r s) x i β, E.blockProjection β * P.positiveSpinorConnection e A x i = P.positiveSpinorConnection e A x i * E.blockProjection β ∧
    E.blockProjection β * P.negativeSpinorConnection e A x i = P.negativeSpinorConnection e A x i * E.blockProjection β
def UniformMeanValueBound : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ _ _ _ _ _ 𝒜 _ M => ∀ C : ℝ, ∃ C' : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2,
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) Γ,
  κ.IsOrthogonalCocycle → κ.IsMetricConnection (M t).frameGeometry Γ → ∀ u, κ.IsSmoothSection u → (M t).l2NormSq u ≤ C →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, -(C * (1 + ‖u a x‖ ^ 2)) ≤ ⟪divCovariantDeriv ((M t).frame a) (Γ a) (u a) x, u a x⟫) → 𝒜.IsNormBoundedBy u C'
def ThickenedSolutionAPrioriBound : Prop := ForallDeformationPathFiniteDimensional fun r s V _ _ _ _ _ _ _ P 𝒜 B _ 𝒟 => ∀ E : BlockWeightedExtension V, E.IsAdmissible P → ∃ b : ℝ, 1 ≤ b ∧
  ∀ b' : ℝ, ∃ θ > 0, ∀ (p : ThickeningChoice 𝒜 r s V), p.extension = E → ∀ (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V p.numWords),
    z.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation → z.time ∈ Icc (-1 : ℝ) 2 → 𝒜.IsNormBoundedBy z.configuration.matterField b' → ‖z.curvatureParameter‖ ≤ 1 / 2 →
    𝒜.IsNormBoundedBy (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.spinorParameter) θ → 𝒜.IsNormBoundedBy (p.wordCombination (B'.metric 𝒟.metric z.time) z.configuration z.curvatureParameter) θ →
    z.MatterFieldNormLt b ∧ 𝒜.IsNormBoundedBy ((𝒟.metric z.time).localSelfDualCurvature z.configuration.potential) b
def CurvatureEnergyBound : Prop := ForallDeformationPathFiniteDimensional fun _ _ _ _ _ _ _ _ _ _ _ 𝒜 B _ 𝒟 => ∀ b : ℝ, ∃ κ : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2,
  ∀ (B' : B.EquivalentOffFinite) A, (B'.metric 𝒟.metric t).IsConnection A → TopologicalChargeGE 𝒟 B' t A → 𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature A) b →
    (𝒟.metric t).l2NormSq ((𝒟.metric t).localCurvature A) ≤ κ

end MonopoleEquations
