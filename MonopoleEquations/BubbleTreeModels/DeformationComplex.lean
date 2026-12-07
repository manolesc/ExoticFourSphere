import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraStructure
import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev DeformationDomainFiber (r s : ℕ) (V : Type) := OrthogonalSum V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
abbrev DeformationTargetFiber (r s : ℕ) (V : Type) := OrthogonalSum V (CotangentTensor (InfinitesimalGaugeAlgebra r s))
def orthogonalSumMk {W W' : Type} (u : W) (v : W') : OrthogonalSum W W' := WithLp.toLp 2 (u, v)

namespace QuaternionicRepresentation
variable (P : QuaternionicRepresentation r s V)
def domainFiberConnection (e : Frame) (A : GaugePotential r s) : Connection (DeformationDomainFiber r s V) :=
  (P.positiveSpinorConnection e A).orthogonalSum ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e))
def targetFiberConnection (e : Frame) (A : GaugePotential r s) : Connection (DeformationTargetFiber r s V) := (P.negativeSpinorConnection e A).orthogonalSum ((adjointConnection A).cotangentTensor e)
def codiffSelfDualAdjoint (e : Frame) (A : GaugePotential r s) (b : RealFourSpace → OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  -covariantFirstOrderOperator e ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)) (codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s)) b
def unperturbedDeformationOperator (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace) : DeformationTargetFiber r s V :=
  orthogonalSumMk (P.chiralOperator e A (fun y => (u y).fst) x) (codiffSelfDualAdjoint e A (fun y => (u y).snd) x)
def adjointChiralCodiffOperator (e : Frame) (A : GaugePotential r s) (χ : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace) : DeformationDomainFiber r s V :=
  orthogonalSumMk (P.chiralOperatorAdjoint e A (fun y => (χ y).fst) x) (codiffSelfDualOperator e (adjointConnection A) (fun y => (χ y).snd) x)
def positiveGaugeAction (g : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) : DeformationDomainFiber r s V :=
  orthogonalSumMk (P.groupAction g u.fst) (orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction g u.snd.fst) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.snd.snd))
def negativeGaugeAction (g : GaugeAmbientAlgebra r s) (χ : DeformationTargetFiber r s V) : DeformationTargetFiber r s V :=
  orthogonalSumMk (P.groupAction g χ.fst) (pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) (InfinitesimalGaugeAlgebra.adjointAction g) χ.snd)
def IsEquivariantProjection (π : V →L[ℝ] V) : Prop := π * π = π ∧ (∀ v w, ⟪π v, w⟫ = ⟪v, π w⟫) ∧
  (∀ a, π * P.quaternionMul a = P.quaternionMul a * π) ∧ ∀ g, π * P.groupAction g = P.groupAction g * π
structure IrreducibleDecomposition (n : ℕ) (π : Fin n → V →L[ℝ] V) : Prop where
  isEquivariantProjection : ∀ β, P.IsEquivariantProjection (π β)
  sum_eq_one : ∑ β, π β = 1
  irreducible : ∀ β (N : Submodule ℝ V), (∀ v ∈ N, π β v = v ∧ (∀ a, P.quaternionMul a v ∈ N) ∧ ∀ ξ, P.infinitesimalAction ξ v ∈ N) →
    N = ⊥ ∨ ∀ v, π β v ∈ N
end QuaternionicRepresentation

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def LiftedPrincipalBundle.positiveFieldCocycle (B : LiftedPrincipalBundle P 𝒜) : TransitionCocycle 𝒜 (DeformationDomainFiber r s V) := B.positiveActionCocycle.orthogonalSum (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))
def LiftedPrincipalBundle.cotangentAdjointCocycle (B : LiftedPrincipalBundle P 𝒜) : TransitionCocycle 𝒜 (CotangentTensor (InfinitesimalGaugeAlgebra r s)) := fun a b x => pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (B.adjointCocycle a b x)
def LiftedPrincipalBundle.negativeFieldCocycle (B : LiftedPrincipalBundle P 𝒜) : TransitionCocycle 𝒜 (DeformationTargetFiber r s V) := B.negativeActionCocycle.orthogonalSum B.cotangentAdjointCocycle
def HasSameSpinTransitions (B B' : LiftedPrincipalBundle P 𝒜) : Prop :=
  ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B'.liftedTransition a b x).1 = (B.liftedTransition a b x).1 ∧ (B'.liftedTransition a b x).2.1 = (B.liftedTransition a b x).2.1
def GaugeEquivalentOffFinite (B B' : LiftedPrincipalBundle P 𝒜) : Prop := HasSameSpinTransitions B B' ∧ ∃ (S : Finset X) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)),
  (∀ a, ContDiffOn ℝ ∞ (g a) (𝒜.chartTargetOver (↑S)ᶜ a) ∧ ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ a, g a x ∈ unitary (GaugeAmbientAlgebra r s)) ∧
  ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver (↑S)ᶜ a,
    g a x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B'.liftedTransition a b) x * g b (𝒜.transition a b x)
def CompatibleMetric.ofSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') : CompatibleMetric B' where
  frame := M.frame
  frame_isSmoothOn := M.frame_isSmoothOn
  isTransition a b :=
    have hO : ∀ x ∈ 𝒜.overlap a b, SpinGaugeMonoid.frameChange (B'.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := fun x hx => by
      simp only [SpinGaugeMonoid.frameChange, (h a b x hx).1, (h a b x hx).2]
    have I := (M.isTransition a b).isLocalIsometry
    ⟨⟨I.source_smoothOn, I.target_smoothOn, I.contDiffOn, I.mapsTo, fun x hx v => by rw [hO x hx]; exact I.norm_frameChange_apply x hx v,
      fun x hx => by rw [hO x hx]; exact I.fderiv_comp_frame_eq x hx⟩, B'.contDiffOn_liftedTransition a b, B'.liftedTransition_mem_unitary a b⟩

inductive LinearBundleMap (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type
  | smulByFunction (f : X → ℝ) | imaginaryQuaternionMul (ϖ : 𝒜.LocalFamily (SelfDualTensor ℝ)) | selfDualToScalar (ϖ : 𝒜.LocalFamily (SelfDualTensor ℝ)) | scalarToSelfDual (ϖ : 𝒜.LocalFamily (SelfDualTensor ℝ))
  | couplingScale (c : GaugeFactor r s → ℝ) | blockProjection (π : V →L[ℝ] V)
def LinearBundleMap.apply (P : QuaternionicRepresentation r s V) : LinearBundleMap 𝒜 r s V → Fin 𝒜.numCharts → RealFourSpace → DeformationDomainFiber r s V → DeformationDomainFiber r s V
  | .smulByFunction f, a, x, u => f ((𝒜.chart a).symm x) • u
  | .imaginaryQuaternionMul ϖ, a, x, u => orthogonalSumMk (P.quaternionMul (imaginaryQuaternion fun i => ϖ a x i) u.fst) 0
  | .selfDualToScalar ϖ, a, x, u => orthogonalSumMk 0 (orthogonalSumMk (∑ i, ϖ a x i • u.snd.snd i) 0)
  | .scalarToSelfDual ϖ, a, x, u => orthogonalSumMk 0 (orthogonalSumMk 0 (WithLp.toLp 2 fun i => ϖ a x i • u.snd.fst))
  | .couplingScale c, _, _, u => orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale c u.snd.fst) 0)
  | .blockProjection π, _, _, u => orthogonalSumMk (π u.fst) 0
def LinearBundleMap.IsAdmissible (B : LiftedPrincipalBundle P 𝒜) : LinearBundleMap 𝒜 r s V → Prop
  | .smulByFunction f => ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  | .imaginaryQuaternionMul ϖ | .selfDualToScalar ϖ | .scalarToSelfDual ϖ => (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ
  | .couplingScale _ => True
  | .blockProjection π => P.IsEquivariantProjection π
inductive OperatorWord (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type
  | field | applyMap (o : LinearBundleMap 𝒜 r s V) (w : OperatorWord 𝒜 r s V) | momentMap (w w' : OperatorWord 𝒜 r s V) | action (w w' : OperatorWord 𝒜 r s V)
  | constant (b : Fin s)
noncomputable def OperatorWord.IsAdmissible (B : LiftedPrincipalBundle P 𝒜) : OperatorWord 𝒜 r s V → Prop
  | .field | .constant _ => True
  | .applyMap o w => o.IsAdmissible B ∧ w.IsAdmissible B
  | .momentMap w w' | .action w w' => w.IsAdmissible B ∧ w'.IsAdmissible B
noncomputable def OperatorWord.subwords : OperatorWord 𝒜 r s V → List (OperatorWord 𝒜 r s V)
  | .field => [.field]
  | .constant b => [.constant b]
  | .applyMap o w => .applyMap o w :: w.subwords
  | .momentMap w w' => .momentMap w w' :: (w.subwords ++ w'.subwords)
  | .action w w' => .action w w' :: (w.subwords ++ w'.subwords)
def OperatorWord.sourceTerm (P : QuaternionicRepresentation r s V) (v : OperatorWord 𝒜 r s V → 𝒜.LocalFamily (DeformationDomainFiber r s V)) : OperatorWord 𝒜 r s V → 𝒜.LocalFamily (DeformationDomainFiber r s V)
  | .field => 0
  | .applyMap o w => fun a x => o.apply P a x (v w a x)
  | .momentMap w w' => fun a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (v w a x).fst (v w' a x).fst))
  | .action w w' => fun a x => orthogonalSumMk (P.infinitesimalAction (v w a x).snd.fst (v w' a x).fst) 0
  | .constant b => fun _ _ => orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr b)) 0)

namespace CompatibleMetric
variable {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
def IsShiftedCompositeOperatorSolution (m : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (f u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : Prop := u ∈ B.positiveFieldCocycle.smoothSections ∧
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, m • u a x + P.adjointChiralCodiffOperator (M.frame a) (A a) (P.unperturbedDeformationOperator (M.frame a) (A a) (u a)) x = f a x
def shiftedCompositeOperatorInverse (m : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (f : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : 𝒜.LocalFamily (DeformationDomainFiber r s V) :=
  Classical.epsilon (M.IsShiftedCompositeOperatorSolution m A f)
noncomputable def wordValue (m : ℝ) (c : Configuration 𝒜 r s V) : OperatorWord 𝒜 r s V → 𝒜.LocalFamily (DeformationDomainFiber r s V)
  | .field => fun a x => orthogonalSumMk (c.matterField a x) 0
  | .applyMap o w => M.shiftedCompositeOperatorInverse m c.potential fun a x => o.apply P a x (wordValue m c w a x)
  | .momentMap w w' => M.shiftedCompositeOperatorInverse m c.potential fun a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (wordValue m c w a x).fst (wordValue m c w' a x).fst))
  | .action w w' => M.shiftedCompositeOperatorInverse m c.potential fun a x => orthogonalSumMk (P.infinitesimalAction (wordValue m c w a x).snd.fst (wordValue m c w' a x).fst) 0
  | .constant b => M.shiftedCompositeOperatorInverse m c.potential fun _ _ => orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr b)) 0)
end CompatibleMetric

structure BlockWeightedExtension (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  numBlocks : ℕ
  blockProjection : Fin numBlocks → V →L[ℝ] V
  blockWeight : (Fin numBlocks → ℝ) → Fin numBlocks → ℝ
  numConstraints : ℕ
  constraint : (Fin numBlocks → ℝ) → Fin numConstraints → ℝ
  domain : Set (ℝ × (Fin numBlocks → ℝ))
namespace BlockWeightedExtension
variable (E : BlockWeightedExtension V)
def weightOperator (n : Fin E.numBlocks → ℝ) : V →L[ℝ] V := ∑ β, E.blockWeight n β • E.blockProjection β
def blockSqNorms [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) : Fin E.numBlocks → ℝ :=
  fun β => M.frameGeometry.integral fun a x => ‖E.blockProjection β (c.matterField a x)‖ ^ 2
structure IsAdmissible (P : QuaternionicRepresentation r s V) : Prop where
  blocks : P.IrreducibleDecomposition E.numBlocks E.blockProjection
  contDiff_weight_constraint : ContDiff ℝ ∞ E.blockWeight ∧ ContDiff ℝ ∞ E.constraint
  weight_nonneg : ∀ n β, 0 ≤ E.blockWeight n β
  isOpen_domain : IsOpen E.domain
  exists_inner_sq_le_norm_momentMap_sq : ∃ c > 0, ∀ n v, c * ⟪E.weightOperator n v, v⟫ ^ 2 ≤ ‖P.scaledMomentMap 1 (E.weightOperator n v) v‖ ^ 2
  bounded_of_weightedSum_le : ∀ C : ℝ, ∃ C' : ℝ, ∀ n, (∀ β, 0 ≤ n β) → (∀ j, |E.constraint n j| ≤ 1 / 2) → ∑ β, E.blockWeight n β * n β ≤ C →
    ∀ β, n β ≤ C'
def selfDualCurvatureMinusMoment [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (τ : GaugeFactor r s → ℝ) (c : Configuration 𝒜 r s V) :
    𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) := fun a x =>
  selfDualFieldStrength (M.frame a) (c.potential a) x - P.scaledMomentMap τ (E.weightOperator (E.blockSqNorms M c) (c.matterField a x)) (c.matterField a x)
structure IsSolution [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (τ : GaugeFactor r s → ℝ) (η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (c : Configuration 𝒜 r s V) : Prop where
  isSmoothConfiguration : M.IsSmoothConfiguration c
  curvature_eq : 𝒜.EqOnTargets (E.selfDualCurvatureMinusMoment M τ c) η
  chiralOperator_eq_zero : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperator (M.frame a) (c.potential a) (c.matterField a) x = 0
  constraint_eq_zero : E.constraint (E.blockSqNorms M c) = 0
end BlockWeightedExtension
def BlockWeightedExtension.unweighted {n : ℕ} (π : Fin n → V →L[ℝ] V) : BlockWeightedExtension V := ⟨n, π, fun _ _ => 1, 0, fun _ => Fin.elim0, univ⟩

structure ThickeningChoice (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  extension : BlockWeightedExtension V
  shift : ℝ
  numWords : ℕ
  word : Fin numWords → OperatorWord 𝒜 r s V
  constraintIndex : Fin extension.numConstraints → Fin numWords
def ThickeningChoice.IsAdmissible (p : ThickeningChoice 𝒜 r s V) (B : LiftedPrincipalBundle P 𝒜) : Prop := 0 < p.shift ∧ (∀ i, (p.word i).IsAdmissible B) ∧
  Function.Injective p.constraintIndex ∧ ∀ j, p.word (p.constraintIndex j) = .field
def ThickeningChoice.wordCombination (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ : StandardInnerSpace p.numWords) :
    𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => ∑ i, γ i • M.wordValue p.shift c (p.word i) a x

abbrev ThickenedTargetSpace (𝒜 : FiniteAtlas X) (V : Type) (N : ℕ) := 𝒜.LocalFamily V × StandardInnerSpace N × StandardInnerSpace N
abbrev AdjointFormsWithParameters (𝒜 : FiniteAtlas X) (r s N : ℕ) := 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s)) × StandardInnerSpace N

namespace ThickeningChoice
variable (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
def chiralAdjointSolutionSet : Set (ThickenedTargetSpace 𝒜 V p.numWords) := {ξ | ξ.1 ∈ B.negativeActionCocycle.smoothSections ∧
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperatorAdjoint (M.frame a) (c.potential a) (ξ.1 a) x = (p.wordCombination M c ξ.2.1 a x).fst}
def gaugeDifferentialKernel : Set (AdjointFormsWithParameters 𝒜 r s p.numWords) := {α | α.1 ∈ B.cotangentAdjointCocycle.smoothSections ∧
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (α.1 a) x = (p.wordCombination M c α.2 a x).snd}
def spinorParameterInner [MeasurableSpace X] {N : ℕ} (ξ ξ' : ThickenedTargetSpace 𝒜 V N) : ℝ :=
  (M.frameGeometry.integral fun a x => ⟪ξ.1 a x, ξ'.1 a x⟫) + ⟪ξ.2.1, ξ'.2.1⟫ + ⟪ξ.2.2, ξ'.2.2⟫
def adjointFormParameterInner [MeasurableSpace X] {N : ℕ} (α α' : AdjointFormsWithParameters 𝒜 r s N) : ℝ :=
  (M.frameGeometry.integral fun a x => ⟪α.1 a x, α'.1 a x⟫) + ⟪α.2, α'.2⟫
def IsOrthonormalSolutionBasis [MeasurableSpace X] {k : ℕ} (χ : Fin k → ThickenedTargetSpace 𝒜 V p.numWords) : Prop :=
  (∀ i, χ i ∈ p.chiralAdjointSolutionSet M c) ∧ (∀ i j, spinorParameterInner M (χ i) (χ j) = if i = j then 1 else 0) ∧
    ∀ ξ ∈ p.chiralAdjointSolutionSet M c, ξ ∈ Submodule.span ℝ (range χ)
def IsBlockwiseSurjective [MeasurableSpace X] : Prop := ∀ u ∈ B.positiveFieldCocycle.smoothSections,
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.unperturbedDeformationOperator (M.frame a) (c.potential a) (u a) x = 0) →
  (∀ i, (M.frameGeometry.integral fun a x => ⟪(u a x).fst, (M.wordValue p.shift c (p.word i) a x).fst⟫) = 0 ∧
    (M.frameGeometry.integral fun a x => ⟪(u a x).snd, (M.wordValue p.shift c (p.word i) a x).snd⟫) = 0) → u = 0
end ThickeningChoice

structure StabilizedConfiguration (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) (N : ℕ) where
  time : ℝ
  configuration : Configuration 𝒜 r s V
  spinorParameter : StandardInnerSpace N
  curvatureParameter : StandardInnerSpace N
namespace StabilizedConfiguration
variable {p : ThickeningChoice 𝒜 r s V} {B : LiftedPrincipalBundle P 𝒜} (z : StabilizedConfiguration 𝒜 r s V p.numWords) (M : ℝ → CompatibleMetric B) (τ : ℝ → GaugeFactor r s → ℝ)
  (η : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
structure IsSolution [MeasurableSpace X] : Prop where
  isSmoothConfiguration : (M z.time).IsSmoothConfiguration z.configuration
  matterField_mem_smoothSections : z.configuration.matterField ∈ B.positiveActionCocycle.smoothSections
  curvature_eq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, p.extension.selfDualCurvatureMinusMoment (M z.time) (τ z.time) z.configuration a x =
    η z.time a x + (p.wordCombination (M z.time) z.configuration z.curvatureParameter a x).snd.snd
  chiralOperatorAdjoint_chiralOperator_eq : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperatorAdjoint ((M z.time).frame a) (z.configuration.potential a) (P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a)) x =
    (p.wordCombination (M z.time) z.configuration z.spinorParameter a x).fst
  curvatureParameter_eq_constraint : ∀ j, z.curvatureParameter (p.constraintIndex j) = p.extension.constraint (p.extension.blockSqNorms (M z.time) z.configuration) j
def stabilizedSection : ThickenedTargetSpace 𝒜 V p.numWords :=
  (𝒜.indicatorTarget fun a => P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a), z.spinorParameter, z.curvatureParameter)
def normSq [MeasurableSpace X] : ℝ := ThickeningChoice.spinorParameterInner (M z.time) (z.stabilizedSection M) (z.stabilizedSection M)
def MatterFieldNormLt (b : ℝ) : Prop := ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖z.configuration.matterField a x‖ < b
end StabilizedConfiguration

end MonopoleEquations
