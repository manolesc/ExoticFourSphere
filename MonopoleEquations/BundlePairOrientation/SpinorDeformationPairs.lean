import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
import MonopoleEquations.GaugeRepresentations.UnitChargeBlocks
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations

section
variable {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
def oneFormMap (L : W →L[ℝ] W₁) : CotangentTensor W →L[ℝ] CotangentTensor W₁ := pullbackTensorMap 1 L
def scalarSelfDualMap (L : W →L[ℝ] W₁) : OrthogonalSum W (SelfDualTensor W) →L[ℝ] OrthogonalSum W₁ (SelfDualTensor W₁) := orthogonalSumMap L (selfDualTensorMap 1 L)
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def TransitionCocycle.IsUnitConjugation (κ : TransitionCocycle 𝒜 ℍ) : Prop :=
  κ.IsOrthogonalCocycle ∧ ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∃ p : ℍ, ‖p‖ = 1 ∧ ∀ y, κ a b x y = p * y * star p
def TransitionCocycle.IsUnitSection (κ : TransitionCocycle 𝒜 ℍ) (g : 𝒜.LocalFamily ℍ) : Prop := κ.IsSmoothSection g ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖g a x‖ = 1
def TransitionCocycle.IsImaginarySection (κ : TransitionCocycle 𝒜 ℍ) (g : 𝒜.LocalFamily ℍ) : Prop := κ.IsSmoothSection g ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, (g a x).re = 0

namespace LiftedPrincipalBundle
variable (B : LiftedPrincipalBundle P 𝒜)
def cotangentTensor (κ : TransitionCocycle 𝒜 W) : TransitionCocycle 𝒜 (CotangentTensor W) := fun a b x => pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (κ a b x)
def spinorPair : BundlePairWithSymbol 𝒜 V V := ⟨B.positiveActionCocycle, B.negativeActionCocycle, P.symbol, P.adjointSymbol⟩
def codiffSelfDualPair (κ : TransitionCocycle 𝒜 W) : BundlePairWithSymbol 𝒜 (CotangentTensor W) (OrthogonalSum W (SelfDualTensor W)) := ⟨B.cotangentTensor κ, κ.orthogonalSum (B.selfDualCocycle κ), codiffSelfDualSymbol W, codiffSelfDualSymbolAdjoint W⟩
def deformationPair : BundlePairWithSymbol 𝒜 (OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) (OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V) := (B.codiffSelfDualPair B.adjointCocycle).orthogonalSum B.spinorPair
def quaternionConjugationCocycle (i : Fin r) : TransitionCocycle 𝒜 ℍ := fun a b x =>
  ContinuousLinearMap.mulLeftRight ℝ ℍ ((B.liftedTransition a b x).2.2.1 i) (star ((B.liftedTransition a b x).2.2.1 i))
def selfDualAdjointCocycle (i : Fin r) : TransitionCocycle 𝒜 (SelfDualTensor ℝ) := fun a b x => selfDualTensorMap ((B.liftedTransition a b x).2.2.1 i) 1
def IsPositiveSpinFactor (i : Fin r) : Prop := ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B.liftedTransition a b x).2.2.1 i = (B.liftedTransition a b x).1
def CircleFactorsTrivial : Prop := ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B.liftedTransition a b x).2.2.2 = 1
end LiftedPrincipalBundle

namespace CompatibleMetric
variable {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
def codiffSelfDualIndex (κ : TransitionCocycle 𝒜 W) : ℤ := (B.codiffSelfDualPair κ).index M.frameGeometry
def codiffSelfDualSign (κ : TransitionCocycle 𝒜 W) (k : ℕ) (L : 𝒜.LocalFamily (W →L[ℝ] W)) : ℤ :=
  (B.codiffSelfDualPair κ).orientationSignOfFamilies M.frameGeometry k (fun a x => oneFormMap (L a x)) fun a x => scalarSelfDualMap (L a x)
def codiffSelfDualAdjointSign (κ : TransitionCocycle 𝒜 W) (k : ℕ) (L : 𝒜.LocalFamily (W →L[ℝ] W)) : ℤ :=
  (B.codiffSelfDualPair κ).adjoint.orientationSignOfFamilies M.frameGeometry k (fun a x => scalarSelfDualMap (L a x)) fun a x => oneFormMap (L a x)
def spinorSign (k : ℕ) (L : 𝒜.LocalFamily (V →L[ℝ] V)) : ℤ := B.spinorPair.orientationSignOfFamilies M.frameGeometry k L L
def deformationSign (k : ℕ) (l : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)) (L : 𝒜.LocalFamily (V →L[ℝ] V)) : ℤ :=
  B.deformationPair.orientationSignOfFamilies M.frameGeometry k (fun a x => orthogonalSumMap (oneFormMap (l a x)) (L a x)) fun a x => orthogonalSumMap (scalarSelfDualMap (l a x)) (L a x)
def trivialCodiffSelfDualIndex : ℤ := M.codiffSelfDualIndex (TransitionCocycle.trivial 𝒜 ℝ)
end CompatibleMetric

def TransitionCocycle.IsBundleIsomorphism {W₁ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁)
    (L : 𝒜.LocalFamily (W →L[ℝ] W₁)) : Prop := κ.IsBundleMorphism κ₁ L ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, (L a x).IsInvertible

def GaugeAmbientAlgebra.mulSingle (i : Fin r) (p : ℍ) : GaugeAmbientAlgebra r s := (Pi.mulSingle i p, 1)
def InfinitesimalGaugeAlgebra.single (j : Fin r) (w : ℍ) : InfinitesimalGaugeAlgebra r s := InfinitesimalGaugeAlgebra.ofGaugeAlgebra (Pi.single j w, 0)
structure QuaternionicRepresentation.IsDoubletProjection (P : QuaternionicRepresentation r s V) (j : Fin r) (π : V →L[ℝ] V) : Prop where
  idempotent : π * π = π
  commute_quaternionMul : ∀ a, π * P.quaternionMul a = P.quaternionMul a * π
  commute_groupAction : ∀ g, π * P.groupAction g = P.groupAction g * π
  infinitesimalAction_sq_mul_eq_neg_norm_sq : ∀ w : ℍ, w.re = 0 → P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j w) * P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j w) * π = -(‖w‖ ^ 2 • π)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def QuaternionInnerProductSpace.realMatrixAction (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι :=
  QuaternionInnerProductSpace.rightMatrixAction fun i j => (L (EuclideanSpace.single j 1) i : ℍ)
end
end MonopoleEquations
