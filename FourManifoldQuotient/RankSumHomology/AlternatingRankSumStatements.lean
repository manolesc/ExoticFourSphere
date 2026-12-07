import FourManifoldQuotient.CellHolonomy.AlternatingRankSum
import FourManifoldQuotient.EtaleQuotientGluing.EtaleEquivalenceQuotient
import Mathlib.Topology.Covering.Basic

open scoped Manifold ContDiff Topology
open Set Metric

namespace FourManifoldQuotient

def IsRotationInvariant (S : Set ComplexTwoSpace) : Prop := ∀ p ∈ S, p.1 ≠ 0 ∧ ∀ u : Circle, ((u : ℂ) * p.1, p.2) ∈ S

def TransfersFiniteHomologyAndRankSum {X : Type} [TopologicalSpace X] (Y Y' : Set X) : Prop :=
  HasFiniteHomology ↥Y → HasFiniteHomology ↥Y' ∧ ∀ c, HasAlternatingRankSum ↥Y' c → HasAlternatingRankSum ↥Y c

def RotationInvariantExcision : Prop :=
  (∀ S : Set ComplexTwoSpace, IsRotationInvariant S → HasFiniteHomology ↥S → HasAlternatingRankSum ↥S 0) ∧
  ∀ (X : Type) [TopologicalSpace X] (Y Y' : Set X) (ι : Type) [Finite ι] (g : ι → ComplexTwoSpace → X)
    (S Z : ι → Set ComplexTwoSpace), IsOpen Y → IsOpen Y' → Y' = Y \ ⋃ i, g i '' Z i →
    (∀ i, Z i ⊆ S i ∧ IsRotationInvariant (S i) ∧ IsRotationInvariant (S i \ Z i) ∧ g i '' S i ⊆ Y ∧
      Topology.IsOpenEmbedding (fun p : ↥(S i) => g i p.1)) →
    (∀ i j, i ≠ j → Disjoint (g i '' S i) (g j '' S j)) →
    ((∀ i, HasFiniteHomology ↥(S i \ Z i)) → TransfersFiniteHomologyAndRankSum Y Y') ∧
    ((∀ i, HasFiniteHomology ↥(S i)) → HasFiniteHomology ↥Y → HasFiniteHomology ↥Y' → ∀ c, HasAlternatingRankSum ↥Y c → HasAlternatingRankSum ↥Y' c)

def DoubleCoverAlternatingRankSum : Prop :=
  ∀ (Y B : Type) [TopologicalSpace Y] [TopologicalSpace B] (p : Y → B), IsCoveringMap p →
    (∀ b, (p ⁻¹' {b}).ncard = 2) → HasFiniteHomology Y → ∀ c, HasAlternatingRankSum B c → HasAlternatingRankSum Y (2 * c)

def QuotientFillingAlternatingRankSum : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X], HasFiniteHomology X ∧
    ∀ c, HasAlternatingRankSum X c → ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.truncatedAlternatingRankSum X 5 = c) ∧
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (c : TubularInvolution X)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (Sg : Type) [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
    [ClosedFourManifold Sg] (_ : QuotientFilling c A Sg) (n : ℤ), HasAlternatingRankSum X (2 * n) → HasAlternatingRankSum Sg n

end FourManifoldQuotient
