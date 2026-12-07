import FourManifoldQuotient.FourManifolds.ClosedFourManifold
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.AlternatingRankSum

open scoped Manifold ContDiff ContinuousMap
open Set Metric CategoryTheory

namespace FourManifoldQuotient

def HomotopyEquivFourSphereOfHomology : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (C : Type) [TopologicalSpace C] [T2Space C]
    [Topology.CWComplex (univ : Set C)] [Topology.RelCWComplex.Finite (univ : Set C)],
    Nonempty (X ≃ₕ C) → SimplyConnectedSpace X →
    (∀ k, 1 ≤ k → k ≤ 3 → Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology X k)) →
    Nonempty (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology X 4 ≅ ModuleCat.of ℤ ℤ) →
    (∀ k, 5 ≤ k → Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology X k)) → Nonempty (X ≃ₕ FourSphere)

def ClosedFourManifoldTopHomology : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace RealFourSpace M] [ClosedFourManifold M] [SimplyConnectedSpace M],
    Subsingleton (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 3) ∧ Nonempty (ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 4 ≅ ModuleCat.of ℤ ℤ)

def ClosedFourManifoldSecondHomologyTorsionFree : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace RealFourSpace M] [ClosedFourManifold M] [SimplyConnectedSpace M]
    (n : ℤ) (x : ClassicalDifferentialTopology.HomologyAndMappingTori.integralHomology M 2), n ≠ 0 → n • x = 0 → x = 0

def HomotopyEquivFourSphereOfAlternatingRankSumTwo : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace RealFourSpace M] [ClosedFourManifold M] [SimplyConnectedSpace M],
    ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.truncatedAlternatingRankSum M 5 = 2 → Nonempty (M ≃ₕ FourSphere)

structure IsTorusTubeEmbedding {Y : Type} [TopologicalSpace Y] (b : CircleProdCircle × ℂ → Y) : Prop where
  isOpenEmbedding_restrict_ball : Topology.IsOpenEmbedding
    (fun p : ↥((univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1) => b p.1)

def zeroSectionTorus {Y : Type} (b : CircleProdCircle × ℂ → Y) : Set Y := range fun t => b (t, 0)

end FourManifoldQuotient
