import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
open Set FourManifoldQuotient
namespace MonopoleEquations.BubbleGluing

def TruncatedHeightProperties : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ D : TubeFace,
  (∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → g.truncatedHeight D p ≤ 2 →
    p ∈ g.normalizedTubeDomain D ∧ relativeNormalSize g.params D (g.fromNormalized D p) ≤ Real.exp (-g.depth / 100)) ∧
  ContinuousOn (g.truncatedHeight D) {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} ∧
  (∀ p ∈ g.normalizedTubeDomain D, g.cappedTubeHeight D (g.normalizedTubeChart D p) = min (g.truncatedHeight D p) 2) ∧
  (∀ u, u ∉ tube g.params D → g.cappedTubeHeight D u = 2) ∧ ContinuousOn (g.cappedTubeHeight D) genericLocus

end MonopoleEquations.BubbleGluing
