import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
def TubeDepthEstimate : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∃ C : ℝ, ∀ D, ∀ p ∈ tubeDomain c.parameters D,
  |c.depth D (tubeChart c.parameters D p) - max (tubeLogWeight c.initialDepth D p) 0| ≤ C ∧
  ∀ j, |c.depth (neighborFace D j) (tubeChart c.parameters D p) - c.neighbourDepth D j p.2| ≤ C
def heightOverBoundary (L : ℝ) (D : TubeFace) (a : ℝ) (b : Fin 3 → ℝ) : ℝ :=
  if D = .horizontalDeck then 3 * L - a - b 2 else
    (2 * L - 2 * a - (∑ j, if cornerInTriangle D j then b j else 0) + if D = .horizontalNeg then 2 * b 2 else 0) / (2 * faceMultiplicity D)
def HeightOverBoundaryEstimate : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  ∀ D, ∀ p ∈ g.normalizedTubeDomain D, |logNorm p.1 - heightOverBoundary L D (tubeLogWeight c.initialDepth D (g.fromNormalized D p)) fun j => c.neighbourDepth D j (g.fromNormalized D p).2| ≤ C
def MemMiddleDomainOfDepthClose : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  ∀ u ∈ g.middlePieceAwayFromCorners, IsShallow c (5 / 4 * g.depth) u → ∀ u' ∈ genericLocus,
    (∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5) → u' ∈ g.middleDomain
end MonopoleEquations.BubbleGluing
