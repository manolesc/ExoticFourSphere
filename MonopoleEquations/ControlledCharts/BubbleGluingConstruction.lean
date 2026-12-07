import MonopoleEquations.CollarDepthCharts.GluedFrameData
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def tubeChartInv (k : Parameters) (D : TubeFace) (u : ComplexTwoSpace) : ComplexTwoSpace :=
  open Classical in if h : ∃ p ∈ tubeDomain k D, tubeChart k D p = u then h.choose else 0
def complexLinearPart (T : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := (1 / 2 : ℝ) • (T - complexStructureCLM ∘L T ∘L complexStructureCLM)
def adjointConj (A H : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := ContinuousLinearMap.adjoint A ∘L H ∘L A
def tubeChartFDeriv (k : Parameters) (D : TubeFace) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := fderiv ℝ (realMapOfComplexPairMap (tubeChart k D)) (complexPairToRealFourSpace (tubeChartInv k D (realFourSpaceToComplexPair x)))

namespace ConstantChoice
variable (c : ConstantChoice) (L : ℝ)
def potentialOnRealFourSpace : RealFourSpace → ℝ := c.potential (scaleParameter c L) ∘ realFourSpaceToComplexPair
def tubeModelPotentialOnRealFourSpace (D : TubeFace) : RealFourSpace → ℝ := c.tubeModelPotential (scaleParameter c L) D ∘ realFourSpaceToComplexPair
def modelBlendWeight (D : TubeFace) (x : RealFourSpace) : ℝ := smoothStep (c.depth D (realFourSpaceToComplexPair x) / errorZoneDepth L - 2)
def gluedStructureMap (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  1 + ∑ D, c.modelBlendWeight L D x • (complexLinearPart (tubeChartFDeriv c.parameters D x) ∘L (tubeChartFDeriv c.parameters D x).inverse - 1)
def tubeMetricOperator (D : TubeFace) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  adjointConj (complexLinearPart (tubeChartFDeriv c.parameters D x)).inverse (complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (tubeChartInv c.parameters D (realFourSpaceToComplexPair x))))
def gluedMetricOperator (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := complexSecondDeriv (c.potentialOnRealFourSpace L) x + ∑ D, c.modelBlendWeight L D x • (c.tubeMetricOperator L D x - complexSecondDeriv (c.potentialOnRealFourSpace L) x)
def gluedFrame : Frame := frameOfMetric (c.gluedStructureMap L) (c.gluedMetricOperator L)
def gluedLogVolume (x : RealFourSpace) : ℝ := potentialLogVolume (c.potentialOnRealFourSpace L) x +
  ∑ D, c.modelBlendWeight L D x * (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (tubeChartInv c.parameters D (realFourSpaceToComplexPair x))) - potentialLogVolume (c.potentialOnRealFourSpace L) x)
def enlargedRegion (t : ℝ) : Set ComplexTwoSpace := {u ∈ genericLocus | ∀ D, t * (c.lengthOffset + c.depth D u) < 9 / 10 ∧
  ∀ j, cornerInTriangle D j → t * (c.lengthOffset + c.depth D u + c.depth (neighborFace D j) u) < 9 / 10}
end ConstantChoice

def faceSymmetry : TubeFace → ComplexTwoSpace → ComplexTwoSpace
  | .vertical | .horizontal => id
  | .verticalInvDeck | .horizontalNegDeck => negInversionSymmetry
  | .verticalDeck | .horizontalDeck => deckInvolution
  | .verticalInv | .horizontalNeg => negInversionSymmetry ∘ deckInvolution
def rawFaceChart (D : TubeFace) (p : ComplexTwoSpace) : ComplexTwoSpace := if isVertical D then (p.1, (p.2 - 1) / (p.1 * p.2)) else (p.2, (1 - p.1 * p.2)⁻¹)
def faceChart (D : TubeFace) : ComplexTwoSpace → ComplexTwoSpace := faceSymmetry D ∘ rawFaceChart D
def tubeCoordChangeFactor (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) : ℂ :=
  if isVertical D then 1 else 2 / ((2 - p.1 * horizontalCoefficient k p.2) * (1 - k.cutoffNearOne p.2 * horizontalZCoord k p / 2))
def tubeCoordChangeSnd (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) : ℂ :=
  if isVertical D then (4 * p.2 + k.cutoffNearOne p.2 * p.1 * (1 + p.2)) / (4 - k.cutoffNearOne p.2 * p.1 * (1 + p.2))
  else p.2 * (1 - k.cutoffNearOne p.2 * horizontalZCoord k p / 2)
def tubeCoordChange (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1 * tubeCoordChangeFactor k D p, tubeCoordChangeSnd k D p)
def scaledExpChart (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) : ComplexTwoSpace := (p.1 * Complex.exp (α * ξ.1), p.2 + β * ξ.2)
def volumeFormPullback (u : ComplexTwoSpace → ℝ) (Φ : ComplexTwoSpace → ComplexTwoSpace) (p : ComplexTwoSpace) : ℝ := u (Φ p) + logAbsDetFDeriv Φ p

structure IsControlledHolomorphicChart (c : ConstantChoice) (L : ℝ) (u : ComplexTwoSpace) (Φ : ComplexTwoSpace → ComplexTwoSpace) (C ε : ℝ) : Prop where
  map_zero : Φ 0 = u
  analyticAt_complexDerivDet_ne_zero : ∀ x ∈ ball (0 : RealFourSpace) 1, AnalyticAt ℂ Φ (realFourSpaceToComplexPair x) ∧ complexDerivDet Φ (realFourSpaceToComplexPair x) ≠ 0 ∧ Φ (realFourSpaceToComplexPair x) ∈ c.enlargedRegion (scaleParameter c L)
  pullbackPotential_deriv_bounded : ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) x ∧
    ∀ j ≤ 16, ‖iteratedFDeriv ℝ j (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) x‖ ≤ C
  complexSecondDeriv_coercive : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) x v, v⟫
  depth_deriv_bounded : ∀ D, ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (logDepth c D ∘ realMapOfComplexPairMap Φ) x ∧ ‖fderiv ℝ (logDepth c D ∘ realMapOfComplexPairMap Φ) x‖ ≤ 1 / 10 ^ 5 ∧
    ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun y => logDepth c D (realMapOfComplexPairMap Φ y) - logDepth c D (complexPairToRealFourSpace u)) x‖ ≤ C
  multiplicity_bounded : ∃ n : ℕ, MultiplicityLe (realMapOfComplexPairMap Φ) (ball 0 1) n ∧ (n : ℝ) ≤ C * ∏ D, (c.lengthOffset + c.depth D u)
  data_close_to_pullbackPotential : ∀ x ∈ ball (0 : RealFourSpace) 1,
    let θ' := fun y => (fderiv ℝ (realMapOfComplexPairMap Φ) y).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ y) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) y
    let H' := fun y => adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) y) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ y))
    IsSmoothNear θ' x ∧ IsSmoothNear H' x ∧ IsSmoothNear (c.gluedLogVolume L ∘ realMapOfComplexPairMap Φ) x ∧ ∀ j ≤ 12,
      ‖iteratedFDeriv ℝ j (fun y => θ' y - 1) x‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ j (fun y => H' y - complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y) x‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ j (fun y => c.gluedLogVolume L (realMapOfComplexPairMap Φ y) - potentialLogVolume (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y) x‖ ≤ ε
end MonopoleEquations.BubbleGluing
