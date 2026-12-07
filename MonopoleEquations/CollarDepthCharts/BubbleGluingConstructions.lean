import MonopoleEquations.QuotientGluingModel.TubeAtlas
import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

structure ConstantChoice where
  parameters : Parameters
  initialDepth : ℝ
  lengthOffset : ℝ
  radius : ℝ
  depthBound : ℝ
  smallRadius : ℝ
  terminalDepth : ℝ

def constantChoiceFilter : Filter ConstantChoice := smallRadiusThenLargeLength.bind fun k => atTop.bind fun s1 => atTop.bind fun A =>
  (𝓝[>] (0 : ℝ)).bind fun r => atTop.bind fun S2 => (𝓝[>] (0 : ℝ)).bind fun r1 =>
  atTop.map fun s3 => (⟨k, s1, A, r, S2, r1, s3⟩ : ConstantChoice)

theorem eventually_constantChoiceFilter_iff {P : ConstantChoice → Prop} : (∀ᶠ c in constantChoiceFilter, P c) ↔ ∀ᶠ k in smallRadiusThenLargeLength, ∀ᶠ s1 in atTop, ∀ᶠ A in atTop,
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ S2 in atTop, ∀ᶠ r1 in 𝓝[>] (0 : ℝ), ∀ᶠ s3 in atTop,
      P ⟨k, s1, A, r, S2, r1, s3⟩ := by
  simp only [constantChoiceFilter, eventually_bind, eventually_map]

abbrev smoothStep : ℝ → ℝ := Real.smoothTransition
def smoothRamp (a s : ℝ) : ℝ := s * smoothStep (s - a)
def isVertical : TubeFace → Bool
  | .vertical | .verticalDeck | .verticalInv | .verticalInvDeck => true
  | _ => false
def faceMultiplicity (D : TubeFace) : ℝ := if isVertical D then 2 else 1
def endDepth (D : TubeFace) (j : Fin 3) (w : ℂ) : ℝ :=
  if isVertical D then ![-logNorm (transitionAtZero w), -logNorm (transitionAtInfinity w), -logNorm (localCoordAtOne w)] j else ![-2 * logNorm w, 2 * logNorm w, -logNorm (localCoordAtOne w)] j
def endCoordinate (D : TubeFace) (j : Fin 3) (w : ℂ) : ℂ :=
  if isVertical D then ![transitionAtZero w, transitionAtInfinity w, localCoordAtOne w] j else ![w, w⁻¹, localCoordAtOne w] j
def neighborFace : TubeFace → Fin 3 → TubeFace
  | .vertical => ![.horizontalNegDeck, .horizontalDeck, .verticalDeck] | .verticalInvDeck => ![.horizontalDeck, .horizontalNeg, .verticalInv]
  | .verticalDeck => ![.horizontalNeg, .horizontal, .vertical] | .verticalInv => ![.horizontal, .horizontalNegDeck, .verticalInvDeck]
  | .horizontal => ![.verticalDeck, .verticalInv, .horizontalDeck] | .horizontalNegDeck => ![.verticalInv, .vertical, .horizontalNeg]
  | .horizontalDeck => ![.vertical, .verticalInvDeck, .horizontal] | .horizontalNeg => ![.verticalInvDeck, .verticalDeck, .horizontalNegDeck]
def cornerInTriangle : TubeFace → Fin 3 → Bool
  | .vertical => ![true, false, true] | .verticalInvDeck => ![false, true, true]
  | .verticalDeck => ![true, false, true] | .verticalInv => ![true, false, true]
  | .horizontal => ![false, true, false] | .horizontalNegDeck => ![false, true, false]
  | .horizontalDeck => ![false, false, false] | .horizontalNeg => ![true, true, false]
def rampedDepthCorrection (a : ℝ) (D : TubeFace) (w : ℂ) : ℝ := -smoothRamp a (endDepth D (if isVertical D then 2 else 1) w) / 2
def tubeLogWeight (a : ℝ) (D : TubeFace) (p : ComplexTwoSpace) : ℝ := faceMultiplicity D * (-logNorm p.1 + rampedDepthCorrection a D p.2)
def depthThreshold (k : Parameters) : ℝ := Real.log (10 / k.cutoffRadius) + 1

def extendByZero (k : Parameters) (D : TubeFace) (g : ComplexTwoSpace → ℝ) (u : ComplexTwoSpace) : ℝ :=
  open Classical in if h : ∃ p ∈ tubeDomain k D, tubeChart k D p = u then g h.choose else 0

def logSincProfile (y : ℝ) : ℝ := -Real.log y - Real.log (Real.sinc (π * (1 - y)))
def regularizedLogSincProfile (y : ℝ) : ℝ := Real.log (1 - y) - Real.log (Real.sinc (π * y))
def selfInteractionTerm (A t l : ℝ) : ℝ := -2 * Real.log ((A + l) / A) + regularizedLogSincProfile (t * (A + l)) - regularizedLogSincProfile (t * A)
def farInteractionTerm (A t l : ℝ) : ℝ := logSincProfile (1 - t * (A + l)) - logSincProfile (1 - t * A)

def logTwoFormCoefficients (u : ComplexTwoSpace) : Fin 5 → ℂ :=
  let Y := (1 + u.1) * u.2 - 2
  ![u.1 * (Y ^ 2 - u.1 ^ 2 * u.2 ^ 2), (√7 : ℝ) * u.1 ^ 2 * u.2 ^ 2, 2 * u.1 * u.2 * Y,
    (√7 : ℝ) * u.1 * u.2 ^ 2, Y ^ 2 - u.2 ^ 2]
def logSumSqTwoForms (u : ComplexTwoSpace) : ℝ := Real.log (∑ i, ‖logTwoFormCoefficients u i‖ ^ 2)
def logVolumeDensity (u : ComplexTwoSpace) : ℝ :=
  logSumSqTwoForms u - 2 * logNorm (4 * u.1 * (u.2 - 1) * (u.1 * u.2 - 1) * ((1 + u.1) * u.2 - 1))
def pantsLogDensity (w : ℂ) : ℝ := Real.log ((1 + ‖w‖ ^ 2 + ‖w - 1‖ ^ 2) / 2) - 2 * logNorm (w * (w - 1))
def pantsEndLogDensity (D : TubeFace) (j : Fin 3) (w : ℂ) : ℝ := pantsLogDensity w - 2 * logNorm (deriv (endCoordinate D j) w / endCoordinate D j w)
def logAbsDetFDeriv (Φ : ComplexTwoSpace → ComplexTwoSpace) (p : ComplexTwoSpace) : ℝ := Real.log |(fderiv ℝ Φ p).det|
def tubeLogDensityRatio (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) : ℝ := logVolumeDensity (tubeChart k D p) + logAbsDetFDeriv (tubeChart k D) p + 2 * logNorm p.1 - pantsLogDensity p.2

namespace ConstantChoice
variable (c : ConstantChoice)
def tubeDepth (D : TubeFace) (p : ComplexTwoSpace) : ℝ := smoothStep (tubeLogWeight (depthThreshold c.parameters) D p - c.initialDepth) * tubeLogWeight c.initialDepth D p
def depth (D : TubeFace) : ComplexTwoSpace → ℝ := extendByZero c.parameters D (c.tubeDepth D)
def neighbourDepth (D : TubeFace) (j : Fin 3) (w : ℂ) : ℝ := smoothRamp c.initialDepth (endDepth D j w)
def depthCutoff (D : TubeFace) (u : ComplexTwoSpace) : ℝ := smoothStep (c.depth D u - c.terminalDepth)
def overlapCorrection (u : ComplexTwoSpace) : ℝ := ∑ D, c.depthCutoff D u * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u -
  (∑ D, ∑ j, c.depthCutoff D u * c.depthCutoff (neighborFace D j) u *
    (extendByZero c.parameters (neighborFace D j) (tubeLogDensityRatio c.parameters (neighborFace D j)) u - extendByZero c.parameters D (fun p => pantsEndLogDensity D j p.2) u)) / 2
def farPotential (t : ℝ) (u : ComplexTwoSpace) : ℝ := ∑ D, farInteractionTerm c.lengthOffset t (c.depth D u) +
  (∑ D, ∑ j, if cornerInTriangle D j then farInteractionTerm c.lengthOffset t (c.depth D u + c.depth (neighborFace D j) u) - farInteractionTerm c.lengthOffset t (c.depth D u) -
    farInteractionTerm c.lengthOffset t (c.depth (neighborFace D j) u) else 0) / 2
def potential (t : ℝ) (u : ComplexTwoSpace) : ℝ := logVolumeDensity u - c.overlapCorrection u + ∑ D, selfInteractionTerm c.lengthOffset t (c.depth D u) + c.farPotential t u
def triangularEndDepthSum (D : TubeFace) (w : ℂ) : ℝ := ∑ j, if cornerInTriangle D j then c.neighbourDepth D j w else 0
def basePotential (t : ℝ) (D : TubeFace) (w : ℂ) : ℝ := pantsLogDensity w + ∑ j, (-(smoothStep (c.neighbourDepth D j w - c.terminalDepth) * pantsEndLogDensity D j w) +
  selfInteractionTerm c.lengthOffset t (c.neighbourDepth D j w) + if cornerInTriangle D j then 0 else farInteractionTerm c.lengthOffset t (c.neighbourDepth D j w))
def tubeModelPotential (t : ℝ) (D : TubeFace) (p : ComplexTwoSpace) : ℝ := -2 * logNorm p.1 + c.basePotential t D p.2 + selfInteractionTerm c.lengthOffset t (tubeLogWeight c.initialDepth D p) +
  farInteractionTerm c.lengthOffset t (tubeLogWeight c.initialDepth D p + c.triangularEndDepthSum D p.2)
def deepLocus (D : TubeFace) : Set ComplexTwoSpace := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ c.initialDepth + 1 < tubeLogWeight (depthThreshold c.parameters) D p}
def potentialDomain (t : ℝ) : Set ComplexTwoSpace := {u ∈ genericLocus | ∀ D, t * (c.lengthOffset + c.depth D u) < 4 / 5 ∧
  ∀ j, cornerInTriangle D j → t * (c.lengthOffset + c.depth D u + c.depth (neighborFace D j) u) < 4 / 5}
end ConstantChoice

structure ProfileFunctionProperties : Prop where
  contDiff_sinc_and_pos : ContDiff ℝ ∞ Real.sinc ∧ ∀ x, |x| < π → 0 < Real.sinc x
  profile_isSmoothNear : ∀ y ∈ Ioo (0 : ℝ) 2, IsSmoothNear logSincProfile y
  regularizedProfile_isSmoothNear : ∀ y ∈ Ioo (-1 : ℝ) 1, IsSmoothNear regularizedLogSincProfile y
  profile_one_and_regularized_zero : logSincProfile 1 = 0 ∧ regularizedLogSincProfile 0 = 0
  profile_eq_neg_two_log_add : ∀ y ∈ Ioo (0 : ℝ) 1, logSincProfile y = -2 * Real.log y + regularizedLogSincProfile y
  profile_add_profile_one_sub : ∀ y ∈ Ioo (0 : ℝ) 1, logSincProfile y + logSincProfile (1 - y) = -2 * Real.log (Real.sin (π * y) / π)
  inv_sq_le_deriv_deriv_profile : ∀ y ∈ Ioc (0 : ℝ) 1, (y ^ 2)⁻¹ ≤ deriv (deriv logSincProfile) y
  ownTerm_eq_sub_profile : ∀ A t l : ℝ, 0 < A → 0 < t → t * A < 1 → 0 < A + l → t * (A + l) < 1 →
    selfInteractionTerm A t l = logSincProfile (t * (A + l)) - logSincProfile (t * A)
  inv_sq_le_deriv_deriv_ownTerm : ∀ A t l : ℝ, 0 < A → 0 ≤ t → 0 < A + l → t * (A + l) < 1 → IsSmoothNear (selfInteractionTerm A t) l ∧
    ((A + l) ^ 2)⁻¹ ≤ deriv (deriv (selfInteractionTerm A t)) l
  deriv_deriv_farTerm_nonneg : ∀ A t l : ℝ, 0 ≤ t → 0 ≤ A + l → t * (A + l) < 1 → IsSmoothNear (farInteractionTerm A t) l ∧
    0 ≤ deriv (deriv (farInteractionTerm A t)) l
  exists_abs_deriv_le : ∃ C : ℝ, ∀ A t l : ℝ, 0 < A → 0 ≤ t → 0 < A + l → t * (A + l) ≤ 9 / 10 →
    |deriv (selfInteractionTerm A t) l| ≤ C / (A + l) ∧ |deriv (farInteractionTerm A t) l| ≤ C * t
  isSmoothNear_jointly : ∀ A : ℝ, 0 < A → ∀ z : ℝ × ℝ, 0 < A + z.2 → |z.1 * A| < 1 → |z.1 * (A + z.2)| < 1 →
    IsSmoothNear (fun z : ℝ × ℝ => selfInteractionTerm A z.1 z.2) z ∧ IsSmoothNear (fun z : ℝ × ℝ => farInteractionTerm A z.1 z.2) z

def DepthFunctionProperties : Prop := ∀ᶠ c in constantChoiceFilter, TubeAtlas c.parameters ∧ 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth ∧ 1 ≤ c.lengthOffset ∧ 0 < c.radius ∧ c.radius ≤ 1 / 10 ^ 6 ∧
  2 * c.initialDepth + 4 ≤ c.depthBound ∧ 0 < c.smallRadius ∧ c.smallRadius ≤ 1 ∧ 4 * c.depthBound ≤ c.terminalDepth ∧ ∀ D : TubeFace,
  (∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧ ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w) ∧
  (∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
    p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2) ∧
  (∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p) ∧ IsOpen (c.deepLocus D) ∧
  (∀ w : ℂ, ∀ j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2) ∧
  ∀ g : ComplexTwoSpace → ℝ, ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D g (tubeChart c.parameters D p) = g p

def TubeDepthProperties : Prop := ∀ᶠ c in constantChoiceFilter, ∀ D : TubeFace,
  (∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧ (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u) ∧
    (c.depth D u ≠ 0 → ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p)) ∧
  (∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0) ∧
  ∀ S : ℝ, IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S}

end MonopoleEquations.BubbleGluing
