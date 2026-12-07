import FourManifoldQuotient.EtaleQuotientGluing.NeckTubeModel

open scoped Manifold ContDiff Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient

def Parameters.IsSmall (k : Parameters) (a : ℝ) : Prop :=
  0 < k.cutoffRadius ∧ k.cutoffRadius < a ∧ 0 < k.neckLength ∧ Real.exp (tubeRadialLength - k.neckLength) < a * k.cutoffRadius ^ 4

def rulingCoordinate (u : ComplexTwoSpace) : ℂ := (1 - u.1 * u.2)⁻¹

namespace Parameters
variable (k : Parameters)
def tubeShear (x f : ℂ) : ℂ := (4 * f + k.cutoffNearOne f * x * (1 + f)) / (4 - k.cutoffNearOne f * x * (1 + f))
def shiftedCoordNearOne (w : ℂ) : ℂ := w + k.cutoffNearOne w * (w - 1) ^ 2 / (3 - w)
def horizontalShear (z w : ℂ) : ℂ := k.shiftedCoordNearOne w - k.cutoffNearOne w * z / 2
def mobiusNumeratorCoeff (w : ℂ) : ℂ := 2 * k.shiftedCoordNearOne w / cutoffOneSub (k.shiftedCoordNearOne w)
def mobiusDenominatorCoeff (w : ℂ) : ℂ := (1 - k.cutoffNearOne w) / 2 - k.cutoffNearOne w * k.shiftedCoordNearOne w / (1 - k.shiftedCoordNearOne w)
def scaledFirstCoord (p : ComplexTwoSpace) : ℂ := p.1 * (k.gluingParam * k.interpolatedNorm p.2 / k.cutoffRadius : ℝ)
def mobiusFirstCoord (p : ComplexTwoSpace) : ℂ := k.scaledFirstCoord p * k.mobiusNumeratorCoeff p.2 / (1 - k.scaledFirstCoord p * k.mobiusDenominatorCoeff p.2)
end Parameters

structure BasicCutoffProperties : Prop where
  eventually_isSmall : ∀ a : ℝ, 0 < a → ∀ᶠ k in smallRadiusThenLargeLength, k.IsSmall a
  contDiff_smoothCutoff : ContDiff ℝ ∞ smoothCutoff
  smoothCutoff_mem_unitInterval : ∀ t, 0 ≤ smoothCutoff t ∧ smoothCutoff t ≤ 1
  smoothCutoff_eq_one : ∀ t, t ≤ 1 → smoothCutoff t = 1
  smoothCutoff_eq_zero : ∀ t, 2 ≤ t → smoothCutoff t = 0
  periodSqrt_sq : ∀ k : Parameters, 0 < k.cutoffRadius → k.periodSqrt ^ 2 = k.period
  contDiff_cutoffNearOne : ∀ k : Parameters, ContDiff ℝ ∞ k.cutoffNearOne
  cutoffNearOne_eq_one : ∀ (k : Parameters) w, 0 < k.cutoffRadius → ‖w - 1‖ ≤ k.cutoffRadius → k.cutoffNearOne w = 1
  cutoffNearOne_eq_zero : ∀ (k : Parameters) w, 0 < k.cutoffRadius → 3 / 2 * k.cutoffRadius ≤ ‖w - 1‖ → k.cutoffNearOne w = 0
  exists_abs_cutoffNearOne_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ (k : Parameters), 0 < k.cutoffRadius → ∀ w w', |k.cutoffNearOne w - k.cutoffNearOne w'| ≤ C / k.cutoffRadius * ‖w - w'‖
  continuous_interpolatedNorm : ∀ k : Parameters, 0 < k.cutoffRadius → k.cutoffRadius < 1 / 4 → Continuous k.interpolatedNorm
  contDiffAt_interpolatedNorm : ∀ (k : Parameters) w, 0 < k.cutoffRadius → k.cutoffRadius < 1 / 4 → w ≠ 1 → ContDiffAt ℝ ∞ k.interpolatedNorm w
  interpolatedNorm_pos : ∀ (k : Parameters) w, 0 < k.cutoffRadius → k.cutoffRadius < 1 / 4 → w ≠ 1 → 0 < k.interpolatedNorm w
  interpolatedNorm_le : ∀ (k : Parameters) w, 0 < k.cutoffRadius → k.cutoffRadius < 1 / 4 → k.interpolatedNorm w ≤ 2 * k.cutoffRadius ∧ k.interpolatedNorm w ≤ 2 * ‖w - 1‖
  half_cutoffRadius_le_interpolatedNorm : ∀ (k : Parameters) w, 0 < k.cutoffRadius → k.cutoffRadius < 1 / 4 → k.cutoffRadius ≤ ‖w - 1‖ → k.cutoffRadius / 2 ≤ k.interpolatedNorm w
  contDiffAt_cutoffOneSub_of_ne_zero : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ cutoffOneSub w
  cutoffOneSub_ne_zero : ∀ w, w ≠ 0 → w ≠ 1 → cutoffOneSub w ≠ 0
  cutoffOneSub_eq_one_sub : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → cutoffOneSub w = 1 - w
  cutoffOneSub_eq_one_of_norm_le : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 / 4 → cutoffOneSub w = 1
  cutoffOneSub_eq_neg_of_le_norm : ∀ w : ℂ, 4 ≤ ‖w‖ → cutoffOneSub w = -w
  norm_cutoffOneSub_bounds : ∀ w : ℂ, w ≠ 0 → 1 / 2 ≤ ‖w - 1‖ → ‖w‖ ≤ 4 * ‖cutoffOneSub w‖ ∧ ‖cutoffOneSub w‖ ≤ 1 + ‖w‖

structure GenericLocusSymmetries : Prop where
  mapsTo_genericLocus : MapsTo deckInvolution genericLocus genericLocus ∧ MapsTo inversionSymmetry genericLocus genericLocus ∧ MapsTo negationSymmetry genericLocus genericLocus
  involutive : ∀ u ∈ genericLocus, deckInvolution (deckInvolution u) = u ∧ inversionSymmetry (inversionSymmetry u) = u ∧ negationSymmetry (negationSymmetry u) = u
  symmetries_commute : ∀ u ∈ genericLocus, deckInvolution (inversionSymmetry u) = inversionSymmetry (deckInvolution u) ∧ deckInvolution (negationSymmetry u) = negationSymmetry (deckInvolution u) ∧
    negationSymmetry (inversionSymmetry u) = deckInvolution (inversionSymmetry (negationSymmetry u))
  isSmoothLocalDiffeomorphAt : ∀ u ∈ genericLocus, IsSmoothLocalDiffeomorphAt deckInvolution u ∧ IsSmoothLocalDiffeomorphAt inversionSymmetry u ∧ IsSmoothLocalDiffeomorphAt negationSymmetry u
  secondFibration_ne_zero_and_invariant : ∀ u ∈ genericLocus, secondFibration u ≠ 0 ∧ secondFibration (deckInvolution u) = secondFibration u ∧ secondFibration (inversionSymmetry u) = secondFibration u ∧ secondFibration (negationSymmetry u) = (secondFibration u)⁻¹
  isOpen_genericLocus : IsOpen genericLocus
  isSmoothLocalDiffeomorphAt_negSnd : ∀ p, IsSmoothLocalDiffeomorphAt negSnd p

def ContractiveShearHasSmoothInverse : Prop := ∀ (G : ℂ → ℂ → ℂ) (r : ℝ),
  (∀ z w, ‖z‖ < r → ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => G p.1 p.2) (z, w)) →
  (∀ z, ‖z‖ < r → ∀ w w', ‖(G z w - w) - (G z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖) →
  ∃ g : ComplexTwoSpace → ℂ, ∀ z w, ‖z‖ < r →
    g (z, G z w) = w ∧ G z (g (z, w)) = w ∧ ContDiffAt ℝ ∞ g (z, w)

def Parameters.IsShearInverse (k : Parameters) (G : ℂ → ℂ → ℂ) (g : ComplexTwoSpace → ℂ) : Prop := ∀ z w, ‖z‖ < k.cutoffRadius ^ 2 →
  g (z, G z w) = w ∧ G z (g (z, w)) = w ∧ ContDiffAt ℝ ∞ g (z, w) ∧
    ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => G p.1 p.2) (z, w)

def VerticalShearEstimates : Prop := ∀ᶠ k in smallRadiusThenLargeLength, (∃ g, k.IsShearInverse k.tubeShear g) ∧
  ∀ x f, ‖x‖ < k.cutoffRadius ^ 2 → ‖k.tubeShear x f - f‖ ≤ 2 * ‖x‖ ∧ (4 : ℂ) - (k.cutoffNearOne f : ℂ) * x * (1 + f) ≠ 0 ∧
    (f ≠ 0 → 4 * f + (k.cutoffNearOne f : ℂ) * x * (1 + f) ≠ 0)

def VerticalTubeLocation : Prop := ∀ a : ℝ, 0 < a → ∀ᶠ k in smallRadiusThenLargeLength, ∀ p ∈ TubeFace.chartDomain .vertical,
  k.verticalTube p ∈ genericLocus ∧ ‖(k.verticalTube p).1‖ < a * k.cutoffRadius ^ 2 ∧ rulingCoordinate (k.verticalTube p) = k.tubeShear (k.verticalTube p).1 p.2 ∧
    ‖rulingCoordinate (deckInvolution (k.verticalTube p)) - 1‖ < a * k.cutoffRadius

def VerticalTubeInjectiveLocalDiffeomorph : Prop := ∀ᶠ k in smallRadiusThenLargeLength,
  InjOn k.verticalTube (TubeFace.chartDomain .vertical) ∧ ∀ p ∈ TubeFace.chartDomain .vertical, IsSmoothLocalDiffeomorphAt k.verticalTube p

def Parameters.TubeChartsMeetAtCorners (k : Parameters) (D D' : TubeFace) : Prop := ∀ p ∈ D.chartDomain, ∀ p' ∈ D'.chartDomain,
  (k.tubeChart D p = k.tubeChart D' p' ↔ k.DirectedCorner D D' p p')

def EventuallyVerticalTubeCorners : Prop := ∀ᶠ k in smallRadiusThenLargeLength, k.TubeChartsMeetAtCorners .vertical .verticalDeck ∧ k.TubeChartsMeetAtCorners .verticalInv .verticalInvDeck ∧
  k.TubeChartsMeetAtCorners .vertical .verticalInv ∧ k.TubeChartsMeetAtCorners .vertical .verticalInvDeck ∧ k.TubeChartsMeetAtCorners .verticalDeck .verticalInv ∧ k.TubeChartsMeetAtCorners .verticalDeck .verticalInvDeck

def IsClosedInGenericLocus (S : Set ComplexTwoSpace) : Prop := ∀ u ∈ genericLocus, u ∉ S → ∀ᶠ v in 𝓝 u, v ∉ S

def EventuallyVerticalTubeImageClosed : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ m, m < tubeRadialLength →
  IsClosedInGenericLocus (k.verticalTube '' {p | p ∈ TubeFace.chartDomain .vertical ∧ ‖p.1‖ ≤ Real.exp m})

def VerticalTubesCoverZeroEnd : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ t, t < tubeRadialLength → ∃ η > 0, ∀ u ∈ genericLocus, ‖u.1‖ < η →
  ∃ p ∈ TubeFace.chartDomain .vertical, ‖p.1‖ < Real.exp t ∧ (k.verticalTube p = u ∨ deckInvolution (k.verticalTube p) = u)

end FourManifoldQuotient
