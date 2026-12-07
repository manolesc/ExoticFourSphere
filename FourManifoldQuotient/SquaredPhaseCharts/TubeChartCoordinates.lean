import FourManifoldQuotient.SquaredPhaseCharts.NarrowCutoff
import FourManifoldQuotient.EtaleQuotientGluing.GluedClosedManifold

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace TubeChartCoordinates

def horizontalCoord (u : ComplexTwoSpace) : ℂ := u.2 - 1
def horizontalDeckCoord (u : ComplexTwoSpace) : ℂ := horizontalCoord (deckInvolution u)
def horizontalNegCoord (u : ComplexTwoSpace) : ℂ := horizontalCoord (negationSymmetry u)
def horizontalNegDeckCoord (u : ComplexTwoSpace) : ℂ := horizontalCoord (negationSymmetry (deckInvolution u))
def shiftedCutoff (ρ : ℝ) : ℝ := smoothCutoff (ρ - 1)
def sqUnitOfIm (s : ℝ) : ℂ := ((Real.sqrt (1 - s ^ 2) : ℝ) + s * I) ^ 2
def complexLogNorm (κ : ComplexTwoSpace) : ℂ := (logNorm κ.1 : ℝ) + (logNorm κ.2 : ℝ) * I

open Classical in
def tubeChartInv (k : Parameters) (D : TubeFace) (u : ComplexTwoSpace) : ComplexTwoSpace :=
  if h : ∃ p ∈ D.chartDomain, k.tubeChart D p = u then h.choose else 0
def cappedLogRadius (k : Parameters) (D : TubeFace) (u : ComplexTwoSpace) : ℝ := k.truncatedLogRadius D 5 u
def interpolatedCoord (k : Parameters) (u : ComplexTwoSpace) : ℂ :=
  u.1 + (Cutoff.narrowCutoff (cappedLogRadius k .horizontal u) : ℝ) * ((tubeChartInv k .horizontal u).2 - u.1) +
    (Cutoff.narrowCutoff (cappedLogRadius k .horizontalDeck u) : ℝ) * ((tubeChartInv k .horizontalDeck u).2 - u.1) +
    (Cutoff.narrowCutoff (cappedLogRadius k .horizontalNeg u) : ℝ) * ((tubeChartInv k .horizontalNeg u).2 - u.1) +
    (Cutoff.narrowCutoff (cappedLogRadius k .horizontalNegDeck u) : ℝ) * ((tubeChartInv k .horizontalNegDeck u).2 - u.1)
def horizontalCutoffProd (k : Parameters) (u : ComplexTwoSpace) : ℝ := shiftedCutoff (cappedLogRadius k .horizontal u) * shiftedCutoff (cappedLogRadius k .horizontalDeck u)
def horizontalNegCutoffProd (k : Parameters) (u : ComplexTwoSpace) : ℝ := shiftedCutoff (cappedLogRadius k .horizontalNeg u) * shiftedCutoff (cappedLogRadius k .horizontalNegDeck u)
def horizontalLinearTerm (k : Parameters) (u : ComplexTwoSpace) : ℝ :=
  -((1 - Cutoff.narrowCutoff (cappedLogRadius k .horizontal u)) * (horizontalCoord u).im + (1 - Cutoff.narrowCutoff (cappedLogRadius k .horizontalDeck u)) * (horizontalDeckCoord u).im)
def horizontalNegLinearTerm (k : Parameters) (u : ComplexTwoSpace) : ℝ :=
  -((1 - Cutoff.narrowCutoff (cappedLogRadius k .horizontalNeg u)) * (horizontalNegCoord u).im + (1 - Cutoff.narrowCutoff (cappedLogRadius k .horizontalNegDeck u)) * (horizontalNegDeckCoord u).im)
def squaredPhaseGeneric (k : Parameters) (u : ComplexTwoSpace) : ℂ :=
  if horizontalCutoffProd k u ≠ 0 then sqUnitOfIm ((1 - horizontalCutoffProd k u) * (unitVector (interpolatedCoord k u)).im + horizontalCutoffProd k u * horizontalLinearTerm k u)
  else if horizontalNegCutoffProd k u ≠ 0 then sqUnitOfIm ((1 - horizontalNegCutoffProd k u) * (unitVector (-interpolatedCoord k u)).im + horizontalNegCutoffProd k u * horizontalNegLinearTerm k u)
  else unitVector (interpolatedCoord k u) ^ 2

def squaredPhaseOnPiece (k : Parameters) (P : ℂ → ℂ) : GluingPiece → ComplexTwoSpace → ℂ
  | .middle, u => squaredPhaseGeneric k u
  | .firstEnd, κ => (unitVector κ.1 / unitVector κ.2) ^ 2
  | .secondEnd, κ => (unitVector κ.2 / unitVector κ.1) ^ 2 * P (complexLogNorm κ)

end TubeChartCoordinates

structure ModelWithBranchedCover (k : Parameters) (t : TwistData k) (X Sg : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg] where
  gluedManifold : GluedClosedManifold k t X
  branchedCover : BranchedDoubleCover (𝓡 4) X Sg
  deckInvolution_eq : branchedCover.deckInvolution = gluedManifold.tubularInvolution.involution
  coverTube_eq : branchedCover.coverTube = gluedManifold.tubularInvolution.tube

end FourManifoldQuotient
