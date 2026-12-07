import FourManifoldQuotient.EtaleQuotientGluing.GluingPieces

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient

def TubeFace.neighbors : TubeFace → Fin 3 → TubeFace
  | .vertical => ![.horizontalNegDeck, .horizontalDeck, .verticalDeck] | .verticalDeck => ![.horizontalNeg, .horizontal, .vertical]
  | .verticalInv => ![.horizontalNegDeck, .horizontal, .verticalInvDeck] | .verticalInvDeck => ![.horizontalNeg, .horizontalDeck, .verticalInv]
  | .horizontal => ![.verticalDeck, .verticalInv, .horizontalDeck] | .horizontalDeck => ![.vertical, .verticalInvDeck, .horizontal]
  | .horizontalNeg => ![.verticalDeck, .verticalInvDeck, .horizontalNegDeck] | .horizontalNegDeck => ![.vertical, .verticalInv, .horizontalNeg]

def TubeFace.isVertical : TubeFace → Bool
  | .vertical | .verticalDeck | .verticalInv | .verticalInvDeck => true
  | _ => false

def Parameters.neighbourRadialCoord (k : Parameters) (D : TubeFace) (j : Fin 3) (w : ℂ) : ℝ :=
  if D.isVertical then ![logNorm (transitionAtZero w) + 2 * k.neckLength, logNorm (transitionAtInfinity w) + 2 * k.neckLength, logNorm (localCoordAtOne w) / 2 + k.neckLength] j
  else ![logNorm w - Real.log k.periodSqrt, -logNorm w - Real.log k.periodSqrt,
    logNorm (localCoordAtOne (D.thirdPuncture * w)) + 2 * k.neckLength + Real.log k.cutoffRadius] j

def TubeFace.cellCoordSize : TubeFace → Fin 3 → ℝ → ℝ → ℝ
  | .vertical => ![fun ρ r => ‖momentSectorAntidiagonal ρ r‖, fun _ _ => 31, fun ρ r => ‖momentSectorLinear ρ r‖]
  | .verticalDeck => ![fun ρ r => ‖momentSectorAntidiagonal ρ r‖, fun _ _ => 31, fun ρ r => ‖momentSectorLinear r ρ‖]
  | .verticalInv => ![fun _ _ => 31, fun ρ r => ‖momentSectorShear ρ r‖, fun ρ r => ‖momentSectorLinear ρ r‖]
  | .verticalInvDeck => ![fun ρ r => ‖momentSectorShear ρ r‖, fun _ _ => 31, fun ρ r => ‖momentSectorLinear r ρ‖]
  | .horizontal => ![fun _ _ => 31, fun ρ r => ‖momentSectorShear r ρ‖, fun _ _ => 31]
  | .horizontalDeck => ![fun _ _ => 31, fun _ _ => 31, fun _ _ => 31]
  | .horizontalNeg => ![fun ρ r => ‖momentSectorAntidiagonal r ρ‖, fun ρ r => ‖momentSectorShear r ρ‖, fun _ _ => 31]
  | .horizontalNegDeck => ![fun ρ r => ‖momentSectorAntidiagonal r ρ‖, fun _ _ => 31, fun _ _ => 31]

def Parameters.tubeStrip (k : Parameters) (D : TubeFace) (m : ℝ) : Set ComplexTwoSpace :=
  {p ∈ D.chartDomain | -1 < logNorm p.1 ∧ logNorm p.1 < m ∧
    ∀ j, -1 < k.neighbourRadialCoord D j p.2 ∧ 30 < D.cellCoordSize j (logNorm p.1) (k.neighbourRadialCoord D j p.2)}

end FourManifoldQuotient
