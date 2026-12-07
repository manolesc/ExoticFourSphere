import FourManifoldQuotient.EtaleQuotientGluing.TubeFaces

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace CellChartSectors

theorem cellChart_sectors_zero (l : ℤ) (p p' : ComplexTwoSpace) : (sectors l 0).cellChart p p' =
    polarPoint (momentSectorLinear (logNorm p.1) (logNorm p'.1)) (unitVector (-localCoordAtOne p.2) / unitVector p.1) (unitVector (-localCoordAtOne p.2)) := rfl
theorem cellChart_sectors_one (l : ℤ) (p p' : ComplexTwoSpace) : (sectors l 1).cellChart p p' =
    polarPoint (momentSectorAntidiagonal (logNorm p.1) (logNorm p'.1)) (unitVector p.1 * unitVector p'.1)⁻¹ (unitVector p.1 ^ 2 * unitVector p'.1)⁻¹ := rfl
theorem cellChart_sectors_two (l : ℤ) (p p' : ComplexTwoSpace) : (sectors l 2).cellChart p p' =
    polarPoint (momentSectorShear (logNorm p.1) (logNorm p'.1)) (unitVector p.1 * unitVector p'.1)⁻¹ (-(unitVector p'.1)⁻¹) := rfl
theorem cellChart_sectors_three (l : ℤ) (p p' : ComplexTwoSpace) : (sectors l 3).cellChart p p' =
    polarPoint (momentSectorLinear (logNorm p.1) (logNorm p'.1))
      (unitVector (-localCoordAtOne p.2) / unitVector p.1 * exp (π * ((2 * l + 1) * symmetricTransition (logNorm p.1) : ℝ) * I)) (unitVector (-localCoordAtOne p.2)) := rfl
theorem cellChart_sectors_four (l : ℤ) (p p' : ComplexTwoSpace) : (sectors l 4).cellChart p p' =
    polarPoint (momentSectorAntidiagonal (logNorm p.1) (logNorm p'.1)) (-(unitVector p.1 * unitVector p'.1)) (unitVector p.1 ^ 2 * unitVector p'.1) := rfl
theorem cellChart_sectors_five (l : ℤ) (p p' : ComplexTwoSpace) : (sectors l 5).cellChart p p' =
    polarPoint (momentSectorShear (logNorm p.1) (logNorm p'.1))
      (unitVector p.1 * unitVector p'.1 * exp (π * ((2 * l + 1) * symmetricTransition (-logNorm p.1) : ℝ) * I)) (unitVector p'.1) := rfl

end CellChartSectors
end FourManifoldQuotient
