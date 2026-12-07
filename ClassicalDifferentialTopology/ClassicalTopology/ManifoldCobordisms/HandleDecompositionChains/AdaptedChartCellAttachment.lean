import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DescendingCellShrinking
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.RelativeHomologyHomotopyInvariance
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CellAttachmentCompactPreimage
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CellAttachmentDeformationRetraction
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CylinderProjectionHomology

noncomputable section

open Set Function Filter Topology Metric CategoryTheory
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

namespace GradientSlabData

namespace AdaptedChart

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {S : GradientSlabData I M} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam)
  (hlam : lam = negativeIndex (secondDeriv I S.heightFunction p)) {ε : ℝ} (hε : 0 < ε)
  (hball : {y : Fin (Module.finrank ℝ E) → ℝ | sumSq y ≤ 2 * ε} ⊆ Ψ.chart.target)

def cellAttachment : ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.ClosedCellAttachment ↥(sublevelSet S.heightFunction (S.heightFunction p - ε) ∪ (Ψ.toCriticalPassageData hlam hε hball).descendingCellSet)
    (Subtype.val ⁻¹' sublevelSet S.heightFunction (S.heightFunction p - ε)) (Subtype.val ⁻¹' (Ψ.toCriticalPassageData hlam hε hball).descendingCellSet) lam :=
  (CWComplex.cellAttachmentOfUnion (isClosed_le S.contMDiff_heightFunction.continuous continuous_const) (Ψ.toCriticalPassageData hlam hε hball).isClosed_descendingCell
    (Ψ.toCriticalPassageData hlam hε hball).descendingCellHomeomorphClosedBall (Ψ.toCriticalPassageData hlam hε hball).mem_sublevelSet_iff_norm_eq_one).toHomotopyTheory

omit [SigmaCompactSpace M] in
@[simp] lemma cellAttachment_characteristicMap_coe (u : disk lam) :
    (((Ψ.cellAttachment hlam hε hball).characteristicMap u : ↥(sublevelSet S.heightFunction (S.heightFunction p - ε) ∪ (Ψ.toCriticalPassageData hlam hε hball).descendingCellSet)) : M) =
      (Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords u.1 := rfl

variable {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε)

omit [SigmaCompactSpace M] in
lemma descendingDiscPairMap_mapsTo_sublevelSet :
    MapsTo (Ψ.descendingDiscPairMap hlam hε hball A ha haε (S.heightFunction p + ε) (by linarith)) (diskBoundary lam)
      (Subtype.val ⁻¹' sublevelSet S.heightFunction (S.heightFunction p - ε)) := fun u hu => by
  show S.heightFunction (Ψ.descendingDisc hlam hε hball a u.1) ≤ S.heightFunction p - ε
  rw [Ψ.heightFunction_descendingDisc_of_norm_eq_one hlam hε hball A hu]; exact haε.le

end AdaptedChart

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
