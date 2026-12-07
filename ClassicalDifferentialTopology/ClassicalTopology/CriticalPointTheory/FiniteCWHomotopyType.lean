import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.SublevelSetCellCount
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ClosedCellAttachmentHomotopyType

open scoped Topology Manifold ContDiff
open Set Function

noncomputable section

universe u w

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

namespace CWComplex

def CellAttachingData.toHomotopyTheory {Z : Type u} [TopologicalSpace Z] {A e : Set Z} {n : ℕ}
    (h : CellAttachingData Z A e n) : ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.ClosedCellAttachment Z A e n where
  isClosed_left := h.isClosed_base
  isClosed_cell := h.isClosed_cell
  union_eq := h.base_union_cell_eq_univ
  cellHomeomorph := h.cellHomeomorph
  mem_left_iff := h.mem_base_iff_mem_sphere

theorem cellAttachmentAddsCWCell : CellAttachmentAddsCWCell.{u, w} :=
  fun h _ _ _ _ _ f =>
    ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.exists_homotopyEquiv_finite_cwComplex_card_cell_succ h.toHomotopyTheory f

end CWComplex

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

theorem exists_nondegenerate_finiteCW_homotopyEquiv :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasNondegenerateCriticalPoints I f ∧ HasNondegenerateCriticalPoints.InjOnCriticalPoints I f ∧
      ∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : Topology.CWComplex (univ : Set K))
        (_ : Topology.RelCWComplex.Finite (univ : Set K)),
        Nonempty (ContinuousMap.HomotopyEquiv M K) ∧
          ∀ m : ℕ, Nat.card (Topology.RelCWComplex.cell (univ : Set K) m)
            = {p | IsCriticalPoint I f p ∧ negativeIndex (secondDeriv I f p) = m}.ncard :=
  exists_nondegenerate_finiteCW_homotopyEquiv_of_cellAttachment I CWComplex.cellAttachmentAddsCWCell.{u, u}

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

end
