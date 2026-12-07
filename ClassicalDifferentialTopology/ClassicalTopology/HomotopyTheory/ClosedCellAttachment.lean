import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SingleCellAttachment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Equiv

open Set Metric Topology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

universe u

structure ClosedCellAttachment (Z : Type u) [TopologicalSpace Z] (A e : Set Z) (n : ℕ) : Type u where
  isClosed_left : IsClosed A
  isClosed_cell : IsClosed e
  union_eq : A ∪ e = univ
  cellHomeomorph : e ≃ₜ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  mem_left_iff : ∀ x : e, (x : Z) ∈ A ↔ (cellHomeomorph x : EuclideanSpace ℝ (Fin n)) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1

namespace ClosedCellAttachment

variable {Z : Type u} [TopologicalSpace Z] {A e : Set Z} {n : ℕ} (h : ClosedCellAttachment Z A e n)

def attachingMap : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, A) where
  toFun s := ⟨(h.cellHomeomorph.symm ⟨s, sphere_subset_closedBall s.2⟩ : Z),
    (h.mem_left_iff _).mpr (by rw [Homeomorph.apply_symm_apply]; exact s.2)⟩
  continuous_toFun := by fun_prop

@[simp] lemma attachingMap_coe_sphere (s : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (h.attachingMap s : Z) = (h.cellHomeomorph.symm ⟨s, sphere_subset_closedBall s.2⟩ : Z) := rfl

end ClosedCellAttachment

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
