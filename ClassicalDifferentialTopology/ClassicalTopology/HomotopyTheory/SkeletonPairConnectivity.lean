import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToCellularMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyGroup

open scoped unitInterval Topology
open Set Topology

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex ContinuousMap

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  [RelCWComplex.Finite (univ : Set Y)]

def Cube.coordinateEmbeddingFin (n : ℕ) : C(I^(Fin n), Fin n → ℝ) := ⟨fun y i => (y i : ℝ), by fun_prop⟩

lemma Cube.coordinateEmbeddingFin_injective (n : ℕ) : Function.Injective (Cube.coordinateEmbeddingFin n) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

theorem relativeHomotopyGroup_skeleton_succ_eq_const (m k : ℕ) (hk : k + 1 ≤ m)
    (a : ↥(skeletonLT (univ : Set Y) ((m + 2 : ℕ) : ℕ∞) : Set Y))
    (ha : (a : Y) ∈ (skeletonLT (univ : Set Y) ((m + 1 : ℕ) : ℕ∞) : Set Y))
    (b : RelativeHomotopyGroup k (↥(skeletonLT (univ : Set Y) ((m + 2 : ℕ) : ℕ∞) : Set Y))
      (Subtype.val ⁻¹' (skeletonLT (univ : Set Y) ((m + 1 : ℕ) : ℕ∞) : Set Y)) a ha) :
    b = ⟦GenLoop.const⟧ := by
  have h12 : (skeletonLT (univ : Set Y) ((m + 1 : ℕ) : ℕ∞) : Set Y) ⊆
      (skeletonLT (univ : Set Y) ((m + 2 : ℕ) : ℕ∞) : Set Y) :=
    skeletonLT_mono (by exact_mod_cast Nat.le_succ (m + 1))
  obtain ⟨f, rfl⟩ := RelativeHomotopyGroup.mk_surjective b
  let φ : C(I^(Fin (k + 1)), Y) := ⟨fun y => (f y : Y), continuous_subtype_val.comp f.1.continuous⟩
  have hφ₂ : ∀ y, φ y ∈ (skeletonLT (univ : Set Y) ((m + 2 : ℕ) : ℕ∞) : Set Y) := fun y => (f y).2
  have hφb : ∀ y ∈ Cube.boundary (Fin (k + 1)),
      φ y ∈ (skeletonLT (univ : Set Y) ((m + 1 : ℕ) : ℕ∞) : Set Y) := fun y hy =>
    RelativeGenLoop.apply_mem_of_mem_boundary
      (A := Subtype.val ⁻¹' (skeletonLT (univ : Set Y) ((m + 1 : ℕ) : ℕ∞) : Set Y)) (x := a) ha f hy
  obtain ⟨φ', H, hφ', hH⟩ := exists_homotopyRel_into_skeletonLT_of_mem_skeletonLT (Cube.coordinateEmbeddingFin (k + 1))
    (Cube.coordinateEmbeddingFin_injective _) φ (m + 1) (by omega) (m + 2) (by omega) (fun y => by exact_mod_cast hφ₂ y)
  let g : C(I^(Fin (k + 1)), ↥(skeletonLT (univ : Set Y) ((m + 2 : ℕ) : ℕ∞) : Set Y)) :=
    ⟨fun y => ⟨φ' y, h12 (by exact_mod_cast hφ' y)⟩, by exact (φ'.continuous.subtype_mk _)⟩
  have hg : ∀ y, g y ∈ Subtype.val ⁻¹' (skeletonLT (univ : Set Y) ((m + 1 : ℕ) : ℕ∞) : Set Y) :=
    fun y => by exact_mod_cast hφ' y
  have Hm : (f : C(I^(Fin (k + 1)), _)).HomotopyRel g (Cube.boundary (Fin (k + 1))) :=
    { toFun := fun p => ⟨H p, hH p⟩
      continuous_toFun := H.continuous.subtype_mk hH
      map_zero_left := fun y => Subtype.ext (H.apply_zero y)
      map_one_left := fun y => Subtype.ext (H.apply_one y)
      prop' := fun t y hy => Subtype.ext (H.prop' t y (by exact_mod_cast hφb y hy)) }
  exact RelativeHomotopyGroup.mk_eq_of_homotopicRel_of_forall_mem f g hg ⟨Hm⟩

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
