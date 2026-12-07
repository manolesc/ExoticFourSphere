import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.FaceSystemHomotopyExtension
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubicalGridFaces

open scoped unitInterval Topology
open Set

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open CubicalGrid

def gridFaceSystem (N M : ℕ) [NeZero M] : FaceSystem (I^(Fin N)) where
  Face := CubicalGrid.Face N M
  carrier W := W.carrier
  dim W := W.dim
  boundary W := W.boundary
  dimBound := N
  dim_le_dimBound W := W.dim_le
  isClosed_carrier W := W.isClosed_carrier
  boundary_subset_carrier W := W.boundary_subset_carrier
  isClosed_boundary W := W.isClosed_boundary
  homotopyExtensionRetraction W := (Cube.homotopyExtensionRetraction (Fin W.dim)).transferHomeomorph W.chart.symm fun c => by
    rw [← Face.chart_mem_boundary_iff W (W.chart.symm c), Homeomorph.apply_symm_apply]; rfl
  exists_mem_carrier q := by obtain ⟨W, -, h⟩ := Face.exists_dim_eq_and_mem_carrier (N := N) (M := M) q; exact ⟨W, h⟩
  carrier_injective _ _ h := Face.eq_of_carrier_eq h
  dim_le_of_carrier_subset _ _ h := Face.dim_le_of_carrier_subset h
  carrier_subset_boundary_of_ne _ _ h hne := Face.carrier_subset_boundary_of_carrier_subset_of_ne h hne
  carrier_subset_of_mem_interior _ _ _ hy hyb hy' := Face.carrier_subset_of_mem_of_not_mem_boundary hy hyb hy'
  exists_dim_lt_of_mem_boundary W q hq := by
    obtain ⟨W', h1, -, h3⟩ := Face.exists_dim_lt_of_mem_boundary hq; exact ⟨W', h1, h3⟩

@[simp] lemma gridFaceSystem_carrier (N M : ℕ) [NeZero M] (W : CubicalGrid.Face N M) :
    (gridFaceSystem N M).carrier W = W.carrier := rfl

lemma gridFaceSystem_support (N M : ℕ) [NeZero M] (𝓢 : Set (CubicalGrid.Face N M)) :
    (gridFaceSystem N M).support 𝓢 = ⋃ W ∈ 𝓢, W.carrier := rfl

theorem exists_grid_homotopy_extension {N M : ℕ} [NeZero M] (𝓢 : Set (CubicalGrid.Face N M))
    (h𝓢 : ∀ W ∈ 𝓢, ∀ W' : CubicalGrid.Face N M, W'.carrier ⊆ W.carrier → W' ∈ 𝓢)
    {X : Type*} [TopologicalSpace X] (f : C(I^(Fin N), X)) (h : I × (I^(Fin N)) → X)
    (hh : ContinuousOn h {z | z.2 ∈ ⋃ W ∈ 𝓢, W.carrier})
    (h0 : ∀ y ∈ ⋃ W ∈ 𝓢, W.carrier, h (0, y) = f y) :
    ∃ H : C(I × (I^(Fin N)), X), (∀ y, H (0, y) = f y) ∧
      (∀ t, ∀ y ∈ ⋃ W ∈ 𝓢, W.carrier, H (t, y) = h (t, y)) ∧
      ∀ (W : CubicalGrid.Face N M) (t : I) (y : I^(Fin N)), y ∈ W.carrier →
        H (t, y) ∈ f '' W.carrier ∪ h '' {z | z.2 ∈ W.carrier ∩ ⋃ W' ∈ 𝓢, W'.carrier} :=
  (gridFaceSystem N M).exists_homotopy_extension_of_isSubcomplex (𝓢 := 𝓢) h𝓢 f h hh h0

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
