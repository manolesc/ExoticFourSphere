import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ExcisionComparisonSurjective

noncomputable section

open Set Topology
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ExcisionComparison

section

variable {i' : ℕ}

def insertPenultimateCoord (i' : ℕ) : C(I × I^(Fin (i' + 1)), I^(Fin (i' + 2))) where
  toFun z := Cube.snoc (Cube.snoc (Cube.init z.2) z.1) (z.2 (Fin.last i'))
  continuous_toFun :=
    Cube.continuous_snoc.comp ((Cube.continuous_snoc.comp
      ((Cube.continuous_init.comp continuous_snd).prodMk continuous_fst)).prodMk
        ((continuous_apply (Fin.last i')).comp continuous_snd))

lemma insertPenultimateCoord_apply (s : I) (y : I^(Fin (i' + 1))) :
    insertPenultimateCoord i' (s, y) = Cube.snoc (Cube.snoc (Cube.init y) s) (y (Fin.last i')) := rfl

@[simp] lemma insertPenultimateCoord_apply_castSucc_last (s : I) (y : I^(Fin (i' + 1))) :
    insertPenultimateCoord i' (s, y) (Fin.last i').castSucc = s := by
  rw [insertPenultimateCoord_apply, Cube.snoc_castSucc, Cube.snoc_last]

@[simp] lemma insertPenultimateCoord_apply_last (s : I) (y : I^(Fin (i' + 1))) :
    insertPenultimateCoord i' (s, y) (Fin.last (i' + 1)) = y (Fin.last i') := by
  rw [insertPenultimateCoord_apply, Cube.snoc_last]

@[simp] lemma init_insertPenultimateCoord (s : I) (y : I^(Fin (i' + 1))) :
    Cube.init (insertPenultimateCoord i' (s, y)) = Cube.snoc (Cube.init y) s := by
  rw [insertPenultimateCoord_apply, Cube.init_snoc]

def homotopyOfPenultimateCoord {X : Type*} [TopologicalSpace X] (Φ : C(I × I^(Fin (i' + 1)), X)) :
    C(I^(Fin (i' + 2)), X) where
  toFun w := Φ (Cube.init w (Fin.last i'), Cube.snoc (Cube.init (Cube.init w)) (w (Fin.last (i' + 1))))
  continuous_toFun :=
    Φ.continuous.comp (((continuous_apply (Fin.last i')).comp Cube.continuous_init).prodMk
      (Cube.continuous_snoc.comp ((Cube.continuous_init.comp Cube.continuous_init).prodMk
        (continuous_apply (Fin.last (i' + 1))))))

lemma homotopyOfPenultimateCoord_apply {X : Type*} [TopologicalSpace X] (Φ : C(I × I^(Fin (i' + 1)), X))
    (w : I^(Fin (i' + 2))) :
    homotopyOfPenultimateCoord Φ w =
      Φ (Cube.init w (Fin.last i'), Cube.snoc (Cube.init (Cube.init w)) (w (Fin.last (i' + 1)))) := rfl

@[simp] lemma homotopyOfPenultimateCoord_insertPenultimateCoord {X : Type*} [TopologicalSpace X] (Φ : C(I × I^(Fin (i' + 1)), X))
    (s : I) (y : I^(Fin (i' + 1))) : homotopyOfPenultimateCoord Φ (insertPenultimateCoord i' (s, y)) = Φ (s, y) := by
  rw [homotopyOfPenultimateCoord_apply, init_insertPenultimateCoord, Cube.snoc_last, Cube.init_snoc, insertPenultimateCoord_apply_last, Cube.snoc_init_self]

lemma insertPenultimateCoord_mem_cubeSidesAndTop_of_last_eq_one (s : I) {y : I^(Fin (i' + 1))} (hy : y (Fin.last i') = 1) :
    insertPenultimateCoord i' (s, y) ∈ CellLocalExcision.cubeSidesAndTop (i' + 1) :=
  Or.inl (by simpa using hy)

lemma insertPenultimateCoord_mem_cubeSidesAndTop_of_init_mem (s : I) {y : I^(Fin (i' + 1))}
    (hy : Cube.init y ∈ Cube.boundary (Fin i')) : insertPenultimateCoord i' (s, y) ∈ CellLocalExcision.cubeSidesAndTop (i' + 1) :=
  Or.inr (by rw [init_insertPenultimateCoord]; exact Cube.snoc_mem_boundary_of_mem hy s)

lemma insertPenultimateCoord_mem_cubeSidesAndTop_of_mem (s : I) {y : I^(Fin (i' + 1))}
    (hy : y (Fin.last i') = 1 ∨ Cube.init y ∈ Cube.boundary (Fin i')) :
    insertPenultimateCoord i' (s, y) ∈ CellLocalExcision.cubeSidesAndTop (i' + 1) :=
  hy.elim (insertPenultimateCoord_mem_cubeSidesAndTop_of_last_eq_one s) (insertPenultimateCoord_mem_cubeSidesAndTop_of_init_mem s)

lemma insertPenultimateCoord_zero_mem_cubeSidesAndTop (y : I^(Fin (i' + 1))) : insertPenultimateCoord i' (0, y) ∈ CellLocalExcision.cubeSidesAndTop (i' + 1) :=
  Or.inr (by rw [init_insertPenultimateCoord]; exact Cube.snoc_zero_mem_boundary _)

lemma insertPenultimateCoord_one_mem_cubeSidesAndTop (y : I^(Fin (i' + 1))) : insertPenultimateCoord i' (1, y) ∈ CellLocalExcision.cubeSidesAndTop (i' + 1) :=
  Or.inr (by rw [init_insertPenultimateCoord]; exact Cube.snoc_one_mem_boundary _)

end

end ExcisionComparison

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
