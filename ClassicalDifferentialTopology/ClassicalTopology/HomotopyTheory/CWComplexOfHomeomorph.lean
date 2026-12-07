import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonOpenCells

open Set Metric Topology Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex

universe u

namespace PointCWComplex

@[reducible] def cell : ℕ → Type
  | 0 => Unit
  | _ + 1 => Empty

def zeroCellMap : PartialEquiv (Fin 0 → ℝ) Unit where
  toFun _ := ()
  invFun _ := 0
  source := ball 0 1
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := by simp
  left_inv' y _ := Subsingleton.elim _ _
  right_inv' _ _ := rfl

def characteristicMap : (n : ℕ) → cell n → PartialEquiv (Fin n → ℝ) Unit
  | 0, _ => zeroCellMap
  | _ + 1, e => e.elim

end PointCWComplex

instance instCWComplexUnivUnit : CWComplex (univ : Set Unit) :=
  CWComplex.mkFinite (univ : Set Unit) PointCWComplex.cell PointCWComplex.characteristicMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact inferInstanceAs (IsEmpty Empty)⟩)
    (finite_cell := fun n => match n with
      | 0 => inferInstanceAs (Finite Unit)
      | _ + 1 => inferInstanceAs (Finite Empty))
    (source_eq := fun n i => match n, i with
      | 0, _ => rfl
      | _ + 1, e => e.elim)
    (continuousOn := fun n i => match n, i with
      | 0, _ => continuousOn_const
      | _ + 1, e => e.elim)
    (continuousOn_symm := fun n i => match n, i with
      | 0, _ => continuousOn_const
      | _ + 1, e => e.elim)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      match n, i, m, j with
      | 0, (), 0, () => exact (hne rfl).elim
      | _ + 1, e, _, _ => exact e.elim
      | _, _, _ + 1, e => exact e.elim)
    (mapsTo_iff_image_subset := fun n i => match n, i with
      | 0, _ => by
        intro y hy
        exfalso
        have : ‖y‖ = 0 := by rw [Subsingleton.elim y 0, norm_zero]
        rw [mem_sphere_zero_iff_norm] at hy
        linarith
      | _ + 1, e => e.elim)
    (union' := by
      apply subset_antisymm (subset_univ _)
      rintro ⟨⟩ -
      exact mem_iUnion₂.mpr ⟨0, (), ⟨0, by simp, rfl⟩⟩)

instance instRelCWComplexFiniteUnivUnit : RelCWComplex.Finite (univ : Set Unit) := CWComplex.finite_mkFinite ..

section

variable {Q S : Type u} [TopologicalSpace Q] [TopologicalSpace S] [T2Space Q]
  [CWComplex (univ : Set Q)] [RelCWComplex.Finite (univ : Set Q)] (φ : Q ≃ₜ S)

omit [T2Space Q] [RelCWComplex.Finite (univ : Set Q)] in
lemma transEquiv_image (m : ℕ) (i : cell (univ : Set Q) m) (s : Set (Fin m → ℝ)) :
    (map m i).transEquiv φ.toEquiv '' s = φ '' (map m i '' s) := by
  rw [← image_comp]; rfl

@[reducible] def cwComplexOfHomeomorph : CWComplex (univ : Set S) :=
  CWComplex.mkFinite (univ : Set S) (cell (univ : Set Q)) (fun m i => (map m i).transEquiv φ.toEquiv)
    (eventually_isEmpty_cell := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Q)))
    (finite_cell := fun m => RelCWComplex.FiniteType.finite_cell (C := (univ : Set Q)) m)
    (source_eq := fun m i => (PartialEquiv.transEquiv_source _ _).trans (source_eq m i))
    (continuousOn := fun m i => by
      have : ((map m i).transEquiv φ.toEquiv : (Fin m → ℝ) → S) = φ ∘ map m i :=
        funext fun y => PartialEquiv.transEquiv_apply (map m i) φ.toEquiv y
      rw [this]; exact φ.continuous.comp_continuousOn (continuousOn m i))
    (continuousOn_symm := fun m i => by
      rw [PartialEquiv.transEquiv_target]
      exact (continuousOn_symm m i).comp φ.symm.continuous.continuousOn fun x hx => hx)
    (pairwiseDisjoint' := by
      rintro ⟨m, i⟩ - ⟨m', i'⟩ - hne
      show Disjoint ((map m i).transEquiv φ.toEquiv '' ball 0 1) ((map m' i').transEquiv φ.toEquiv '' ball 0 1)
      rw [transEquiv_image, transEquiv_image, Set.disjoint_image_iff φ.injective]
      exact disjoint_openCell_of_ne hne)
    (mapsTo_iff_image_subset := fun m i => by
      intro y hy
      have hfr : map m i y ∈ (skeletonLT (univ : Set Q) m : Set Q) :=
        cellFrontier_subset_skeletonLT m i ⟨y, hy, rfl⟩
      rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hfr
      simp only [mem_iUnion, exists_prop] at hfr
      obtain ⟨l, hl, j, hj⟩ := hfr
      simp only [mem_iUnion, exists_prop]
      refine ⟨l, by exact_mod_cast hl, j, ?_⟩
      rw [transEquiv_image]
      exact ⟨_, openCell_subset_closedCell l j hj, rfl⟩)
    (union' := by
      simp_rw [transEquiv_image]
      rw [← image_iUnion₂]
      have : (⋃ (m : ℕ) (j : cell (univ : Set Q) m), map m j '' closedBall 0 1) = univ := CWComplex.union
      rw [this, image_univ, φ.range_coe])

lemma cwComplexOfHomeomorph_openCell (m : ℕ) (i : cell (univ : Set Q) m) :
    letI := cwComplexOfHomeomorph φ
    openCell (C := (univ : Set S)) m i = φ '' openCell m i :=
  transEquiv_image φ m i _

lemma skeletonLT_cwComplexOfHomeomorph [T2Space S] (m : ℕ∞) :
    letI := cwComplexOfHomeomorph φ
    (skeletonLT (univ : Set S) m : Set S) = φ '' (skeletonLT (univ : Set Q) m : Set Q) := by
  letI := cwComplexOfHomeomorph φ
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT, ← CWComplex.iUnion_openCell_eq_skeletonLT, image_iUnion₂]
  simp_rw [image_iUnion]
  refine iUnion_congr fun m => iUnion_congr fun _ => iUnion_congr fun i => ?_
  exact cwComplexOfHomeomorph_openCell φ m i

end

lemma finite_cwComplexOfHomeomorph {Q S : Type u} [TopologicalSpace Q] [TopologicalSpace S] [T2Space Q]
    [CWComplex (univ : Set Q)] [RelCWComplex.Finite (univ : Set Q)] (φ : Q ≃ₜ S) :
    letI := cwComplexOfHomeomorph φ; RelCWComplex.Finite (univ : Set S) :=
  CWComplex.finite_mkFinite ..

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
