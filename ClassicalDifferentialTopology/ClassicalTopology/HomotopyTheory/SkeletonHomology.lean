import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellularSingularComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology TopologicalSpace RelCWComplex

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)]
  [RelCWComplex.FiniteType (univ : Set Z)]
  (C : Type*) [Category C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma skeleton_subset_add (a d : ℕ) : cellularSkeleton Z a ⊆ cellularSkeleton Z (a + d) := by
  induction d with
  | zero => exact subset_rfl
  | succ d ih => exact ih.trans (skeleton_subset_skeleton_succ Z (a + d))

theorem isIso_singularHomologyMap_skeleton_add (a d k : ℕ) (hka : k + 1 < a) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := TopCat.of Z) (skeleton_subset_add Z a d)) k) := by
  induction d with
  | zero =>
    have : subspaceInclusionOfSubset (X := TopCat.of Z) (skeleton_subset_add Z a 0) = 𝟙 _ := by
      ext x; rfl
    rw [this, singularHomologyMap_id]; infer_instance
  | succ d ih =>
    have hstep : IsIso (CellularFiltration.levelHomologyMap C R (X := TopCat.of Z) (cellularSkeleton Z) (skeleton_subset_skeleton_succ Z) (a + d) k) :=
      CellularFiltration.isIso_levelHomologyMap (cellLike_skeleton Z C R) (a + d) k (by omega) (by omega)
    have : subspaceInclusionOfSubset (X := TopCat.of Z) (skeleton_subset_add Z a (d + 1)) =
        subspaceInclusionOfSubset (X := TopCat.of Z) (skeleton_subset_add Z a d) ≫
          CellularFiltration.levelInclusion (X := TopCat.of Z) (cellularSkeleton Z) (skeleton_subset_skeleton_succ Z) (a + d) := by
      ext x; rfl
    rw [this, singularHomologyMap_comp]
    haveI : IsIso (singularHomologyMap C R (CellularFiltration.levelInclusion (X := TopCat.of Z) (cellularSkeleton Z) (skeleton_subset_skeleton_succ Z) (a + d)) k) := hstep
    exact IsIso.comp_isIso

theorem isIso_singularHomologyMap_skeleton_val [RelCWComplex.FiniteDimensional (univ : Set Z)] (a k : ℕ) (hka : k + 1 < a) :
    IsIso (singularHomologyMap C R (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z a), Z))) k) := by
  obtain ⟨d, hd⟩ := exists_skeleton_eq_univ Z
  have htop : cellularSkeleton Z (a + d) = univ := Set.eq_univ_of_univ_subset (hd ▸ skeleton_subset_add Z d a |>.trans (by rw [Nat.add_comm]))
  have e : (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z a), Z))) =
      subspaceInclusionOfSubset (X := TopCat.of Z) (skeleton_subset_add Z a d) ≫
        TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z (a + d)), Z)) := by
    ext x; rfl
  rw [e, singularHomologyMap_comp]
  haveI := isIso_singularHomologyMap_skeleton_add Z C R a d k hka
  haveI : IsIso (singularHomologyMap C R (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z (a + d)), Z))) k) := by
    have : (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(cellularSkeleton Z (a + d)), Z))) =
        (TopCat.isoOfHomeo ((Homeomorph.setCongr htop).trans (Homeomorph.Set.univ Z))).hom := by
      ext x; rfl
    rw [this]; infer_instance
  exact IsIso.comp_isIso

omit [RelCWComplex.FiniteType (univ : Set Z)] in
theorem skeleton_eq_singleton (i₀ : cell (univ : Set Z) 0) (h0 : ∀ i : cell (univ : Set Z) 0, i = i₀)
    (j : ℕ) (hmid : ∀ m, 1 ≤ m → m ≤ j → IsEmpty (cell (univ : Set Z) m)) :
    cellularSkeleton Z (j + 1) = {map 0 i₀ ![]} := by
  rw [skeleton_def, ← CWComplex.iUnion_openCell_eq_skeletonLT]
  apply Set.Subset.antisymm
  · intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨m, hm, i, hi⟩ := hz
    have hm' : m < j + 1 := by exact_mod_cast hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [h0 i, RelCWComplex.openCell_zero_eq_singleton] at hi; exact hi
    · exact ((hmid m hpos (by omega)).false i).elim
  · intro z hz
    rw [Set.mem_singleton_iff] at hz; subst hz
    simp only [Set.mem_iUnion]
    exact ⟨0, by exact_mod_cast Nat.succ_pos j, i₀, by rw [RelCWComplex.openCell_zero_eq_singleton]; rfl⟩

omit [RelCWComplex.FiniteType (univ : Set Z)] in
theorem isZero_singularHomology_skeleton_of_isEmpty_cell (i₀ : cell (univ : Set Z) 0) (h0 : ∀ i : cell (univ : Set Z) 0, i = i₀)
    (j : ℕ) (hmid : ∀ m, 1 ≤ m → m ≤ j → IsEmpty (cell (univ : Set Z) m)) (k : ℕ) (hk : k ≠ 0) :
    IsZero (singularHomology C R (skeletonTopCat Z (j + 1)) k) := by
  have hs := skeleton_eq_singleton Z i₀ h0 j hmid
  haveI : Unique ↥(cellularSkeleton Z (j + 1)) := by rw [hs]; exact Set.uniqueSingleton _
  haveI : ContractibleSpace ↥(cellularSkeleton Z (j + 1)) := inferInstance
  exact isZero_singularHomology_of_contractibleSpace C R _ hk

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
