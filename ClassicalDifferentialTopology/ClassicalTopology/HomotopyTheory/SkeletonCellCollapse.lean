import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.WedgeOfSpheresHomotopy

open Set Metric Topology Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.unitSphere

universe u

namespace Subcomplex

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)]
  (E : RelCWComplex.Subcomplex (univ : Set Z))

lemma map_zero_mem (m : ℕ) (i : E.I m) : map (C := (univ : Set Z)) m i.1 0 ∈ (E : Set Z) :=
  E.closedCell_subset_of_mem i.2 ⟨0, by simp, rfl⟩

def subtypeCharacteristicMap (m : ℕ) (i : E.I m) : PartialEquiv (Fin m → ℝ) (E : Set Z) := by
  classical
  exact
  { toFun := fun y => if h : y ∈ closedBall (0 : Fin m → ℝ) 1 then
        ⟨map m i.1 y, E.closedCell_subset_of_mem i.2 ⟨y, h, rfl⟩⟩ else ⟨map m i.1 0, map_zero_mem E m i⟩
    invFun := fun x => (map m i.1).symm x.1
    source := ball 0 1
    target := Subtype.val ⁻¹' openCell m i.1
    map_source' := fun y hy => by
      simp only [mem_preimage, dif_pos (ball_subset_closedBall hy)]
      exact ⟨y, hy, rfl⟩
    map_target' := fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hx
      rw [← hyx, (map m i.1).left_inv (by rw [source_eq]; exact hy)]; exact hy
    left_inv' := fun y hy => by
      simp only [dif_pos (ball_subset_closedBall hy)]
      exact (map m i.1).left_inv (by rw [source_eq]; exact hy)
    right_inv' := fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hx
      apply Subtype.ext
      have h1 : (map m i.1).symm x.1 = y := by rw [← hyx]; exact (map m i.1).left_inv (by rw [source_eq]; exact hy)
      simp only [h1, dif_pos (ball_subset_closedBall hy)]
      exact hyx }

lemma subtypeCharacteristicMap_apply_of_mem (m : ℕ) (i : E.I m) {y : Fin m → ℝ} (hy : y ∈ closedBall (0 : Fin m → ℝ) 1) :
    (subtypeCharacteristicMap E m i y : Z) = map m i.1 y := by
  classical
  show ((if h : y ∈ closedBall (0 : Fin m → ℝ) 1 then _ else _ : (E : Set Z)) : Z) = _
  rw [dif_pos hy]

lemma subtypeCharacteristicMap_image (m : ℕ) (i : E.I m) {s : Set (Fin m → ℝ)} (hs : s ⊆ closedBall 0 1) :
    subtypeCharacteristicMap E m i '' s = Subtype.val ⁻¹' (map m i.1 '' s) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, (subtypeCharacteristicMap_apply_of_mem E m i (hs hy)).symm⟩
  · rintro x ⟨y, hy, hyx⟩
    exact ⟨y, hy, Subtype.ext ((subtypeCharacteristicMap_apply_of_mem E m i (hs hy)).trans hyx)⟩

variable [RelCWComplex.Finite (univ : Set Z)]

instance instCWComplexUnivSubtype : CWComplex (univ : Set (E : Set Z)) :=
  CWComplex.mkFinite (univ : Set (E : Set Z)) (fun m => E.I m) (subtypeCharacteristicMap E)
    (eventually_isEmpty_cell := by
      have h := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set Z)) (D := ∅)
      rw [Filter.eventually_atTop] at h ⊢
      obtain ⟨a, ha⟩ := h
      exact ⟨a, fun m hm => ⟨fun i => (ha m hm).false i.1⟩⟩)
    (finite_cell := fun m => Subtype.finite)
    (source_eq := fun m i => rfl)
    (continuousOn := fun m i => by
      rw [continuousOn_iff_continuous_restrict]
      have : (closedBall (0 : Fin m → ℝ) 1).domRestrict (subtypeCharacteristicMap E m i) =
          fun y => ⟨map m i.1 y, E.closedCell_subset_of_mem i.2 ⟨y, y.2, rfl⟩⟩ := by
        funext y; exact Subtype.ext (subtypeCharacteristicMap_apply_of_mem E m i y.2)
      rw [this]
      exact (continuousOn_iff_continuous_restrict.mp (continuousOn m i.1)).subtype_mk _)
    (continuousOn_symm := fun m i => by
      show ContinuousOn (fun x : (E : Set Z) => (map m i.1).symm x.1) (Subtype.val ⁻¹' openCell m i.1)
      refine (continuousOn_symm m i.1).comp continuous_subtype_val.continuousOn fun x hx => ?_
      rw [← (map m i.1).image_source_eq_target, source_eq]; exact hx)
    (pairwiseDisjoint' := by
      rintro ⟨m, i⟩ - ⟨m', i'⟩ - hne
      show Disjoint (subtypeCharacteristicMap E m i '' ball 0 1) (subtypeCharacteristicMap E m' i' '' ball 0 1)
      rw [subtypeCharacteristicMap_image E m i ball_subset_closedBall, subtypeCharacteristicMap_image E m' i' ball_subset_closedBall]
      refine Disjoint.preimage _ (disjoint_openCell_of_ne ?_)
      intro h; apply hne
      simp only [Sigma.mk.inj_iff] at h ⊢
      obtain ⟨rfl, h2⟩ := h
      exact ⟨rfl, by rw [heq_eq_eq] at h2 ⊢; exact Subtype.ext h2⟩)
    (mapsTo_iff_image_subset := fun m i => by
      intro y hy
      have hfr : map m i.1 y ∈ (skeletonLT (E : Set Z) m : Set Z) :=
        cellFrontier_subset_skeletonLT (C := (E : Set Z)) m i ⟨y, hy, rfl⟩
      rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hfr
      simp only [mem_iUnion, exists_prop] at hfr
      obtain ⟨l, hl, j, hj⟩ := hfr
      simp only [mem_iUnion, exists_prop]
      refine ⟨l, by exact_mod_cast hl, j, ?_⟩
      rw [subtypeCharacteristicMap_image E l j (subset_refl _), mem_preimage, subtypeCharacteristicMap_apply_of_mem E m i (sphere_subset_closedBall hy)]
      exact openCell_subset_closedCell l j.1 hj)
    (union' := by
      apply eq_univ_of_forall
      rintro ⟨x, hx⟩
      obtain ⟨m, j, hj⟩ : ∃ (m : ℕ) (j : E.I m), x ∈ closedCell m j.1 := by
        have h := hx
        rw [← E.union_closedCell (C := (univ : Set Z))] at h
        simpa only [empty_union, mem_iUnion] using h
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨j, by rw [subtypeCharacteristicMap_image E m j (subset_refl _)]; exact hj⟩⟩)

lemma cell_univ_subtype_eq (m : ℕ) : cell (univ : Set (E : Set Z)) m = (E.I m) := rfl

instance instFiniteUnivSubtype : RelCWComplex.Finite (univ : Set (E : Set Z)) := CWComplex.finite_mkFinite ..

lemma map_subtype_apply_coe (m : ℕ) (i : E.I m) {y : Fin m → ℝ} (hy : y ∈ closedBall (0 : Fin m → ℝ) 1) :
    ((map (C := (univ : Set (E : Set Z))) m i y : (E : Set Z)) : Z) = map m i.1 y :=
  subtypeCharacteristicMap_apply_of_mem E m i hy

end Subcomplex

section

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] [RelCWComplex.Finite (univ : Set Z)]
  {n : ℕ} (i₀ : cell (univ : Set Z) 0) (h0 : ∀ i : cell (univ : Set Z) 0, i = i₀)
  (hlow : ∀ m, 1 ≤ m → m ≤ n - 1 → IsEmpty (cell (univ : Set Z) m))

abbrev skeletonSubcomplex (Z : Type u) [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] (n : ℕ) :
    RelCWComplex.Subcomplex (univ : Set Z) := skeletonLT (univ : Set Z) ((n + 1 : ℕ) : ℕ∞)

abbrev Skeleton (Z : Type u) [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] (n : ℕ) : Type u :=
  ((skeletonSubcomplex Z n : RelCWComplex.Subcomplex (univ : Set Z)) : Set Z)

omit [RelCWComplex.Finite (univ : Set Z)] in
lemma mem_skeletonSubcomplex_I_iff {m : ℕ} (c : cell (univ : Set Z) m) : c ∈ (skeletonSubcomplex Z n).I m ↔ m < n + 1 := by
  rw [skeletonSubcomplex, RelCWComplex.skeletonLT_I]; exact_mod_cast Iff.rfl

def skeletonCell {m : ℕ} (hm : m < n + 1) (c : cell (univ : Set Z) m) : cell (univ : Set (Skeleton Z n)) m :=
  ⟨c, (mem_skeletonSubcomplex_I_iff c).mpr hm⟩

def skeletonZeroCell : cell (univ : Set (Skeleton Z n)) 0 := skeletonCell (Nat.succ_pos n) i₀

include h0 in
lemma eq_skeletonZeroCell : ∀ i : cell (univ : Set (Skeleton Z n)) 0, i = skeletonZeroCell i₀ :=
  fun i => Subtype.ext (h0 i.1)

include hlow in
lemma isEmpty_skeleton_cell_of_ne_zero_of_ne : ∀ m, m ≠ 0 → m ≠ n → IsEmpty (cell (univ : Set (Skeleton Z n)) m) := by
  intro m hm0 hmn
  by_cases hm : m < n + 1
  · exact ⟨fun i => (hlow m (Nat.one_le_iff_ne_zero.mpr hm0) (by omega)).false i.1⟩
  · exact ⟨fun i => hm ((mem_skeletonSubcomplex_I_iff i.1).mp i.2)⟩

def zeroCellBasePoint : Skeleton Z n :=
  ⟨map 0 i₀ 0, closedCell_subset_skeletonLT 0 i₀ |>.trans
    (skeletonLT_mono (by exact_mod_cast Nat.le_add_left 1 n)) <| ⟨0, by simp, rfl⟩⟩

lemma basePoint_skeletonZeroCell_eq : basePoint (skeletonZeroCell i₀ : cell (univ : Set (Skeleton Z n)) 0) = zeroCellBasePoint i₀ := by
  apply Subtype.ext
  exact Subcomplex.map_subtype_apply_coe _ 0 _ (by simp)

def skeletonCellCollapse (β : cell (univ : Set Z) n) : C(Skeleton Z n, unitSphere n) :=
  cellCollapse (isEmpty_skeleton_cell_of_ne_zero_of_ne hlow) (skeletonCell (Nat.lt_succ_self n) β)

include h0 in
theorem bijective_homotopyGroupMap_skeletonCellCollapse (hn2 : 2 ≤ n) :
    Function.Bijective (fun a : HomotopyGroup (Fin n) (Skeleton Z n) (zeroCellBasePoint i₀) =>
      fun β : cell (univ : Set Z) n => HomotopyGroup.map (skeletonCellCollapse hlow β) a) := by
  have hB := bijective_pi_map_cellCollapse (skeletonZeroCell i₀) (eq_skeletonZeroCell i₀ h0) (isEmpty_skeleton_cell_of_ne_zero_of_ne hlow) (by omega) hn2
  rw [basePoint_skeletonZeroCell_eq] at hB
  constructor
  · intro a b h
    apply hB.1
    funext α
    have := congr_fun h α.1
    have hα : α = skeletonCell (Nat.lt_succ_self n) α.1 := Subtype.ext rfl
    rw [hα]; exact this
  · intro c
    obtain ⟨a, ha⟩ := hB.2 fun α => c α.1
    exact ⟨a, funext fun β => congr_fun ha (skeletonCell (Nat.lt_succ_self n) β)⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
