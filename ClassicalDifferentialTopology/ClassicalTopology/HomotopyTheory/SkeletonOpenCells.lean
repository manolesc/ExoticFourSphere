import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

universe u

noncomputable section

open Set Metric Topology Topology.RelCWComplex

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

section

variable (n : ℕ)

lemma isClosed_skeletonLT : IsClosed (skeletonLT C n : Set X) := (skeletonLT C n).closed

lemma skeletonLT_subset_skeletonLT_succ : (skeletonLT C n : Set X) ⊆ skeletonLT C (n + 1) :=
  skeletonLT_mono (by exact_mod_cast Nat.le_succ n)

lemma openCell_subset_skeletonLT_succ (i : cell C n) : openCell n i ⊆ skeletonLT C (n + 1) :=
  openCell_subset_skeletonLT n i

lemma closedCell_subset_skeletonLT_succ (i : cell C n) : closedCell n i ⊆ skeletonLT C (n + 1) :=
  closedCell_subset_skeletonLT n i

lemma disjoint_skeletonLT_openCell_same_dim (i : cell C n) : Disjoint (skeletonLT C n : Set X) (openCell n i) :=
  disjoint_skeletonLT_openCell le_rfl

omit [T2Space X] in
lemma pairwise_disjoint_openCell :
    Pairwise fun i j : cell C n => Disjoint (openCell n i) (openCell n j) := by
  intro i j hij
  apply disjoint_openCell_of_ne
  intro h
  injection h with _ h'
  exact hij h'

variable {C n} in
lemma mem_skeletonLT_succ_diff_iff {x : X} :
    x ∈ (skeletonLT C (n + 1) : Set X) \ skeletonLT C n ↔ ∃ i : cell C n, x ∈ openCell n i := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeletonLT_iff.mp h₁
    have hmn : m ≤ n := by
      have : m < n + 1 := by exact_mod_cast hm
      omega
    rcases hmn.lt_or_eq with hlt | rfl
    · exact absurd (CWComplex.mem_skeletonLT_iff.mpr ⟨m, by exact_mod_cast hlt, j, hj⟩) h₂
    · exact ⟨j, hj⟩
  · rintro ⟨i, hi⟩
    exact ⟨openCell_subset_skeletonLT n i hi,
      fun h => Set.disjoint_left.mp (disjoint_skeletonLT_openCell_same_dim C n i) h hi⟩

def openCellCompl (i : cell C n) : Set X :=
  (skeletonLT C n : Set X) ∪ ⋃ (j : cell C n) (_ : j ≠ i), closedCell n j

lemma openCellCompl_subset_skeletonLT_succ (i : cell C n) : openCellCompl C n i ⊆ skeletonLT C (n + 1) :=
  union_subset (skeletonLT_subset_skeletonLT_succ C n)
    (iUnion₂_subset fun j _ => closedCell_subset_skeletonLT n j)

lemma skeletonLT_subset_openCellCompl (i : cell C n) :
    (skeletonLT C n : Set X) ⊆ openCellCompl C n i :=
  subset_union_left

lemma closedCell_subset_openCellCompl {i j : cell C n} (h : j ≠ i) :
    closedCell n j ⊆ openCellCompl C n i := by
  refine subset_union_of_subset_right ?_ _
  exact subset_iUnion₂_of_subset j h Subset.rfl

lemma disjoint_openCell_openCellCompl (i : cell C n) :
    Disjoint (openCell n i) (openCellCompl C n i) := by
  rw [openCellCompl, disjoint_union_right, disjoint_iUnion₂_right]
  refine ⟨(disjoint_skeletonLT_openCell_same_dim C n i).symm, fun j hj => ?_⟩
  rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_right]
  exact ⟨Disjoint.mono_right (cellFrontier_subset_skeletonLT n j)
      (disjoint_skeletonLT_openCell_same_dim C n i).symm,
    pairwise_disjoint_openCell C n hj.symm⟩

lemma skeletonLT_succ_diff_openCellCompl (i : cell C n) :
    (skeletonLT C (n + 1) : Set X) \ openCellCompl C n i = openCell n i := by
  refine Subset.antisymm ?_ (subset_diff.mpr
    ⟨openCell_subset_skeletonLT n i, disjoint_openCell_openCellCompl C n i⟩)
  rintro x ⟨h₁, h₂⟩
  rw [← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at h₁
  rcases h₁ with h₁ | h₁
  · exact absurd (skeletonLT_subset_openCellCompl C n i h₁) h₂
  · obtain ⟨j, hj⟩ := mem_iUnion.mp h₁
    by_cases hji : j = i
    · subst hji
      rw [← cellFrontier_union_openCell_eq_closedCell] at hj
      rcases hj with hj | hj
      · exact absurd (skeletonLT_subset_openCellCompl C n j (cellFrontier_subset_skeletonLT n j hj)) h₂
      · exact hj
    · exact absurd (closedCell_subset_openCellCompl C n hji hj) h₂

lemma openCellCompl_inter_closedCell_self (i : cell C n) :
    openCellCompl C n i ∩ closedCell n i = cellFrontier n i := by
  refine Subset.antisymm ?_ (subset_inter
    ((cellFrontier_subset_skeletonLT n i).trans (skeletonLT_subset_openCellCompl C n i))
    (cellFrontier_subset_closedCell n i))
  rintro x ⟨h₁, h₂⟩
  rw [← cellFrontier_union_openCell_eq_closedCell] at h₂
  rcases h₂ with h₂ | h₂
  · exact h₂
  · exact absurd h₁ (Set.disjoint_left.mp (disjoint_openCell_openCellCompl C n i) h₂)

theorem isClosed_openCellCompl (i : cell C n) : IsClosed (openCellCompl C n i) := by
  apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    ((openCellCompl_subset_skeletonLT_succ C n i).trans (skeletonLT C _).subset_complex)
  intro m _ j
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · right
    rw [inter_eq_right.mpr]
    · exact isClosed_closedCell
    · exact (closedCell_subset_skeletonLT m j).trans
        ((skeletonLT_mono (by exact_mod_cast hlt)).trans (skeletonLT_subset_openCellCompl C n i))
  · right
    by_cases hji : j = i
    · subst hji
      rw [openCellCompl_inter_closedCell_self]
      exact isClosed_cellFrontier
    · rw [inter_eq_right.mpr (closedCell_subset_openCellCompl C m hji)]
      exact isClosed_closedCell
  · left
    exact Disjoint.mono_left (openCellCompl_subset_skeletonLT_succ C n i)
      (disjoint_skeletonLT_openCell (by exact_mod_cast hgt))

theorem isOpen_preimage_openCell_skeletonLT_succ (i : cell C n) :
    IsOpen ((↑) ⁻¹' openCell n i : Set ↥(skeletonLT C (n + 1) : Set X)) := by
  have h : ((↑) ⁻¹' openCell n i : Set ↥(skeletonLT C (n + 1) : Set X)) =
      (↑) ⁻¹' (openCellCompl C n i)ᶜ := by
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_compl_iff]
    rw [← skeletonLT_succ_diff_openCellCompl C n i]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  rw [h]
  exact (isClosed_openCellCompl C n i).isOpen_compl.preimage continuous_subtype_val

abbrev skeletonDiff : Set X := (skeletonLT C (n + 1) : Set X) \ skeletonLT C n

lemma openCell_subset_skeletonDiff (i : cell C n) : openCell n i ⊆ skeletonDiff C n :=
  fun _ hx => mem_skeletonLT_succ_diff_iff.mpr ⟨i, hx⟩

lemma skeletonDiff_inter_closedCell (i : cell C n) :
    skeletonDiff C n ∩ closedCell n i = openCell n i := by
  refine Subset.antisymm ?_ (subset_inter (openCell_subset_skeletonDiff C n i)
    (openCell_subset_closedCell n i))
  rintro x ⟨⟨_, h₂⟩, h₃⟩
  rw [← cellFrontier_union_openCell_eq_closedCell] at h₃
  rcases h₃ with h₃ | h₃
  · exact absurd (cellFrontier_subset_skeletonLT n i h₃) h₂
  · exact h₃

lemma skeletonDiff_diff_openCellCompl (i : cell C n) :
    skeletonDiff C n \ openCellCompl C n i = openCell n i := by
  rw [skeletonDiff, diff_diff, union_eq_self_of_subset_left (skeletonLT_subset_openCellCompl C n i),
    skeletonLT_succ_diff_openCellCompl]

theorem isClopen_preimage_openCell_skeletonDiff (i : cell C n) :
    IsClopen ((↑) ⁻¹' openCell n i : Set ↥(skeletonDiff C n)) := by
  constructor
  · have h : ((↑) ⁻¹' openCell n i : Set ↥(skeletonDiff C n)) = (↑) ⁻¹' closedCell n i := by
      ext ⟨x, hx⟩
      simp only [mem_preimage]
      rw [← skeletonDiff_inter_closedCell C n i]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [h]
    exact isClosed_closedCell.preimage continuous_subtype_val
  · have h : ((↑) ⁻¹' openCell n i : Set ↥(skeletonDiff C n)) = (↑) ⁻¹' (openCellCompl C n i)ᶜ := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_compl_iff]
      rw [← skeletonDiff_diff_openCellCompl C n i]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [h]
    exact (isClosed_openCellCompl C n i).isOpen_compl.preimage continuous_subtype_val

end

section

omit [T2Space X]

variable (n : ℕ) (i : cell C n)

lemma openCell_eq_target : openCell n i = (map n i).target := by
  rw [← PartialEquiv.image_source_eq_target, source_eq]
  rfl

lemma mapsTo_map_ball_openCell : MapsTo (map n i) (ball 0 1) (openCell n i) := mapsTo_image _ _

lemma mapsTo_symm_openCell_ball : MapsTo (map n i).symm (openCell n i) (ball 0 1) := by
  rw [openCell_eq_target, ← source_eq n i]
  exact (map n i).symm_mapsTo

def openCellHomeomorph : ball (0 : Fin n → ℝ) 1 ≃ₜ openCell n i where
  toFun := (mapsTo_map_ball_openCell C n i).restrict _ _ _
  invFun := (mapsTo_symm_openCell_ball C n i).restrict _ _ _
  left_inv x := Subtype.ext ((map n i).left_inv (by rw [source_eq]; exact x.2))
  right_inv y := Subtype.ext ((map n i).right_inv (by rw [← openCell_eq_target]; exact y.2))
  continuous_toFun :=
    ((RelCWComplex.continuousOn n i).mono ball_subset_closedBall).mapsToRestrict _
  continuous_invFun := by
    refine ContinuousOn.mapsToRestrict ?_ _
    rw [openCell_eq_target]
    exact RelCWComplex.continuousOn_symm n i

@[simp] lemma openCellHomeomorph_apply_coe (x : ball (0 : Fin n → ℝ) 1) :
    (openCellHomeomorph C n i x : X) = map n i x := rfl

@[simp] lemma openCellHomeomorph_symm_apply_coe (y : openCell n i) :
    ((openCellHomeomorph C n i).symm y : Fin n → ℝ) = (map n i).symm y := rfl

def supNormBallHomeomorphL2NormBall (n : ℕ) :
    ball (0 : Fin n → ℝ) 1 ≃ₜ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Homeomorph.unitBall.symm.trans
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.trans Homeomorph.unitBall)

lemma Homeomorph.unitBall_symm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Homeomorph.unitBall (E := E)).symm ⟨0, mem_ball_self one_pos⟩ = 0 := by
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext Homeomorph.coe_unitBall_apply_zero.symm

@[simp] lemma supNormBallHomeomorphL2NormBall_zero (n : ℕ) :
    (supNormBallHomeomorphL2NormBall n ⟨0, mem_ball_self one_pos⟩ : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [supNormBallHomeomorphL2NormBall, Homeomorph.unitBall_symm_zero]

@[simp] lemma supNormBallHomeomorphL2NormBall_symm_zero (n : ℕ) :
    ((supNormBallHomeomorphL2NormBall n).symm ⟨0, mem_ball_self one_pos⟩ : Fin n → ℝ) = 0 := by
  simp [supNormBallHomeomorphL2NormBall, Homeomorph.unitBall_symm_zero]

def l2NormBallHomeomorphOpenCell :
    ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ openCell n i :=
  (supNormBallHomeomorphL2NormBall n).symm.trans (openCellHomeomorph C n i)

@[simp] lemma l2NormBallHomeomorphOpenCell_zero :
    (l2NormBallHomeomorphOpenCell C n i ⟨0, mem_ball_self one_pos⟩ : X) = map n i 0 := by
  simp [l2NormBallHomeomorphOpenCell]

lemma center_mem_openCell : map n i 0 ∈ openCell n i := map_zero_mem_openCell n i

end

section

instance instFiniteCell [RelCWComplex.FiniteType C] (n : ℕ) : Finite (cell C n) :=
  RelCWComplex.FiniteType.finite_cell n

theorem exists_skeletonLT_eq [RelCWComplex.FiniteDimensional C] :
    ∃ d : ℕ, (skeletonLT C d : Set X) = C := by
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  refine ⟨d, Subset.antisymm (skeletonLT C _).subset_complex fun x hx => ?_⟩
  rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
  obtain ⟨m, j, hj⟩ := mem_iUnion₂.mp hx
  by_cases hm : m < d
  · exact (openCell_subset_skeletonLT m j).trans (skeletonLT_mono (by exact_mod_cast hm)) hj
  · exact ((hd m (not_lt.mp hm)).false j).elim

end

section

variable (X) [CWComplex (univ : Set X)]

omit C [T2Space X] in
lemma iUnion_openCell_eq_univ : ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j = univ :=
  CWComplex.iUnion_openCell_eq_complex

omit C [T2Space X] in
lemma exists_mem_openCell (x : X) : ∃ (n : ℕ) (j : cell (univ : Set X) n), x ∈ openCell n j := by
  have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
    rw [iUnion_openCell_eq_univ]; exact mem_univ x
  simpa only [mem_iUnion] using hx

omit C in
theorem exists_skeletonLT_eq_univ [RelCWComplex.FiniteDimensional (univ : Set X)] :
    ∃ d : ℕ, (skeletonLT (univ : Set X) d : Set X) = univ :=
  exists_skeletonLT_eq univ

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
