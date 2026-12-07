import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CWComplexOfHomeomorph
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ProductCWComplex
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.IntervalCWComplex
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.AdjunctionSpaceDeformationRetract

open scoped unitInterval Topology
open Set Metric Topology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex

section

variable {Z : Type*} [TopologicalSpace Z] [CWComplex (univ : Set Z)]

def Subcomplex.ofSaturated (E : Set Z) (hE : IsClosed E)
    (h : ∀ (n : ℕ) (j : cell (univ : Set Z) n), openCell n j ⊆ E ∨ Disjoint (openCell n j) E) :
    Subcomplex (univ : Set Z) where
  carrier := E
  «I» n := {j | openCell n j ⊆ E}
  closed' := hE
  union' := by
    rw [empty_union]
    refine subset_antisymm (iUnion₂_subset fun n j => j.2) fun x hx => ?_
    have hx' : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set Z) n), openCell n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ x
    obtain ⟨n, j, hj⟩ := mem_iUnion₂.1 hx'
    have hsub : openCell n j ⊆ E :=
      (h n j).resolve_right fun hd => Set.disjoint_left.1 hd hj hx
    exact mem_iUnion₂.2 ⟨n, ⟨⟨j, hsub⟩, hj⟩⟩

@[simp] lemma Subcomplex.coe_ofSaturated (E : Set Z) (hE : IsClosed E)
    (h : ∀ (n : ℕ) (j : cell (univ : Set Z) n), openCell n j ⊆ E ∨ Disjoint (openCell n j) E) :
    (Subcomplex.ofSaturated E hE h : Set Z) = E := rfl

lemma Subcomplex.mem_ofSaturated_I (E : Set Z) (hE : IsClosed E)
    (h : ∀ (n : ℕ) (j : cell (univ : Set Z) n), openCell n j ⊆ E ∨ Disjoint (openCell n j) E)
    {n : ℕ} (j : cell (univ : Set Z) n) : j ∈ (Subcomplex.ofSaturated E hE h).I n ↔ openCell n j ⊆ E :=
  Iff.rfl

end

section

variable {Q S : Type} [TopologicalSpace Q] [TopologicalSpace S] [T2Space Q]
  [CWComplex (univ : Set Q)] [RelCWComplex.Finite (univ : Set Q)] (φ : Q ≃ₜ S)

lemma openCell_cwComplexOfHomeomorph (m : ℕ) (i : cell (univ : Set Q) m) :
    (letI := cwComplexOfHomeomorph φ; openCell (C := (univ : Set S)) m i) = φ '' openCell m i :=
  transEquiv_image φ m i (ball 0 1)

end

structure FiniteCWStructure (Z : Type) [TopologicalSpace Z] where
  cwComplex : CWComplex (univ : Set Z)
  finite : letI := cwComplex; RelCWComplex.Finite (univ : Set Z)

def homeomorphUnitCubeZero : Unit ≃ₜ (Fin 0 → I) := Homeomorph.homeomorphOfUnique Unit (Fin 0 → I)

noncomputable def cubeFiniteCWStructure : (n : ℕ) → FiniteCWStructure (Fin n → I)
  | 0 => ⟨cwComplexOfHomeomorph homeomorphUnitCubeZero, finite_cwComplexOfHomeomorph homeomorphUnitCubeZero⟩
  | n + 1 => by
    letI := (cubeFiniteCWStructure n).cwComplex
    haveI := (cubeFiniteCWStructure n).finite
    exact ⟨cwComplexOfHomeomorph (Cube.splitLast n).symm,
      finite_cwComplexOfHomeomorph (Cube.splitLast n).symm⟩

instance instCWComplexCube (n : ℕ) : CWComplex (univ : Set (Fin n → I)) := (cubeFiniteCWStructure n).cwComplex

instance instRelCWComplexFiniteCube (n : ℕ) : RelCWComplex.Finite (univ : Set (Fin n → I)) := (cubeFiniteCWStructure n).finite

inductive UnitIntervalCell | zero | one | openInterval
  deriving DecidableEq

namespace UnitIntervalCell

def toSet : UnitIntervalCell → Set I
  | zero => {0}
  | one => {1}
  | openInterval => {t | (t : ℝ) ∈ Ioo (0 : ℝ) 1}

lemma mem_toSet_one {t : I} : t ∈ one.toSet ↔ t = 1 := Iff.rfl

def point : UnitIntervalCell → I
  | zero => 0
  | one => 1
  | openInterval => ⟨1 / 2, by norm_num, by norm_num⟩

lemma point_mem_toSet (κ : UnitIntervalCell) : κ.point ∈ κ.toSet := by
  cases κ
  · rfl
  · rfl
  · show ((1 : ℝ) / 2) ∈ Ioo (0 : ℝ) 1; norm_num

lemma eq_of_mem_toSet {κ κ' : UnitIntervalCell} {t : I} (h : t ∈ κ.toSet) (h' : t ∈ κ'.toSet) : κ = κ' := by
  cases κ <;> cases κ' <;> simp only [toSet, mem_singleton_iff, mem_setOf_eq, mem_Ioo] at h h' <;>
    first | rfl | (subst h; simp at h') | (subst h'; simp at h)

def IsEndpoint : UnitIntervalCell → Prop
  | zero => True
  | one => True
  | openInterval => False

lemma eq_zero_or_eq_one_of_isEndpoint {κ : UnitIntervalCell} (h : κ.IsEndpoint) {t : I} (ht : t ∈ κ.toSet) : t = 0 ∨ t = 1 := by
  cases κ
  · exact Or.inl ht
  · exact Or.inr ht
  · exact h.elim

lemma isEndpoint_of_mem_toSet_of_eq {κ : UnitIntervalCell} {t : I} (ht : t ∈ κ.toSet) (h : t = 0 ∨ t = 1) : κ.IsEndpoint := by
  cases κ
  · trivial
  · trivial
  · rcases h with rfl | rfl <;> simp [toSet] at ht

lemma exists_openCell_unitInterval_eq_toSet (b : ℕ) (j : cell (univ : Set I) b) :
    ∃ κ : UnitIntervalCell, openCell b j = κ.toSet := by
  match b, j with
  | 0, (j : Bool) =>
    refine ⟨if j then one else zero, ?_⟩
    rw [openCell_unitInterval_zero]
    cases j <;> rfl
  | 1, (j : Unit) => exact ⟨openInterval, openCell_unitInterval_one j⟩
  | k + 2, j => exact (j : Empty).elim

end UnitIntervalCell

def box {n : ℕ} (τ : Fin n → UnitIntervalCell) : Set (Fin n → I) := {y | ∀ i, y i ∈ (τ i).toSet}

lemma mem_box {n : ℕ} {τ : Fin n → UnitIntervalCell} {y : Fin n → I} : y ∈ box τ ↔ ∀ i, y i ∈ (τ i).toSet :=
  Iff.rfl

lemma point_mem_box {n : ℕ} (τ : Fin n → UnitIntervalCell) : (fun i => (τ i).point) ∈ box τ :=
  fun i => (τ i).point_mem_toSet

lemma splitLast_symm_image_box_prod {n : ℕ} (τ : Fin n → UnitIntervalCell) (κ : UnitIntervalCell) :
    (Cube.splitLast n).symm '' (box τ ×ˢ κ.toSet) = box (Fin.snoc τ κ) := by
  ext y
  simp only [mem_image, mem_prod, mem_box, Prod.exists]
  constructor
  · rintro ⟨u, t, ⟨hu, ht⟩, rfl⟩ i
    change (Cube.snoc u t) i ∈ _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Cube.snoc_last, Fin.snoc_last]; exact ht
    · rw [Cube.snoc_castSucc, Fin.snoc_castSucc]; exact hu j
  · intro hy
    refine ⟨Cube.init y, y (Fin.last n), ⟨fun j => ?_, ?_⟩, Cube.snoc_init_self y⟩
    · have := hy j.castSucc; rwa [Fin.snoc_castSucc] at this
    · have := hy (Fin.last n); rwa [Fin.snoc_last] at this

theorem exists_openCell_cube_eq_box : ∀ (n m : ℕ) (j : cell (univ : Set (Fin n → I)) m),
    ∃ τ : Fin n → UnitIntervalCell, openCell m j = box τ
  | 0, m, j => by
    refine ⟨Fin.elim0, ?_⟩
    have : openCell (C := (univ : Set (Fin 0 → I))) m j = homeomorphUnitCubeZero '' openCell (C := (univ : Set Unit)) m j :=
      openCell_cwComplexOfHomeomorph homeomorphUnitCubeZero m j
    rw [this]
    have hne : (openCell (C := (univ : Set Unit)) m j).Nonempty :=
      ⟨_, map_zero_mem_openCell (C := (univ : Set Unit)) m j⟩
    ext y
    simp only [mem_image, mem_box, IsEmpty.forall_iff, iff_true]
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu, Subsingleton.elim _ _⟩
  | n + 1, m, j => by
    have : openCell (C := (univ : Set (Fin (n + 1) → I))) m j =
        (Cube.splitLast n).symm '' (letI := (cubeFiniteCWStructure n).cwComplex; haveI := (cubeFiniteCWStructure n).finite;
          openCell (C := (univ : Set ((Fin n → I) × I))) m j) := by
      letI := (cubeFiniteCWStructure n).cwComplex; haveI := (cubeFiniteCWStructure n).finite
      exact openCell_cwComplexOfHomeomorph (Cube.splitLast n).symm m j
    rw [this]
    letI := (cubeFiniteCWStructure n).cwComplex; haveI := (cubeFiniteCWStructure n).finite
    change cell (univ : Set ((Fin n → I) × I)) m at j
    rw [openCell_univ_prod]
    obtain ⟨τ, hτ⟩ := exists_openCell_cube_eq_box n _ j.1.1.2
    obtain ⟨κ, hκ⟩ := UnitIntervalCell.exists_openCell_unitInterval_eq_toSet _ j.1.2.2
    refine ⟨Fin.snoc τ κ, ?_⟩
    rw [hτ, hκ, splitLast_symm_image_box_prod]

def boxDim {n : ℕ} (τ : Fin n → UnitIntervalCell) : ℕ := ∑ i, if τ i = UnitIntervalCell.openInterval then 1 else 0

lemma boxDim_snoc {n : ℕ} (τ : Fin n → UnitIntervalCell) (κ : UnitIntervalCell) :
    boxDim (Fin.snoc τ κ) = boxDim τ + if κ = UnitIntervalCell.openInterval then 1 else 0 := by
  simp only [boxDim, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

lemma UnitIntervalCell.openCell_dim_eq_of_eq_toSet (b : ℕ) (j : cell (univ : Set I) b) (κ : UnitIntervalCell) (h : openCell b j = κ.toSet) :
    b = if κ = UnitIntervalCell.openInterval then 1 else 0 := by
  match b, j with
  | 0, (j : Bool) =>
    rw [openCell_unitInterval_zero] at h
    have : κ ≠ openInterval := by
      rintro rfl
      have hm : IntervalCWComplex.endpoint j ∈ openInterval.toSet := by rw [← h]; exact mem_singleton _
      exact IntervalCWComplex.endpoint_not_mem_Ioo j hm
    simp [this]
  | 1, (j : Unit) =>
    rw [openCell_unitInterval_one] at h
    have : κ = openInterval := by
      have hm : openInterval.point ∈ κ.toSet := h ▸ openInterval.point_mem_toSet
      exact (eq_of_mem_toSet openInterval.point_mem_toSet hm).symm
    simp [this]
  | k + 2, j => exact (j : Empty).elim

theorem exists_openCell_cube_eq_box_and_dim_eq : ∀ (n m : ℕ) (j : cell (univ : Set (Fin n → I)) m),
    ∃ τ : Fin n → UnitIntervalCell, openCell m j = box τ ∧ m = boxDim τ
  | 0, m, j => by
    refine ⟨Fin.elim0, (exists_openCell_cube_eq_box 0 m j).elim fun τ h => by
      rwa [Subsingleton.elim Fin.elim0 τ], ?_⟩
    change cell (univ : Set Unit) m at j
    match m, j with
    | 0, _ => rfl
    | k + 1, j => exact (j : Empty).elim
  | n + 1, m, j => by
    have : openCell (C := (univ : Set (Fin (n + 1) → I))) m j =
        (Cube.splitLast n).symm '' (letI := (cubeFiniteCWStructure n).cwComplex; haveI := (cubeFiniteCWStructure n).finite;
          openCell (C := (univ : Set ((Fin n → I) × I))) m j) := by
      letI := (cubeFiniteCWStructure n).cwComplex; haveI := (cubeFiniteCWStructure n).finite
      exact openCell_cwComplexOfHomeomorph (Cube.splitLast n).symm m j
    rw [this]
    letI := (cubeFiniteCWStructure n).cwComplex; haveI := (cubeFiniteCWStructure n).finite
    change cell (univ : Set ((Fin n → I) × I)) m at j
    rw [openCell_univ_prod]
    obtain ⟨τ, hτ, ha⟩ := exists_openCell_cube_eq_box_and_dim_eq n _ j.1.1.2
    obtain ⟨κ, hκ⟩ := UnitIntervalCell.exists_openCell_unitInterval_eq_toSet _ j.1.2.2
    have hb := UnitIntervalCell.openCell_dim_eq_of_eq_toSet _ j.1.2.2 κ hκ
    refine ⟨Fin.snoc τ κ, ?_, ?_⟩
    · rw [hτ, hκ, splitLast_symm_image_box_prod]
    · rw [boxDim_snoc, ← ha, ← hb]; exact j.2.symm

namespace Cube

variable {n : ℕ}

lemma box_subset_boundary_or_disjoint (τ : Fin n → UnitIntervalCell) :
    box τ ⊆ Cube.boundary (Fin n) ∨ Disjoint (box τ) (Cube.boundary (Fin n)) := by
  by_cases h : ∃ i, (τ i).IsEndpoint
  · obtain ⟨i, hi⟩ := h
    exact Or.inl fun y hy => ⟨i, UnitIntervalCell.eq_zero_or_eq_one_of_isEndpoint hi (hy i)⟩
  · refine Or.inr (Set.disjoint_left.2 fun y hy ⟨i, hi⟩ => h ⟨i, ?_⟩)
    exact UnitIntervalCell.isEndpoint_of_mem_toSet_of_eq (hy i) hi

def boundarySubcomplex (n : ℕ) : Subcomplex (univ : Set (Fin n → I)) :=
  Subcomplex.ofSaturated (Cube.boundary (Fin n)) Cube.isClosed_boundary fun m j => by
    obtain ⟨τ, hτ⟩ := exists_openCell_cube_eq_box n m j
    rw [hτ]; exact box_subset_boundary_or_disjoint τ

@[simp] lemma coe_boundarySubcomplex (n : ℕ) :
    (boundarySubcomplex n : Set (Fin n → I)) = Cube.boundary (Fin n) := rfl

lemma mem_topSideFaces_of_mem_skeletonLT {k m : ℕ} (hm : m ≤ k) {y : Fin (k + 1) → I}
    (hys : y ∈ (skeletonLT (univ : Set (Fin (k + 1) → I)) (m : ℕ∞) : Set (Fin (k + 1) → I))) :
    y ∈ topSideFaces k := by
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hys
  simp only [mem_iUnion, exists_prop] at hys
  obtain ⟨l, hl, j, hj⟩ := hys
  obtain ⟨τ, hτ, hdim⟩ := exists_openCell_cube_eq_box_and_dim_eq (k + 1) l j
  rw [hτ] at hj
  by_contra hJ
  have hopen : ∀ i : Fin k, τ i.castSucc = UnitIntervalCell.openInterval := by
    intro i
    by_contra hne
    have hend : (τ i.castSucc).IsEndpoint := by
      cases h : τ i.castSucc <;> simp_all [UnitIntervalCell.IsEndpoint]
    exact hJ (Or.inr ⟨i, UnitIntervalCell.eq_zero_or_eq_one_of_isEndpoint hend (hj i.castSucc)⟩)
  have : k ≤ boxDim τ := by
    calc k = ∑ i : Fin k, (1 : ℕ) := by simp
      _ = ∑ i : Fin k, (if τ i.castSucc = UnitIntervalCell.openInterval then 1 else 0) :=
          Finset.sum_congr rfl fun i _ => by rw [if_pos (hopen i)]
      _ ≤ boxDim τ := by
          rw [boxDim, Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
  have hl' : l < m := by exact_mod_cast hl
  omega

def cylinderBaseSubcomplex (m : ℕ) : Subcomplex (univ : Set (I × (Fin m → I))) :=
  Subcomplex.ofSaturated (cylinderBase m) isClosed_cylinderBase fun l c => by
    rw [openCell_univ_prod]
    obtain ⟨κ, hκ⟩ := UnitIntervalCell.exists_openCell_unitInterval_eq_toSet _ c.1.1.2
    obtain ⟨τ, hτ⟩ := exists_openCell_cube_eq_box m _ c.1.2.2
    rw [hκ, hτ]
    by_cases h0 : κ = UnitIntervalCell.zero
    · subst h0
      exact Or.inl fun z ⟨hz, _⟩ => Or.inl hz
    rcases box_subset_boundary_or_disjoint τ with h | h
    · exact Or.inl fun z ⟨_, hz⟩ => Or.inr (h hz)
    · refine Or.inr (Set.disjoint_left.2 fun z ⟨hz1, hz2⟩ hb => ?_)
      rcases hb with hb | hb
      · exact h0 (UnitIntervalCell.eq_of_mem_toSet hz1 (hb ▸ rfl : z.1 ∈ UnitIntervalCell.zero.toSet))
      · exact Set.disjoint_left.1 h hz2 hb

@[simp] lemma coe_cylinderBaseSubcomplex (m : ℕ) : (cylinderBaseSubcomplex m : Set (I × (Fin m → I))) = cylinderBase m := rfl

end Cube

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
