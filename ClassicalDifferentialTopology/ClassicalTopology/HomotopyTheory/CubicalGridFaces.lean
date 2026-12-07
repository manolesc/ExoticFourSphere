import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyGroup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.Finset.Sort
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Topology Metric
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace CubicalGrid

variable {N M : ℕ}

structure Face (N M : ℕ) where
  free : Finset (Fin N)
  index : Fin N → ℕ
  index_lt_of_mem_free : ∀ l ∈ free, index l < M
  index_le : ∀ l, index l ≤ M

namespace Face

@[ext] lemma ext {W W' : Face N M} (h₁ : W.free = W'.free) (h₂ : W.index = W'.index) : W = W' := by
  cases W; cases W'; congr

instance instFiniteFace : Finite (Face N M) := by
  refine Finite.of_injective (fun W : Face N M => (W.free, fun l => (⟨W.index l, Nat.lt_succ_of_le (W.index_le l)⟩ : Fin (M + 1)))) ?_
  intro W W' h
  simp only [Prod.mk.injEq] at h
  exact ext h.1 (funext fun l => by simpa using congrFun h.2 l)

instance instFintypeFace : Fintype (Face N M) := Fintype.ofFinite _

def dim (W : Face N M) : ℕ := W.free.card

lemma dim_le (W : Face N M) : W.dim ≤ N := by
  simpa [dim] using W.free.card_le_univ

def lowerEndpoint (W : Face N M) (l : Fin N) : ℝ := (W.index l : ℝ) / M
def upperEndpoint (W : Face N M) (l : Fin N) : ℝ := ((W.index l : ℝ) + 1) / M
def midpoint (W : Face N M) (l : Fin N) : ℝ := ((W.index l : ℝ) + 1 / 2) / M

lemma continuous_coord (l : Fin N) : Continuous fun y : I^(Fin N) => (y l : ℝ) :=
  (continuous_apply l).subtype_val

def carrier (W : Face N M) : Set (I^(Fin N)) :=
  {y | ∀ l, (l ∈ W.free → W.lowerEndpoint l ≤ (y l : ℝ) ∧ (y l : ℝ) ≤ W.upperEndpoint l) ∧ (l ∉ W.free → (y l : ℝ) = W.lowerEndpoint l)}

lemma lowerEndpoint_le_of_mem {W : Face N M} {y : I^(Fin N)} (hy : y ∈ W.carrier) (l : Fin N) : W.lowerEndpoint l ≤ (y l : ℝ) := by
  by_cases h : l ∈ W.free
  · exact ((hy l).1 h).1
  · exact ((hy l).2 h).ge

lemma le_upperEndpoint_of_mem_carrier [NeZero M] {W : Face N M} {y : I^(Fin N)} (hy : y ∈ W.carrier) (l : Fin N) :
    (y l : ℝ) ≤ W.upperEndpoint l := by
  by_cases h : l ∈ W.free
  · exact ((hy l).1 h).2
  · rw [(hy l).2 h, lowerEndpoint, upperEndpoint]
    have : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    exact div_le_div_of_nonneg_right (by linarith) this.le

lemma isClosed_carrier (W : Face N M) : IsClosed W.carrier := by
  have : W.carrier = ⋂ l, ({y : I^(Fin N) | l ∈ W.free → W.lowerEndpoint l ≤ (y l : ℝ) ∧ (y l : ℝ) ≤ W.upperEndpoint l} ∩
      {y | l ∉ W.free → (y l : ℝ) = W.lowerEndpoint l}) := by
    ext y; simp [carrier]
  rw [this]
  refine isClosed_iInter fun l => IsClosed.inter ?_ ?_
  · by_cases h : l ∈ W.free
    · simp only [h, true_implies]
      exact (isClosed_le continuous_const (continuous_coord l)).inter
        (isClosed_le (continuous_coord l) continuous_const)
    · simp [h]
  · by_cases h : l ∈ W.free
    · simp [h]
    · simp only [h, not_false_eq_true, true_implies]
      exact isClosed_eq (continuous_coord l) continuous_const

def boundary (W : Face N M) : Set (I^(Fin N)) :=
  {y | y ∈ W.carrier ∧ ∃ l ∈ W.free, (y l : ℝ) = W.lowerEndpoint l ∨ (y l : ℝ) = W.upperEndpoint l}

lemma boundary_subset_carrier (W : Face N M) : W.boundary ⊆ W.carrier := fun _ h => h.1

def lowerFace (W : Face N M) (l : Fin N) : Face N M :=
  ⟨W.free.erase l, W.index, fun l' hl' => W.index_lt_of_mem_free l' (Finset.mem_of_mem_erase hl'), W.index_le⟩

def upperFace (W : Face N M) (l : Fin N) (hl : l ∈ W.free) : Face N M :=
  ⟨W.free.erase l, Function.update W.index l (W.index l + 1),
    fun l' hl' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]
      exact W.index_lt_of_mem_free l' (Finset.mem_of_mem_erase hl'),
    fun l' => by
      rcases eq_or_ne l' l with rfl | h
      · rw [Function.update_self]; exact W.index_lt_of_mem_free l' hl
      · rw [Function.update_of_ne h]; exact W.index_le l'⟩

@[simp] lemma lowerFace_free (W : Face N M) (l : Fin N) : (W.lowerFace l).free = W.free.erase l := rfl
@[simp] lemma lowerFace_index (W : Face N M) (l : Fin N) : (W.lowerFace l).index = W.index := rfl
@[simp] lemma upperFace_free (W : Face N M) (l : Fin N) (hl : l ∈ W.free) : (W.upperFace l hl).free = W.free.erase l := rfl
lemma upperFace_index_self (W : Face N M) (l : Fin N) (hl : l ∈ W.free) : (W.upperFace l hl).index l = W.index l + 1 := by
  simp [upperFace]
lemma upperFace_index_of_ne (W : Face N M) {l l' : Fin N} (hl : l ∈ W.free) (h : l' ≠ l) :
    (W.upperFace l hl).index l' = W.index l' := by
  simp [upperFace, Function.update_of_ne h]

@[simp] lemma lowerFace_lowerEndpoint (W : Face N M) (l l' : Fin N) : (W.lowerFace l).lowerEndpoint l' = W.lowerEndpoint l' := rfl
@[simp] lemma lowerFace_upperEndpoint (W : Face N M) (l l' : Fin N) : (W.lowerFace l).upperEndpoint l' = W.upperEndpoint l' := rfl
@[simp] lemma lowerFace_midpoint (W : Face N M) (l l' : Fin N) : (W.lowerFace l).midpoint l' = W.midpoint l' := rfl
lemma upperFace_lowerEndpoint_self (W : Face N M) (l : Fin N) (hl : l ∈ W.free) : (W.upperFace l hl).lowerEndpoint l = W.upperEndpoint l := by
  simp [lowerEndpoint, upperEndpoint, upperFace_index_self]
lemma upperFace_lowerEndpoint_of_ne (W : Face N M) {l l' : Fin N} (hl : l ∈ W.free) (h : l' ≠ l) :
    (W.upperFace l hl).lowerEndpoint l' = W.lowerEndpoint l' := by simp [lowerEndpoint, upperFace_index_of_ne W hl h]
lemma upperFace_upperEndpoint_of_ne (W : Face N M) {l l' : Fin N} (hl : l ∈ W.free) (h : l' ≠ l) :
    (W.upperFace l hl).upperEndpoint l' = W.upperEndpoint l' := by simp [upperEndpoint, upperFace_index_of_ne W hl h]
lemma upperFace_midpoint_of_ne (W : Face N M) {l l' : Fin N} (hl : l ∈ W.free) (h : l' ≠ l) :
    (W.upperFace l hl).midpoint l' = W.midpoint l' := by simp [midpoint, upperFace_index_of_ne W hl h]

lemma dim_lowerFace (W : Face N M) {l : Fin N} (hl : l ∈ W.free) : (W.lowerFace l).dim = W.dim - 1 := by
  simp [dim, Finset.card_erase_of_mem hl]
lemma dim_upperFace (W : Face N M) {l : Fin N} (hl : l ∈ W.free) : (W.upperFace l hl).dim = W.dim - 1 := by
  simp [dim, Finset.card_erase_of_mem hl]
lemma dim_lowerFace_lt (W : Face N M) {l : Fin N} (hl : l ∈ W.free) : (W.lowerFace l).dim < W.dim := by
  rw [dim_lowerFace W hl]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨l, hl⟩) one_pos
lemma dim_upperFace_lt (W : Face N M) {l : Fin N} (hl : l ∈ W.free) : (W.upperFace l hl).dim < W.dim := by
  rw [dim_upperFace W hl]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨l, hl⟩) one_pos

lemma mem_lowerFace_carrier_iff (W : Face N M) {l : Fin N} (hl : l ∈ W.free) (y : I^(Fin N)) :
    y ∈ (W.lowerFace l).carrier ↔ y ∈ W.carrier ∧ (y l : ℝ) = W.lowerEndpoint l := by
  constructor
  · intro hy
    have hyl : (y l : ℝ) = W.lowerEndpoint l := (hy l).2 (by simp)
    refine ⟨fun l' => ⟨fun hl' => ?_, fun hl' => ?_⟩, hyl⟩
    · rcases eq_or_ne l' l with rfl | hne
      · rw [hyl, lowerEndpoint, upperEndpoint]
        rcases Nat.eq_zero_or_pos M with hM | hM
        · simp [hM]
        · have : (0 : ℝ) < M := by exact_mod_cast hM
          exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) this.le⟩
      · exact (hy l').1 (by simp [hne, hl'])
    · rcases eq_or_ne l' l with rfl | hne
      · exact absurd hl hl'
      · exact (hy l').2 (by simp [hne, hl'])
  · rintro ⟨hy, hyl⟩ l'
    refine ⟨fun hl' => (hy l').1 (Finset.mem_of_mem_erase hl'), fun hl' => ?_⟩
    rcases eq_or_ne l' l with rfl | hne
    · exact hyl
    · exact (hy l').2 (fun h => hl' (Finset.mem_erase.mpr ⟨hne, h⟩))

lemma mem_upperFace_carrier_iff (W : Face N M) {l : Fin N} (hl : l ∈ W.free) (y : I^(Fin N)) :
    y ∈ (W.upperFace l hl).carrier ↔ y ∈ W.carrier ∧ (y l : ℝ) = W.upperEndpoint l := by
  constructor
  · intro hy
    have hyl : (y l : ℝ) = W.upperEndpoint l := by rw [← upperFace_lowerEndpoint_self W l hl]; exact (hy l).2 (by simp)
    refine ⟨fun l' => ⟨fun hl' => ?_, fun hl' => ?_⟩, hyl⟩
    · rcases eq_or_ne l' l with rfl | hne
      · rw [hyl, lowerEndpoint, upperEndpoint]
        rcases Nat.eq_zero_or_pos M with hM | hM
        · simp [hM]
        · have : (0 : ℝ) < M := by exact_mod_cast hM
          exact ⟨div_le_div_of_nonneg_right (by linarith) this.le, le_rfl⟩
      · have h := (hy l').1 (by simp [hne, hl'])
        rwa [upperFace_lowerEndpoint_of_ne W hl hne, upperFace_upperEndpoint_of_ne W hl hne] at h
    · rcases eq_or_ne l' l with rfl | hne
      · exact absurd hl hl'
      · have h := (hy l').2 (by simp [hne, hl'])
        rwa [upperFace_lowerEndpoint_of_ne W hl hne] at h
  · rintro ⟨hy, hyl⟩ l'
    refine ⟨fun hl' => ?_, fun hl' => ?_⟩
    · have hne : l' ≠ l := Finset.ne_of_mem_erase hl'
      rw [upperFace_lowerEndpoint_of_ne W hl hne, upperFace_upperEndpoint_of_ne W hl hne]
      exact (hy l').1 (Finset.mem_of_mem_erase hl')
    · rcases eq_or_ne l' l with rfl | hne
      · rw [upperFace_lowerEndpoint_self]; exact hyl
      · rw [upperFace_lowerEndpoint_of_ne W hl hne]
        exact (hy l').2 (fun h => hl' (Finset.mem_erase.mpr ⟨hne, h⟩))

lemma lowerFace_carrier_subset (W : Face N M) {l : Fin N} (hl : l ∈ W.free) : (W.lowerFace l).carrier ⊆ W.carrier :=
  fun y hy => ((mem_lowerFace_carrier_iff W hl y).mp hy).1
lemma upperFace_carrier_subset (W : Face N M) {l : Fin N} (hl : l ∈ W.free) : (W.upperFace l hl).carrier ⊆ W.carrier :=
  fun y hy => ((mem_upperFace_carrier_iff W hl y).mp hy).1

lemma boundary_eq_iUnion_carrier (W : Face N M) :
    W.boundary = ⋃ l ∈ W.free, ((W.lowerFace l).carrier ∪ ⋃ (hl : l ∈ W.free), (W.upperFace l hl).carrier) := by
  ext y
  simp only [boundary, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨hy, l, hl, h | h⟩
    · exact ⟨l, hl, Or.inl ((mem_lowerFace_carrier_iff W hl y).mpr ⟨hy, h⟩)⟩
    · exact ⟨l, hl, Or.inr ⟨hl, (mem_upperFace_carrier_iff W hl y).mpr ⟨hy, h⟩⟩⟩
  · rintro ⟨l, hl, h | ⟨hl', h⟩⟩
    · obtain ⟨hy, h⟩ := (mem_lowerFace_carrier_iff W hl y).mp h
      exact ⟨hy, l, hl, Or.inl h⟩
    · obtain ⟨hy, h⟩ := (mem_upperFace_carrier_iff W hl' y).mp h
      exact ⟨hy, l, hl, Or.inr h⟩

lemma isClosed_boundary (W : Face N M) : IsClosed W.boundary := by
  rw [boundary_eq_iUnion_carrier]
  refine isClosed_biUnion_finset fun l _ => (isClosed_carrier _).union ?_
  exact isClosed_iUnion_of_finite fun hl => isClosed_carrier _

end Face

namespace Face

theorem exists_dim_lt_of_mem_boundary {W : Face N M} {y : I^(Fin N)} (hy : y ∈ W.boundary) :
    ∃ W' : Face N M, W'.dim < W.dim ∧ W'.carrier ⊆ W.carrier ∧ y ∈ W'.carrier := by
  obtain ⟨hyW, l, hl, h | h⟩ := hy
  · exact ⟨W.lowerFace l, W.dim_lowerFace_lt hl, W.lowerFace_carrier_subset hl, (W.mem_lowerFace_carrier_iff hl y).mpr ⟨hyW, h⟩⟩
  · exact ⟨W.upperFace l hl, W.dim_upperFace_lt hl, W.upperFace_carrier_subset hl, (W.mem_upperFace_carrier_iff hl y).mpr ⟨hyW, h⟩⟩

def smallCoords (W : Face N M) (y : I^(Fin N)) : Finset (Fin N) := W.free.filter fun l => (y l : ℝ) < W.midpoint l
def largeCoords (W : Face N M) (y : I^(Fin N)) : Finset (Fin N) := W.free.filter fun l => W.midpoint l < (y l : ℝ)

def smallCoordsAtLeast (W : Face N M) (p : ℕ) : Set (I^(Fin N)) := {y | y ∈ W.carrier ∧ p ≤ (W.smallCoords y).card}
def largeCoordsAtLeast (W : Face N M) (q : ℕ) : Set (I^(Fin N)) := {y | y ∈ W.carrier ∧ q ≤ (W.largeCoords y).card}

lemma card_smallCoords_le_dim (W : Face N M) (y : I^(Fin N)) : (W.smallCoords y).card ≤ W.dim := Finset.card_filter_le _ _
lemma card_largeCoords_le_dim (W : Face N M) (y : I^(Fin N)) : (W.largeCoords y).card ≤ W.dim := Finset.card_filter_le _ _

lemma smallCoordsAtLeast_eq_empty_of_dim_lt (W : Face N M) {p : ℕ} (h : W.dim < p) : W.smallCoordsAtLeast p = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun y hy => absurd (hy.2.trans (W.card_smallCoords_le_dim y)) (not_le.mpr h)
lemma largeCoordsAtLeast_eq_empty_of_dim_lt (W : Face N M) {q : ℕ} (h : W.dim < q) : W.largeCoordsAtLeast q = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun y hy => absurd (hy.2.trans (W.card_largeCoords_le_dim y)) (not_le.mpr h)

lemma smallCoords_lowerFace_subset (W : Face N M) (l : Fin N) (y : I^(Fin N)) : (W.lowerFace l).smallCoords y ⊆ W.smallCoords y := by
  intro l' h
  simp only [smallCoords, Finset.mem_filter, lowerFace_free, Finset.mem_erase, lowerFace_midpoint] at h ⊢
  exact ⟨h.1.2, h.2⟩
lemma largeCoords_lowerFace_subset (W : Face N M) (l : Fin N) (y : I^(Fin N)) : (W.lowerFace l).largeCoords y ⊆ W.largeCoords y := by
  intro l' h
  simp only [largeCoords, Finset.mem_filter, lowerFace_free, Finset.mem_erase, lowerFace_midpoint] at h ⊢
  exact ⟨h.1.2, h.2⟩
lemma smallCoords_upperFace_subset (W : Face N M) {l : Fin N} (hl : l ∈ W.free) (y : I^(Fin N)) :
    (W.upperFace l hl).smallCoords y ⊆ W.smallCoords y := by
  intro l' h
  simp only [smallCoords, Finset.mem_filter, upperFace_free, Finset.mem_erase] at h ⊢
  rw [upperFace_midpoint_of_ne W hl h.1.1] at h
  exact ⟨h.1.2, h.2⟩
lemma largeCoords_upperFace_subset (W : Face N M) {l : Fin N} (hl : l ∈ W.free) (y : I^(Fin N)) :
    (W.upperFace l hl).largeCoords y ⊆ W.largeCoords y := by
  intro l' h
  simp only [largeCoords, Finset.mem_filter, upperFace_free, Finset.mem_erase] at h ⊢
  rw [upperFace_midpoint_of_ne W hl h.1.1] at h
  exact ⟨h.1.2, h.2⟩

lemma smallCoordsAtLeast_lowerFace_subset (W : Face N M) {l : Fin N} (hl : l ∈ W.free) (p : ℕ) : (W.lowerFace l).smallCoordsAtLeast p ⊆ W.smallCoordsAtLeast p :=
  fun y hy => ⟨W.lowerFace_carrier_subset hl hy.1, hy.2.trans (Finset.card_le_card (W.smallCoords_lowerFace_subset l y))⟩
lemma smallCoordsAtLeast_upperFace_subset (W : Face N M) {l : Fin N} (hl : l ∈ W.free) (p : ℕ) : (W.upperFace l hl).smallCoordsAtLeast p ⊆ W.smallCoordsAtLeast p :=
  fun y hy => ⟨W.upperFace_carrier_subset hl hy.1, hy.2.trans (Finset.card_le_card (W.smallCoords_upperFace_subset hl y))⟩
lemma largeCoordsAtLeast_lowerFace_subset (W : Face N M) {l : Fin N} (hl : l ∈ W.free) (q : ℕ) : (W.lowerFace l).largeCoordsAtLeast q ⊆ W.largeCoordsAtLeast q :=
  fun y hy => ⟨W.lowerFace_carrier_subset hl hy.1, hy.2.trans (Finset.card_le_card (W.largeCoords_lowerFace_subset l y))⟩
lemma largeCoordsAtLeast_upperFace_subset (W : Face N M) {l : Fin N} (hl : l ∈ W.free) (q : ℕ) : (W.upperFace l hl).largeCoordsAtLeast q ⊆ W.largeCoordsAtLeast q :=
  fun y hy => ⟨W.upperFace_carrier_subset hl hy.1, hy.2.trans (Finset.card_le_card (W.largeCoords_upperFace_subset hl y))⟩

lemma mem_smallCoordsAtLeast_of_mem_boundary (W : Face N M) (p : ℕ) {y : I^(Fin N)} (hy : y ∈ W.boundary)
    (h : ∀ W' : Face N M, W'.dim < W.dim → W'.carrier ⊆ W.carrier → y ∈ W'.carrier → y ∈ W'.smallCoordsAtLeast p) :
    y ∈ W.smallCoordsAtLeast p := by
  obtain ⟨hyW, l, hl, h' | h'⟩ := hy
  · exact W.smallCoordsAtLeast_lowerFace_subset hl p (h _ (W.dim_lowerFace_lt hl) (W.lowerFace_carrier_subset hl)
      ((W.mem_lowerFace_carrier_iff hl y).mpr ⟨hyW, h'⟩))
  · exact W.smallCoordsAtLeast_upperFace_subset hl p (h _ (W.dim_upperFace_lt hl) (W.upperFace_carrier_subset hl)
      ((W.mem_upperFace_carrier_iff hl y).mpr ⟨hyW, h'⟩))

lemma mem_largeCoordsAtLeast_of_mem_boundary (W : Face N M) (q : ℕ) {y : I^(Fin N)} (hy : y ∈ W.boundary)
    (h : ∀ W' : Face N M, W'.dim < W.dim → W'.carrier ⊆ W.carrier → y ∈ W'.carrier → y ∈ W'.largeCoordsAtLeast q) :
    y ∈ W.largeCoordsAtLeast q := by
  obtain ⟨hyW, l, hl, h' | h'⟩ := hy
  · exact W.largeCoordsAtLeast_lowerFace_subset hl q (h _ (W.dim_lowerFace_lt hl) (W.lowerFace_carrier_subset hl)
      ((W.mem_lowerFace_carrier_iff hl y).mpr ⟨hyW, h'⟩))
  · exact W.largeCoordsAtLeast_upperFace_subset hl q (h _ (W.dim_upperFace_lt hl) (W.upperFace_carrier_subset hl)
      ((W.mem_upperFace_carrier_iff hl y).mpr ⟨hyW, h'⟩))

variable [NeZero M]

lemma mesh_pos : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M

lemma lowerEndpoint_lt_midpoint (W : Face N M) (l : Fin N) : W.lowerEndpoint l < W.midpoint l := by
  rw [lowerEndpoint, midpoint]; exact div_lt_div_of_pos_right (by linarith) mesh_pos
lemma midpoint_lt_upperEndpoint (W : Face N M) (l : Fin N) : W.midpoint l < W.upperEndpoint l := by
  rw [upperEndpoint, midpoint]; exact div_lt_div_of_pos_right (by linarith) mesh_pos

lemma natCast_le_of_div_lt_succ_div {a b : ℕ} (h : (a : ℝ) / M < ((b : ℝ) + 1) / M) : a ≤ b := by
  have := (div_lt_div_iff_of_pos_right (mesh_pos (M := M))).mp h
  have : (a : ℝ) < (b + 1 : ℕ) := by push_cast; exact this
  exact Nat.lt_succ_iff.mp (by exact_mod_cast this)

def center (W : Face N M) : I^(Fin N) := fun l =>
  if h : l ∈ W.free then ⟨W.midpoint l, by
      constructor
      · rw [midpoint]; exact div_nonneg (by positivity) mesh_pos.le
      · rw [midpoint, div_le_one mesh_pos]
        have : (W.index l : ℝ) + 1 ≤ M := by exact_mod_cast W.index_lt_of_mem_free l h
        linarith⟩
    else ⟨W.lowerEndpoint l, by
      constructor
      · rw [lowerEndpoint]; exact div_nonneg (by positivity) mesh_pos.le
      · rw [lowerEndpoint, div_le_one mesh_pos]; exact_mod_cast W.index_le l⟩

lemma center_apply_of_mem (W : Face N M) {l : Fin N} (h : l ∈ W.free) : (W.center l : ℝ) = W.midpoint l := by
  simp [center, h]
lemma center_apply_of_not_mem (W : Face N M) {l : Fin N} (h : l ∉ W.free) : (W.center l : ℝ) = W.lowerEndpoint l := by
  simp [center, h]

lemma center_mem_carrier (W : Face N M) : W.center ∈ W.carrier := fun l =>
  ⟨fun h => by rw [center_apply_of_mem W h]; exact ⟨(W.lowerEndpoint_lt_midpoint l).le, (W.midpoint_lt_upperEndpoint l).le⟩,
   fun h => center_apply_of_not_mem W h⟩

lemma center_not_mem_boundary (W : Face N M) : W.center ∉ W.boundary := by
  rintro ⟨-, l, hl, h | h⟩
  · rw [center_apply_of_mem W hl] at h; exact (W.lowerEndpoint_lt_midpoint l).ne' h
  · rw [center_apply_of_mem W hl] at h; exact (W.midpoint_lt_upperEndpoint l).ne h

lemma index_eq_and_carrier_subset_of_mem_of_not_mem_boundary {W W' : Face N M} {y : I^(Fin N)} (hy : y ∈ W.carrier) (hyb : y ∉ W.boundary)
    (hy' : y ∈ W'.carrier) :
    (∀ l ∈ W.free, l ∈ W'.free ∧ W'.index l = W.index l) ∧ W.carrier ⊆ W'.carrier := by
  have hstrict : ∀ l ∈ W.free, W.lowerEndpoint l < (y l : ℝ) ∧ (y l : ℝ) < W.upperEndpoint l := by
    intro l hl
    obtain ⟨h1, h2⟩ := (hy l).1 hl
    refine ⟨lt_of_le_of_ne h1 fun h => hyb ⟨hy, l, hl, Or.inl h.symm⟩,
      lt_of_le_of_ne h2 fun h => hyb ⟨hy, l, hl, Or.inr h⟩⟩
  have hfree : ∀ l ∈ W.free, l ∈ W'.free ∧ W'.index l = W.index l := by
    intro l hl
    obtain ⟨h1, h2⟩ := hstrict l hl
    by_cases hl' : l ∈ W'.free
    · obtain ⟨h1', h2'⟩ := (hy' l).1 hl'
      refine ⟨hl', le_antisymm ?_ ?_⟩
      · exact natCast_le_of_div_lt_succ_div (M := M) (h1'.trans_lt h2)
      · exact natCast_le_of_div_lt_succ_div (M := M) (h1.trans_le h2')
    · exfalso
      have h3 : (y l : ℝ) = W'.lowerEndpoint l := (hy' l).2 hl'
      rw [h3] at h1 h2
      have a1 := natCast_le_of_div_lt_succ_div (M := M) h2
      have a2 : W.index l < W'.index l := by
        have := (div_lt_div_iff_of_pos_right (mesh_pos (M := M))).mp h1
        exact_mod_cast this
      omega
  refine ⟨hfree, fun z hz l => ⟨fun hl' => ?_, fun hl' => ?_⟩⟩
  · by_cases hl : l ∈ W.free
    · obtain ⟨-, hidx⟩ := hfree l hl
      have := (hz l).1 hl
      rw [lowerEndpoint, upperEndpoint] at this
      rw [lowerEndpoint, upperEndpoint, hidx]; exact this
    · have hzl : (z l : ℝ) = (y l : ℝ) := by rw [(hz l).2 hl, ← (hy l).2 hl]
      rw [hzl]; exact (hy' l).1 hl'
  · by_cases hl : l ∈ W.free
    · exact absurd (hfree l hl).1 hl'
    · have hzl : (z l : ℝ) = (y l : ℝ) := by rw [(hz l).2 hl, ← (hy l).2 hl]
      rw [hzl]; exact (hy' l).2 hl'

theorem carrier_subset_of_mem_of_not_mem_boundary {W W' : Face N M} {y : I^(Fin N)} (hy : y ∈ W.carrier)
    (hyb : y ∉ W.boundary) (hy' : y ∈ W'.carrier) : W.carrier ⊆ W'.carrier :=
  (index_eq_and_carrier_subset_of_mem_of_not_mem_boundary hy hyb hy').2

lemma free_subset_of_carrier_subset {W W' : Face N M} (h : W.carrier ⊆ W'.carrier) :
    W.free ⊆ W'.free := fun l hl =>
  ((index_eq_and_carrier_subset_of_mem_of_not_mem_boundary W.center_mem_carrier W.center_not_mem_boundary (h W.center_mem_carrier)).1 l hl).1

theorem dim_le_of_carrier_subset {W W' : Face N M} (h : W.carrier ⊆ W'.carrier) : W.dim ≤ W'.dim :=
  Finset.card_le_card (free_subset_of_carrier_subset h)

theorem eq_of_carrier_eq {W W' : Face N M} (h : W.carrier = W'.carrier) : W = W' := by
  have h1 := index_eq_and_carrier_subset_of_mem_of_not_mem_boundary W.center_mem_carrier W.center_not_mem_boundary (h ▸ W.center_mem_carrier)
  have h2 := index_eq_and_carrier_subset_of_mem_of_not_mem_boundary W'.center_mem_carrier W'.center_not_mem_boundary (h.symm ▸ W'.center_mem_carrier)
  have hfree : W.free = W'.free :=
    Finset.Subset.antisymm (fun l hl => (h1.1 l hl).1) (fun l hl => (h2.1 l hl).1)
  refine ext hfree (funext fun l => ?_)
  by_cases hl : l ∈ W.free
  · exact ((h1.1 l hl).2).symm
  · have hl' : l ∉ W'.free := hfree ▸ hl
    have e1 : (W.center l : ℝ) = W.lowerEndpoint l := center_apply_of_not_mem W hl
    have e2 : (W.center l : ℝ) = W'.lowerEndpoint l := ((h ▸ W.center_mem_carrier : W.center ∈ W'.carrier) l).2 hl'
    rw [e1, lowerEndpoint, lowerEndpoint, div_left_inj' (mesh_pos (M := M)).ne'] at e2
    exact_mod_cast e2

theorem carrier_subset_boundary_of_carrier_subset_of_ne {W W' : Face N M} (h : W.carrier ⊆ W'.carrier) (hne : W ≠ W') :
    W.carrier ⊆ W'.boundary := by
  intro z hz
  by_contra hzb
  exact hne (eq_of_carrier_eq (Set.Subset.antisymm h (carrier_subset_of_mem_of_not_mem_boundary (h hz) hzb hz)))

theorem eq_of_carrier_subset_of_dim_le {W W' : Face N M} (h : W.carrier ⊆ W'.carrier) (hd : W'.dim ≤ W.dim) :
    W = W' := by
  by_contra hne
  have hb : W.center ∈ W'.boundary := carrier_subset_boundary_of_carrier_subset_of_ne h hne W.center_mem_carrier
  obtain ⟨W'', h1, -, h3⟩ := exists_dim_lt_of_mem_boundary hb
  have h4 := dim_le_of_carrier_subset (carrier_subset_of_mem_of_not_mem_boundary W.center_mem_carrier W.center_not_mem_boundary h3)
  omega

theorem exists_dim_eq_and_mem_carrier (y : I^(Fin N)) : ∃ W : Face N M, W.dim = N ∧ y ∈ W.carrier := by
  have hM := NeZero.pos M
  let a : Fin N → ℕ := fun l => min ⌊(M : ℝ) * (y l : ℝ)⌋₊ (M - 1)
  have ha : ∀ l, a l ≤ M - 1 := fun l => min_le_right _ _
  refine ⟨⟨Finset.univ, a, fun l _ => by have := ha l; omega, fun l => by have := ha l; omega⟩,
    by simp [dim], fun l => ⟨fun _ => ?_, fun h => absurd (Finset.mem_univ l) h⟩⟩
  have hy0 : (0 : ℝ) ≤ y l := (y l).2.1
  have hy1 : (y l : ℝ) ≤ 1 := (y l).2.2
  have hfl : (⌊(M : ℝ) * (y l : ℝ)⌋₊ : ℝ) ≤ M * y l := Nat.floor_le (by positivity)
  have hlt : (M : ℝ) * y l < ⌊(M : ℝ) * (y l : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
  simp only [lowerEndpoint, upperEndpoint]
  rw [div_le_iff₀ mesh_pos, le_div_iff₀ mesh_pos]
  by_cases h : ⌊(M : ℝ) * (y l : ℝ)⌋₊ ≤ M - 1
  · have : a l = ⌊(M : ℝ) * (y l : ℝ)⌋₊ := min_eq_left h
    rw [this]; constructor <;> linarith
  · have : a l = M - 1 := min_eq_right (le_of_not_ge h)
    rw [this]
    have hM1 : ((M - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hM1]
    have h' := not_le.mp h
    have : (M : ℝ) - 1 ≤ ⌊(M : ℝ) * (y l : ℝ)⌋₊ := by
      rw [← hM1]; exact_mod_cast h'.le
    constructor <;> nlinarith

def freeCoordEquiv (W : Face N M) {d : ℕ} (hd : W.dim = d) : Fin d ≃ ↥W.free := (W.free.orderIsoOfFin hd).toEquiv

def affineChartFun (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) : I^(Fin N) := fun l =>
  if h : l ∈ W.free then
    ⟨((W.index l : ℝ) + (u ((W.freeCoordEquiv hd).symm ⟨l, h⟩) : ℝ)) / M, by
      have h1 := (u ((W.freeCoordEquiv hd).symm ⟨l, h⟩)).2.1; have h2 := (u ((W.freeCoordEquiv hd).symm ⟨l, h⟩)).2.2
      have h3 : (W.index l : ℝ) + 1 ≤ M := by exact_mod_cast W.index_lt_of_mem_free l h
      constructor
      · exact div_nonneg (by positivity) mesh_pos.le
      · rw [div_le_one mesh_pos]; linarith⟩
  else ⟨W.lowerEndpoint l, by
      constructor
      · rw [lowerEndpoint]; exact div_nonneg (by positivity) mesh_pos.le
      · rw [lowerEndpoint, div_le_one mesh_pos]; exact_mod_cast W.index_le l⟩

lemma affineChartFun_apply_of_mem (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) {l : Fin N} (h : l ∈ W.free) :
    (W.affineChartFun hd u l : ℝ) = ((W.index l : ℝ) + (u ((W.freeCoordEquiv hd).symm ⟨l, h⟩) : ℝ)) / M := by
  simp [affineChartFun, h]

lemma affineChartFun_apply_freeCoordEquiv (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) (j : Fin d) :
    (W.affineChartFun hd u (W.freeCoordEquiv hd j) : ℝ) = ((W.index (W.freeCoordEquiv hd j) : ℝ) + (u j : ℝ)) / M := by
  rw [affineChartFun_apply_of_mem W hd u (W.freeCoordEquiv hd j).2]
  simp

lemma affineChartFun_apply_of_not_mem (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) {l : Fin N} (h : l ∉ W.free) :
    (W.affineChartFun hd u l : ℝ) = W.lowerEndpoint l := by
  simp [affineChartFun, h]

lemma affineChartFun_mem_carrier (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) : W.affineChartFun hd u ∈ W.carrier := fun l =>
  ⟨fun h => by
    rw [affineChartFun_apply_of_mem W hd u h, lowerEndpoint, upperEndpoint]
    have h1 := (u ((W.freeCoordEquiv hd).symm ⟨l, h⟩)).2.1; have h2 := (u ((W.freeCoordEquiv hd).symm ⟨l, h⟩)).2.2
    constructor
    · exact div_le_div_of_nonneg_right (by linarith) mesh_pos.le
    · exact div_le_div_of_nonneg_right (by linarith) mesh_pos.le,
   fun h => affineChartFun_apply_of_not_mem W hd u h⟩

lemma continuous_affineChartFun (W : Face N M) {d : ℕ} (hd : W.dim = d) : Continuous (W.affineChartFun hd) := by
  refine continuous_pi fun l => ?_
  by_cases h : l ∈ W.free
  · simp only [affineChartFun, h, dite_true]
    exact Continuous.subtype_mk ((continuous_const.add
      ((continuous_apply _).subtype_val)).div_const _) _
  · simp only [affineChartFun, h, dite_false]
    exact continuous_const

def clampedInvChart (W : Face N M) {d : ℕ} (hd : W.dim = d) : C(I^(Fin N), I^(Fin d)) where
  toFun y := fun j => Set.projIcc (0 : ℝ) 1 zero_le_one ((M : ℝ) * (y (W.freeCoordEquiv hd j) : ℝ) - W.index (W.freeCoordEquiv hd j))
  continuous_toFun := continuous_pi fun j =>
    continuous_projIcc.comp ((continuous_const.mul (continuous_coord (W.freeCoordEquiv hd j : Fin N))).sub continuous_const)

omit [NeZero M] in
lemma clampedInvChart_apply (W : Face N M) {d : ℕ} (hd : W.dim = d) (y : I^(Fin N)) (j : Fin d) :
    W.clampedInvChart hd y j = Set.projIcc (0 : ℝ) 1 zero_le_one ((M : ℝ) * (y (W.freeCoordEquiv hd j) : ℝ) - W.index (W.freeCoordEquiv hd j)) :=
  rfl

lemma clampedInvChart_affineChartFun (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) : W.clampedInvChart hd (W.affineChartFun hd u) = u := by
  funext j
  rw [clampedInvChart_apply, affineChartFun_apply_freeCoordEquiv, mul_div_cancel₀ _ (mesh_pos (M := M)).ne']
  simp only [add_sub_cancel_left]
  exact Set.projIcc_val zero_le_one (u j)

lemma affineChartFun_clampedInvChart (W : Face N M) {d : ℕ} (hd : W.dim = d) {y : I^(Fin N)} (hy : y ∈ W.carrier) :
    W.affineChartFun hd (W.clampedInvChart hd y) = y := by
  funext l
  apply Subtype.ext
  by_cases h : l ∈ W.free
  · rw [affineChartFun_apply_of_mem W hd _ h, clampedInvChart_apply]
    have he : (W.freeCoordEquiv hd ((W.freeCoordEquiv hd).symm ⟨l, h⟩) : Fin N) = l := by simp
    rw [he]
    obtain ⟨h1, h2⟩ := (hy l).1 h
    rw [lowerEndpoint, div_le_iff₀ mesh_pos] at h1
    rw [upperEndpoint, le_div_iff₀ mesh_pos] at h2
    have hm : (M : ℝ) * (y l : ℝ) - W.index l ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [Set.projIcc_of_mem zero_le_one hm]
    simp only
    rw [add_sub_cancel, mul_div_cancel_left₀ _ (mesh_pos (M := M)).ne']
  · rw [affineChartFun_apply_of_not_mem W hd _ h]; exact ((hy l).2 h).symm

def chartOfDimEq (W : Face N M) {d : ℕ} (hd : W.dim = d) : (I^(Fin d)) ≃ₜ W.carrier where
  toFun u := ⟨W.affineChartFun hd u, W.affineChartFun_mem_carrier hd u⟩
  invFun y := W.clampedInvChart hd y
  left_inv u := W.clampedInvChart_affineChartFun hd u
  right_inv y := Subtype.ext (W.affineChartFun_clampedInvChart hd y.2)
  continuous_toFun := (W.continuous_affineChartFun hd).subtype_mk _
  continuous_invFun := (W.clampedInvChart hd).continuous.comp continuous_subtype_val

@[simp] lemma chartOfDimEq_apply_coe (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) :
    ((W.chartOfDimEq hd u : W.carrier) : I^(Fin N)) = W.affineChartFun hd u := rfl
@[simp] lemma chartOfDimEq_symm_apply (W : Face N M) {d : ℕ} (hd : W.dim = d) (y : W.carrier) :
    (W.chartOfDimEq hd).symm y = W.clampedInvChart hd y := rfl

theorem affineChartFun_mem_boundary_iff (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) :
    W.affineChartFun hd u ∈ W.boundary ↔ u ∈ Cube.boundary (Fin d) := by
  constructor
  · rintro ⟨-, l, hl, h⟩
    refine ⟨(W.freeCoordEquiv hd).symm ⟨l, hl⟩, ?_⟩
    rw [affineChartFun_apply_of_mem W hd u hl, lowerEndpoint, upperEndpoint, div_left_inj' (mesh_pos (M := M)).ne',
      div_left_inj' (mesh_pos (M := M)).ne'] at h
    rcases h with h | h
    · left; exact Subtype.ext (by simpa using h)
    · right; exact Subtype.ext (by simpa using h)
  · rintro ⟨j, h⟩
    refine ⟨W.affineChartFun_mem_carrier hd u, W.freeCoordEquiv hd j, (W.freeCoordEquiv hd j).2, ?_⟩
    rw [affineChartFun_apply_freeCoordEquiv, lowerEndpoint, upperEndpoint]
    rcases h with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp

abbrev chart (W : Face N M) : (I^(Fin W.dim)) ≃ₜ W.carrier := W.chartOfDimEq rfl

theorem chart_mem_boundary_iff (W : Face N M) (u : I^(Fin W.dim)) :
    ((W.chart u : W.carrier) : I^(Fin N)) ∈ W.boundary ↔ u ∈ Cube.boundary (Fin W.dim) :=
  W.affineChartFun_mem_boundary_iff rfl u

lemma clampedInvChart_mem_boundary_iff (W : Face N M) {d : ℕ} (hd : W.dim = d) {y : I^(Fin N)} (hy : y ∈ W.carrier) :
    W.clampedInvChart hd y ∈ Cube.boundary (Fin d) ↔ y ∈ W.boundary := by
  rw [← W.affineChartFun_mem_boundary_iff hd, affineChartFun_clampedInvChart W hd hy]

theorem card_smallCoords_affineChartFun (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) :
    (W.smallCoords (W.affineChartFun hd u)).card = (Finset.univ.filter fun j : Fin d => (u j : ℝ) < 1 / 2).card := by
  symm
  refine Finset.card_bij (fun j _ => (W.freeCoordEquiv hd j : Fin N)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_) (fun l hl => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [smallCoords, Finset.mem_filter, Finset.coe_mem, true_and]
    rw [affineChartFun_apply_freeCoordEquiv]
    simp only [midpoint]
    exact div_lt_div_of_pos_right (by linarith) mesh_pos
  · exact (W.freeCoordEquiv hd).injective (Subtype.ext h)
  · simp only [smallCoords, Finset.mem_filter] at hl
    refine ⟨(W.freeCoordEquiv hd).symm ⟨l, hl.1⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := hl.2
    rw [affineChartFun_apply_of_mem W hd u hl.1] at h
    simp only [midpoint, div_lt_div_iff_of_pos_right (mesh_pos (M := M))] at h
    linarith

theorem card_largeCoords_affineChartFun (W : Face N M) {d : ℕ} (hd : W.dim = d) (u : I^(Fin d)) :
    (W.largeCoords (W.affineChartFun hd u)).card = (Finset.univ.filter fun j : Fin d => 1 / 2 < (u j : ℝ)).card := by
  symm
  refine Finset.card_bij (fun j _ => (W.freeCoordEquiv hd j : Fin N)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_) (fun l hl => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [largeCoords, Finset.mem_filter, Finset.coe_mem, true_and]
    rw [affineChartFun_apply_freeCoordEquiv]
    simp only [midpoint]
    exact div_lt_div_of_pos_right (by linarith) mesh_pos
  · exact (W.freeCoordEquiv hd).injective (Subtype.ext h)
  · simp only [largeCoords, Finset.mem_filter] at hl
    refine ⟨(W.freeCoordEquiv hd).symm ⟨l, hl.1⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := hl.2
    rw [affineChartFun_apply_of_mem W hd u hl.1] at h
    simp only [midpoint, div_lt_div_iff_of_pos_right (mesh_pos (M := M))] at h
    linarith

end Face

theorem exists_pos_forall_image_carrier_subset_or_subset {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = Set.univ) (f : C(I^(Fin N), X)) :
    ∃ M : ℕ, 0 < M ∧ ∀ W : Face N M, f '' W.carrier ⊆ A ∨ f '' W.carrier ⊆ B := by
  let c : Bool → Set (I^(Fin N)) := fun b => if b then f ⁻¹' A else f ⁻¹' B
  have hc : ∀ b, IsOpen (c b) := fun b => by
    cases b
    · exact hB.preimage f.continuous
    · exact hA.preimage f.continuous
  have hcov : (Set.univ : Set (I^(Fin N))) ⊆ ⋃ b, c b := by
    intro y _
    have : f y ∈ A ∪ B := hAB ▸ Set.mem_univ _
    rcases this with h | h
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcov
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine ⟨M + 1, Nat.succ_pos M, fun W => ?_⟩
  haveI : NeZero (M + 1) := ⟨Nat.succ_ne_zero M⟩
  have hball : W.carrier ⊆ Metric.ball W.center δ := by
    intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro l
    rw [Subtype.dist_eq, Real.dist_eq]
    have h1 := Face.lowerEndpoint_le_of_mem hy l
    have h2 := Face.le_upperEndpoint_of_mem_carrier hy l
    have h3 := Face.lowerEndpoint_le_of_mem W.center_mem_carrier l
    have h4 := Face.le_upperEndpoint_of_mem_carrier W.center_mem_carrier l
    have hlen : W.upperEndpoint l - W.lowerEndpoint l = 1 / ((M : ℝ) + 1) := by
      rw [Face.upperEndpoint, Face.lowerEndpoint]; push_cast; field_simp; ring
    have : |(y l : ℝ) - (W.center l : ℝ)| ≤ W.upperEndpoint l - W.lowerEndpoint l := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact this.trans_lt (by rw [hlen]; exact hM)
  obtain ⟨b, hb⟩ := hleb W.center (Set.mem_univ _)
  cases b
  · right; rintro _ ⟨y, hy, rfl⟩; exact hb (hball hy)
  · left; rintro _ ⟨y, hy, rfl⟩; exact hb (hball hy)

end CubicalGrid

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
