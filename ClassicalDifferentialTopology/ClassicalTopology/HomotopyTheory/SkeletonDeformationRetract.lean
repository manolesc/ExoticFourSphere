import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonOpenCells
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Basic

open Set Metric Topology unitInterval

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable {n : ℕ}

def radialProjection (y : Fin n → ℝ) : Fin n → ℝ := ‖y‖⁻¹ • y

lemma norm_radialProjection {y : Fin n → ℝ} (hy : y ≠ 0) : ‖radialProjection y‖ = 1 := by
  rw [radialProjection, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma radialProjection_mem_sphere {y : Fin n → ℝ} (hy : y ≠ 0) : radialProjection y ∈ sphere (0 : Fin n → ℝ) 1 := by
  simp [norm_radialProjection hy]

lemma radialProjection_of_norm_eq_one {y : Fin n → ℝ} (hy : ‖y‖ = 1) : radialProjection y = y := by
  simp [radialProjection, hy]

lemma radialProjection_of_mem_sphere {y : Fin n → ℝ} (hy : y ∈ sphere (0 : Fin n → ℝ) 1) :
    radialProjection y = y :=
  radialProjection_of_norm_eq_one (by simpa using hy)

lemma continuousOn_radialProjection : ContinuousOn (radialProjection (n := n)) {0}ᶜ :=
  ((continuousOn_id.norm).inv₀ fun _ hy => norm_ne_zero_iff.mpr hy).smul continuousOn_id

def radialHomotopy (t : ℝ) (y : Fin n → ℝ) : Fin n → ℝ := (1 - t) • y + t • radialProjection y

lemma radialHomotopy_eq (t : ℝ) (y : Fin n → ℝ) :
    radialHomotopy t y = ((1 - t) + t * ‖y‖⁻¹) • y := by
  rw [radialHomotopy, radialProjection, smul_smul, ← add_smul]

@[simp] lemma radialHomotopy_zero (y : Fin n → ℝ) : radialHomotopy 0 y = y := by simp [radialHomotopy]

@[simp] lemma radialHomotopy_one (y : Fin n → ℝ) : radialHomotopy 1 y = radialProjection y := by
  simp [radialHomotopy]

lemma radialHomotopy_of_norm_eq_one (t : ℝ) {y : Fin n → ℝ} (hy : ‖y‖ = 1) : radialHomotopy t y = y := by
  rw [radialHomotopy, radialProjection_of_norm_eq_one hy, ← add_smul]; ring_nf; simp

lemma radialHomotopy_coeff_pos {t : ℝ} (ht : t ∈ I) {y : Fin n → ℝ} (hy : y ≠ 0) :
    0 < (1 - t) + t * ‖y‖⁻¹ := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ t * ‖y‖⁻¹ := mul_nonneg ht.1 (inv_nonneg.mpr (norm_nonneg _))
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; norm_num
  · have : 0 < t * ‖y‖⁻¹ := mul_pos h (inv_pos.mpr (norm_pos_iff.mpr hy))
    linarith

lemma radialHomotopy_ne_zero {t : ℝ} (ht : t ∈ I) {y : Fin n → ℝ} (hy : y ≠ 0) :
    radialHomotopy t y ≠ 0 := by
  rw [radialHomotopy_eq]
  exact smul_ne_zero (radialHomotopy_coeff_pos ht hy).ne' hy

lemma norm_radialHomotopy {t : ℝ} (ht : t ∈ I) {y : Fin n → ℝ} (hy : y ≠ 0) :
    ‖radialHomotopy t y‖ = (1 - t) * ‖y‖ + t := by
  rw [radialHomotopy_eq, norm_smul, Real.norm_of_nonneg (radialHomotopy_coeff_pos ht hy).le, add_mul,
    mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), mul_one]

lemma radialHomotopy_mem_closedBall {t : ℝ} (ht : t ∈ I) {y : Fin n → ℝ}
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) (hy0 : y ≠ 0) :
    radialHomotopy t y ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, norm_radialHomotopy ht hy0]
  rw [mem_closedBall_zero_iff] at hy
  nlinarith [ht.1, ht.2, norm_nonneg y]

lemma continuousOn_radialHomotopy :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) => radialHomotopy p.1 p.2) (univ ×ˢ {0}ᶜ) := by
  simp only [radialHomotopy]
  refine ((continuous_const.sub continuous_fst).continuousOn.smul continuousOn_snd).add
    (continuousOn_fst.smul (continuousOn_radialProjection.comp continuousOn_snd fun p hp => hp.2))

end

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

open RelCWComplex

lemma map_eq_map_zero_iff {n : ℕ} (i : cell C n) {y : Fin n → ℝ}
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) : map n i y = map n i 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases (mem_closedBall.mp hy).lt_or_eq with hlt | heq
  · have hsrc : y ∈ (map n i).source := by rw [source_eq]; exact mem_ball.mpr hlt
    have h0 : (0 : Fin n → ℝ) ∈ (map n i).source := by rw [source_eq]; simp
    exact (map n i).injOn hsrc h0 h
  · exfalso
    have hfr : map n i y ∈ cellFrontier n i := ⟨y, by simpa using heq, rfl⟩
    have hsk : map n i y ∈ (skeletonLT C n : Set X) := cellFrontier_subset_skeletonLT n i hfr
    have hop : map n i 0 ∈ openCell n i := map_zero_mem_openCell n i
    exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) hsk (h ▸ hop)

lemma map_zero_not_mem_skeletonLT {n : ℕ} (i : cell C n) : map n i 0 ∉ (skeletonLT C n : Set X) :=
  fun h => Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) h (map_zero_mem_openCell n i)

variable (C) in
def skeletonMinusCellCenters (n : ℕ) : Set X :=
  (skeletonLT C (n + 1) : Set X) \ ⋃ i : cell C n, {map n i 0}

lemma skeletonLT_subset_skeletonMinusCellCenters (n : ℕ) :
    (skeletonLT C n : Set X) ⊆ skeletonMinusCellCenters C n := by
  intro x hx
  refine ⟨skeletonLT_mono (by exact_mod_cast Nat.le_succ n) hx, ?_⟩
  simp only [mem_iUnion, mem_singleton_iff, not_exists]
  rintro i rfl
  exact map_zero_not_mem_skeletonLT i hx

lemma skeletonMinusCellCenters_subset_skeletonLT_succ (n : ℕ) : skeletonMinusCellCenters C n ⊆ (skeletonLT C (n + 1) : Set X) :=
  diff_subset

lemma map_zero_not_mem_skeletonMinusCellCenters {n : ℕ} (i : cell C n) :
    map n i 0 ∉ skeletonMinusCellCenters C n := fun h => h.2 (mem_iUnion.mpr ⟨i, rfl⟩)

lemma mem_skeletonMinusCellCenters_iff {n : ℕ} {x : X} :
    x ∈ skeletonMinusCellCenters C n ↔ x ∈ (skeletonLT C n : Set X) ∨
      ∃ (i : cell C n) (y : Fin n → ℝ), y ∈ ball (0 : Fin n → ℝ) 1 ∧ y ≠ 0 ∧ map n i y = x := by
  constructor
  · rintro ⟨hx, hc⟩
    rw [← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      rcases (mem_closedBall.mp hy).lt_or_eq with hlt | heq
      · refine Or.inr ⟨i, y, mem_ball.mpr hlt, ?_, rfl⟩
        rintro rfl
        exact hc (mem_iUnion.mpr ⟨i, rfl⟩)
      · exact Or.inl (cellFrontier_subset_skeletonLT n i ⟨y, by simpa using heq, rfl⟩)
  · rintro (hx | ⟨i, y, hy, hy0, rfl⟩)
    · exact skeletonLT_subset_skeletonMinusCellCenters n hx
    · refine ⟨openCell_subset_skeletonLT n i ⟨y, hy, rfl⟩, ?_⟩
      simp only [mem_iUnion, mem_singleton_iff, not_exists]
      intro j h
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_openCell_of_ne (by simpa using hne))
          ⟨y, hy, rfl⟩ (h ▸ map_zero_mem_openCell n j)
      subst hij
      exact hy0 ((map_eq_map_zero_iff i (ball_subset_closedBall hy)).mp h)

omit [T2Space X] in
lemma eq_of_map_eq_map {n : ℕ} {i j : cell C n} {y y' : Fin n → ℝ}
    (hy : y ∈ ball (0 : Fin n → ℝ) 1) (hy' : y' ∈ ball (0 : Fin n → ℝ) 1)
    (h : map n i y = map n j y') : i = j ∧ y = y' := by
  have hij : i = j := by
    by_contra hne
    have hd := disjoint_openCell_of_ne (C := C) (i := i) (j := j) (by simp [hne])
    exact Set.disjoint_left.mp hd ⟨y, hy, rfl⟩ (by rw [h]; exact ⟨y', hy', rfl⟩)
  subst hij
  refine ⟨rfl, (map n i).injOn ?_ ?_ h⟩ <;> rw [source_eq] <;> assumption

variable (C) in
def radialDeformationFun (n : ℕ) (t : ℝ) (x : X) : X := by
  classical
  exact if h : ∃ (i : cell C n) (y : Fin n → ℝ), y ∈ ball (0 : Fin n → ℝ) 1 ∧ y ≠ 0 ∧ map n i y = x
    then map n h.choose (radialHomotopy t h.choose_spec.choose) else x

omit [T2Space X] in
lemma radialDeformationFun_of_not_exists {n : ℕ} (t : ℝ) {x : X}
    (h : ¬ ∃ (i : cell C n) (y : Fin n → ℝ), y ∈ ball (0 : Fin n → ℝ) 1 ∧ y ≠ 0 ∧ map n i y = x) :
    radialDeformationFun C n t x = x := by
  unfold radialDeformationFun; rw [dif_neg h]

lemma radialDeformationFun_of_mem_skeletonLT {n : ℕ} (t : ℝ) {x : X} (hx : x ∈ (skeletonLT C n : Set X)) :
    radialDeformationFun C n t x = x := by
  apply radialDeformationFun_of_not_exists
  rintro ⟨i, y, hy, -, rfl⟩
  exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell le_rfl) hx ⟨y, hy, rfl⟩

lemma radialDeformationFun_map {n : ℕ} (t : ℝ) (i : cell C n) {y : Fin n → ℝ}
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) (hy0 : y ≠ 0) :
    radialDeformationFun C n t (map n i y) = map n i (radialHomotopy t y) := by
  rcases (mem_closedBall.mp hy).lt_or_eq with hlt | heq
  · have hyb : y ∈ ball (0 : Fin n → ℝ) 1 := mem_ball.mpr hlt
    have h : ∃ (j : cell C n) (y' : Fin n → ℝ), y' ∈ ball (0 : Fin n → ℝ) 1 ∧ y' ≠ 0 ∧
        map n j y' = map n i y := ⟨i, y, hyb, hy0, rfl⟩
    unfold radialDeformationFun; rw [dif_pos h]
    obtain ⟨hij, hyy⟩ := eq_of_map_eq_map h.choose_spec.choose_spec.1 hyb
      h.choose_spec.choose_spec.2.2
    generalize_proofs at *
    revert hij hyy
    generalize h.choose = j, h.choose_spec.choose = y'
    rintro rfl rfl; rfl
  · have hy1 : ‖y‖ = 1 := by simpa using heq
    rw [radialHomotopy_of_norm_eq_one t hy1]
    exact radialDeformationFun_of_mem_skeletonLT t
      (cellFrontier_subset_skeletonLT n i ⟨y, by simpa using heq, rfl⟩)

@[simp] lemma radialDeformationFun_zero {n : ℕ} (x : X) : radialDeformationFun C n 0 x = x := by
  by_cases h : ∃ (i : cell C n) (y : Fin n → ℝ), y ∈ ball (0 : Fin n → ℝ) 1 ∧ y ≠ 0 ∧ map n i y = x
  · obtain ⟨i, y, hy, hy0, rfl⟩ := h
    rw [radialDeformationFun_map 0 i (ball_subset_closedBall hy) hy0, radialHomotopy_zero]
  · exact radialDeformationFun_of_not_exists 0 h

lemma radialDeformationFun_mem_skeletonMinusCellCenters {n : ℕ} {t : ℝ} (ht : t ∈ I) {x : X} (hx : x ∈ skeletonMinusCellCenters C n) :
    radialDeformationFun C n t x ∈ skeletonMinusCellCenters C n := by
  rcases mem_skeletonMinusCellCenters_iff.mp hx with hx' | ⟨i, y, hy, hy0, rfl⟩
  · rwa [radialDeformationFun_of_mem_skeletonLT t hx']
  · rw [radialDeformationFun_map t i (ball_subset_closedBall hy) hy0]
    have hmem := radialHomotopy_mem_closedBall ht (ball_subset_closedBall hy) hy0
    refine ⟨closedCell_subset_skeletonLT n i ⟨_, hmem, rfl⟩, ?_⟩
    simp only [mem_iUnion, mem_singleton_iff, not_exists]
    intro j h
    have hne := radialHomotopy_ne_zero ht hy0
    rcases (mem_closedBall.mp hmem).lt_or_eq with hlt | heq
    · obtain ⟨rfl, h0⟩ := eq_of_map_eq_map (mem_ball.mpr hlt) (by simp) h
      exact hne h0
    · have : map n i (radialHomotopy t y) ∈ (skeletonLT C n : Set X) :=
        cellFrontier_subset_skeletonLT n i ⟨_, by simpa using heq, rfl⟩
      exact map_zero_not_mem_skeletonLT j (h ▸ this)

lemma radialDeformationFun_one_mem_skeletonLT {n : ℕ} {x : X} (hx : x ∈ skeletonMinusCellCenters C n) :
    radialDeformationFun C n 1 x ∈ (skeletonLT C n : Set X) := by
  rcases mem_skeletonMinusCellCenters_iff.mp hx with hx' | ⟨i, y, hy, hy0, rfl⟩
  · rwa [radialDeformationFun_of_mem_skeletonLT 1 hx']
  · rw [radialDeformationFun_map 1 i (ball_subset_closedBall hy) hy0, radialHomotopy_one]
    exact cellFrontier_subset_skeletonLT n i ⟨_, radialProjection_mem_sphere hy0, rfl⟩

section

variable (n : ℕ) (i : cell C n)

def closedBallToClosedCell : closedBall (0 : Fin n → ℝ) 1 → closedCell n i :=
  fun y => ⟨map n i y, mem_image_of_mem _ y.2⟩

omit [T2Space X] in
@[simp] lemma closedBallToClosedCell_coe (y : closedBall (0 : Fin n → ℝ) 1) : (closedBallToClosedCell n i y : X) = map n i y := rfl

omit [T2Space X] in
lemma continuous_closedBallToClosedCell : Continuous (closedBallToClosedCell (C := C) n i) :=
  (continuousOn n i).restrict.subtype_mk _

omit [T2Space X] in
lemma surjective_closedBallToClosedCell : Function.Surjective (closedBallToClosedCell (C := C) n i) := by
  rintro ⟨x, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩

instance instCompactSpaceClosedBall : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)

lemma isQuotientMap_closedBallToClosedCell : IsQuotientMap (closedBallToClosedCell (C := C) n i) :=
  (continuous_closedBallToClosedCell n i).isClosedMap.isQuotientMap (continuous_closedBallToClosedCell n i)
    (surjective_closedBallToClosedCell n i)

def puncturedCell : Set (closedCell n i) := {x | (x : X) ≠ map n i 0}

lemma isOpen_puncturedCell : IsOpen (puncturedCell (C := C) n i) :=
  isOpen_ne_fun continuous_subtype_val continuous_const

lemma mem_preimage_puncturedCell_iff (y : closedBall (0 : Fin n → ℝ) 1) :
    y ∈ closedBallToClosedCell n i ⁻¹' puncturedCell n i ↔ (y : Fin n → ℝ) ≠ 0 := by
  simp only [puncturedCell, preimage_setOf_eq, mem_setOf_eq, closedBallToClosedCell_coe, ne_eq,
    map_eq_map_zero_iff i y.2]

lemma isQuotientMap_closedBallToClosedCell_restrictPreimage :
    IsQuotientMap ((puncturedCell n i).restrictPreimage (closedBallToClosedCell (C := C) n i)) :=
  (isQuotientMap_closedBallToClosedCell n i).restrictPreimage_isOpen (isOpen_puncturedCell n i)

lemma continuous_radialDeformationFun_puncturedCell :
    Continuous (fun p : puncturedCell (C := C) n i × I => radialDeformationFun C n p.2 (p.1 : closedCell n i)) := by
  apply (isQuotientMap_closedBallToClosedCell_restrictPreimage n i).continuous_lift_prod_left
  have hcont : Continuous (fun p : (closedBallToClosedCell n i ⁻¹' puncturedCell n i) × I =>
      map n i (radialHomotopy (p.2 : ℝ) (p.1 : closedBall (0 : Fin n → ℝ) 1))) := by
    refine (continuousOn n i).comp_continuous ?_ ?_
    · refine continuousOn_radialHomotopy.comp_continuous
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))) ?_
      intro p
      exact ⟨mem_univ _, (mem_preimage_puncturedCell_iff n i p.1.1).mp p.1.2⟩
    · intro p
      exact radialHomotopy_mem_closedBall p.2.2 p.1.1.2 ((mem_preimage_puncturedCell_iff n i p.1.1).mp p.1.2)
  convert hcont using 1
  funext p
  exact radialDeformationFun_map _ i p.1.1.2 ((mem_preimage_puncturedCell_iff n i p.1.1).mp p.1.2)

end

section

variable (n : ℕ)

variable (C) in
def inclusionIntoPuncturedSkeleton : C((skeletonLT C n : Set X), skeletonMinusCellCenters C n) :=
  ⟨Set.inclusion (skeletonLT_subset_skeletonMinusCellCenters n), continuous_inclusion _⟩

@[simp] lemma skeletonInclusion_apply_coe (x : (skeletonLT C n : Set X)) : (inclusionIntoPuncturedSkeleton C n x : X) = x := rfl

variable [RelCWComplex.FiniteType C]

lemma continuous_radialDeformationFun_skeletonMinusCellCenters :
    Continuous (fun p : skeletonMinusCellCenters C n × I => radialDeformationFun C n p.2 (p.1 : X)) := by
  let K : Option (cell C n) → Set (skeletonMinusCellCenters C n × I)
    | none => {p | (p.1 : X) ∈ (skeletonLT C n : Set X)}
    | some i => {p | (p.1 : X) ∈ closedCell n i}
  have hval : Continuous (fun p : skeletonMinusCellCenters C n × I => (p.1 : X)) := by fun_prop
  refine LocallyFinite.continuous (f := K) (locallyFinite_of_finite K) ?_ ?_ ?_
  · refine eq_univ_of_forall fun p => ?_
    have hp : (p.1 : X) ∈ (skeletonLT C (n + 1) : Set X) := skeletonMinusCellCenters_subset_skeletonLT_succ n p.1.2
    rw [← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hp
    rcases hp with hp | hp
    · exact mem_iUnion.mpr ⟨none, hp⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨some i, hi⟩
  · rintro (_ | i)
    · exact (skeletonLT C n).closed.preimage hval
    · exact isClosed_closedCell.preimage hval
  · rintro (_ | i)
    · refine (hval.continuousOn).congr ?_
      intro p hp
      exact radialDeformationFun_of_mem_skeletonLT _ hp
    · rw [continuousOn_iff_continuous_restrict]
      have hne : ∀ p : skeletonMinusCellCenters C n × I, (p.1 : X) ≠ map n i 0 := fun p h =>
        map_zero_not_mem_skeletonMinusCellCenters i (h ▸ p.1.2)
      let θ : K (some i) → puncturedCell (C := C) n i × I :=
        fun p => (⟨⟨(p.1.1 : X), p.2⟩, hne p.1⟩, p.1.2)
      have hθ : Continuous θ := by fun_prop
      exact (continuous_radialDeformationFun_puncturedCell n i).comp hθ

variable (C) in
def radialDeformation : C(skeletonMinusCellCenters C n × I, skeletonMinusCellCenters C n) :=
  ⟨fun p => ⟨radialDeformationFun C n p.2 p.1, radialDeformationFun_mem_skeletonMinusCellCenters p.2.2 p.1.2⟩,
    (continuous_radialDeformationFun_skeletonMinusCellCenters n).subtype_mk _⟩

@[simp] lemma radialDeformation_apply_coe (p : skeletonMinusCellCenters C n × I) :
    (radialDeformation C n p : X) = radialDeformationFun C n p.2 p.1 := rfl

variable (C) in
def skeletonRetraction : C(skeletonMinusCellCenters C n, (skeletonLT C n : Set X)) :=
  ⟨fun x => ⟨radialDeformationFun C n 1 x, radialDeformationFun_one_mem_skeletonLT x.2⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_radialDeformationFun_skeletonMinusCellCenters n).comp
      (continuous_id.prodMk (continuous_const (y := (1 : I))))⟩

@[simp] lemma skeletonRetraction_apply_coe (x : skeletonMinusCellCenters C n) :
    (skeletonRetraction C n x : X) = radialDeformationFun C n 1 x := rfl

lemma skeletonRetraction_comp_skeletonInclusion : (skeletonRetraction C n).comp (inclusionIntoPuncturedSkeleton C n) = ContinuousMap.id _ := by
  ext x
  exact radialDeformationFun_of_mem_skeletonLT 1 x.2

variable (C) in
def skeletonDeformation : ContinuousMap.HomotopyRel (ContinuousMap.id (skeletonMinusCellCenters C n))
    ((inclusionIntoPuncturedSkeleton C n).comp (skeletonRetraction C n)) (Subtype.val ⁻¹' (skeletonLT C n : Set X)) where
  toFun p := radialDeformation C n (p.2, p.1)
  continuous_toFun := (radialDeformation C n).continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left x := by ext; simp
  map_one_left x := Subtype.ext rfl
  prop' t x hx := by ext; exact radialDeformationFun_of_mem_skeletonLT _ hx

variable (C) in
def skeletonHomotopyEquiv : ContinuousMap.HomotopyEquiv (skeletonLT C n : Set X) (skeletonMinusCellCenters C n) where
  toFun := inclusionIntoPuncturedSkeleton C n
  invFun := skeletonRetraction C n
  left_inv := by rw [skeletonRetraction_comp_skeletonInclusion]
  right_inv := ⟨(skeletonDeformation C n).toHomotopy.symm⟩

@[simp] lemma skeletonHomotopyEquiv_toFun : (skeletonHomotopyEquiv C n).toFun = inclusionIntoPuncturedSkeleton C n := rfl
@[simp] lemma skeletonHomotopyEquiv_invFun : (skeletonHomotopyEquiv C n).invFun = skeletonRetraction C n := rfl

end

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
