import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ProductCWComplex
import Mathlib.Topology.UnitInterval

open Set Metric Topology unitInterval

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace IntervalCWComplex

@[reducible] def cell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => Empty

def endpoint (b : Bool) : I := if b then 1 else 0

@[simp] lemma endpoint_true : endpoint true = 1 := rfl
@[simp] lemma endpoint_false : endpoint false = 0 := rfl

lemma norm_fin_one_eq_abs (y : Fin 1 → ℝ) : ‖y‖ = |y 0| := by
  have : y = fun _ => y 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [this, pi_norm_const, Real.norm_eq_abs]

def zeroCellMap (b : Bool) : PartialEquiv (Fin 0 → ℝ) I where
  toFun _ := endpoint b
  invFun _ := 0
  source := ball 0 1
  target := {endpoint b}
  map_source' _ _ := rfl
  map_target' _ _ := by simp
  left_inv' y _ := Subsingleton.elim _ _
  right_inv' x hx := (mem_singleton_iff.mp hx).symm

def affineToUnitInterval (r : ℝ) : I := projIcc 0 1 zero_le_one ((r + 1) / 2)

lemma coe_affineToUnitInterval_of_mem {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) : (affineToUnitInterval r : ℝ) = (r + 1) / 2 := by
  rw [affineToUnitInterval, projIcc_of_mem _ ⟨by linarith [hr.1], by linarith [hr.2]⟩]

lemma continuous_affineToUnitInterval : Continuous affineToUnitInterval := continuous_projIcc.comp (by fun_prop)

def oneCellMap : PartialEquiv (Fin 1 → ℝ) I where
  toFun y := affineToUnitInterval (y 0)
  invFun t := fun _ => 2 * (t : ℝ) - 1
  source := ball 0 1
  target := {t | (t : ℝ) ∈ Ioo (0 : ℝ) 1}
  map_source' y hy := by
    rw [mem_ball_zero_iff, norm_fin_one_eq_abs] at hy
    have h := abs_lt.mp hy
    simp only [mem_setOf_eq, coe_affineToUnitInterval_of_mem ⟨h.1.le, h.2.le⟩]
    constructor <;> linarith [h.1, h.2]
  map_target' t ht := by
    rw [mem_ball_zero_iff, norm_fin_one_eq_abs]
    simp only [mem_setOf_eq] at ht
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  left_inv' y hy := by
    rw [mem_ball_zero_iff, norm_fin_one_eq_abs] at hy
    have h := abs_lt.mp hy
    funext i
    rw [Subsingleton.elim i 0, coe_affineToUnitInterval_of_mem ⟨h.1.le, h.2.le⟩]; ring
  right_inv' t ht := by
    simp only [mem_setOf_eq] at ht
    ext
    rw [coe_affineToUnitInterval_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩]; ring

def characteristicMap : (n : ℕ) → cell n → PartialEquiv (Fin n → ℝ) I
  | 0, b => zeroCellMap b
  | 1, _ => oneCellMap
  | _ + 2, e => e.elim

lemma characteristicMap_zero_image_ball (b : Bool) : characteristicMap 0 b '' ball 0 1 = {endpoint b} := by
  have : (ball (0 : Fin 0 → ℝ) 1).Nonempty := ⟨0, by simp⟩
  simpa [characteristicMap, zeroCellMap] using this.image_const (endpoint b)

lemma characteristicMap_zero_image_closedBall (b : Bool) : characteristicMap 0 b '' closedBall 0 1 = {endpoint b} := by
  have : (closedBall (0 : Fin 0 → ℝ) 1).Nonempty := ⟨0, by simp⟩
  simpa [characteristicMap, zeroCellMap] using this.image_const (endpoint b)

lemma characteristicMap_one_image_ball : characteristicMap 1 () '' ball 0 1 = {t : I | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  ext t; constructor
  · rintro ⟨y, hy, rfl⟩; exact oneCellMap.map_source' hy
  · intro ht; exact ⟨_, oneCellMap.map_target' ht, oneCellMap.right_inv' ht⟩

lemma characteristicMap_one_image_closedBall : characteristicMap 1 () '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun t => ?_
  refine ⟨fun _ => 2 * (t : ℝ) - 1, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_fin_one_eq_abs]
    exact abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  · show affineToUnitInterval _ = t
    ext; rw [coe_affineToUnitInterval_of_mem ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]; ring

lemma endpoint_not_mem_Ioo (b : Bool) : endpoint b ∉ {t : I | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  cases b <;> simp

end IntervalCWComplex

open IntervalCWComplex in
instance instCWComplexUnitInterval : CWComplex (univ : Set I) :=
  CWComplex.mkFinite (univ : Set I) IntervalCWComplex.cell IntervalCWComplex.characteristicMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨2, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact inferInstanceAs (IsEmpty Empty)⟩)
    (finite_cell := fun n => match n with
      | 0 => inferInstanceAs (Finite Bool)
      | 1 => inferInstanceAs (Finite Unit)
      | _ + 2 => inferInstanceAs (Finite Empty))
    (source_eq := fun n i => match n, i with
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, e => e.elim)
    (continuousOn := fun n i => match n, i with
      | 0, b => continuousOn_const
      | 1, _ => (continuous_affineToUnitInterval.comp (continuous_apply 0)).continuousOn
      | _ + 2, e => e.elim)
    (continuousOn_symm := fun n i => match n, i with
      | 0, b => continuousOn_const
      | 1, _ => (continuous_pi fun _ => by fun_prop).continuousOn
      | _ + 2, e => e.elim)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      match n, i, m, j with
      | 0, b, 0, b' =>
        have hb : b ≠ b' := by rintro rfl; exact hne rfl
        change Disjoint (IntervalCWComplex.characteristicMap 0 b '' ball 0 1) (IntervalCWComplex.characteristicMap 0 b' '' ball 0 1)
        rw [characteristicMap_zero_image_ball, characteristicMap_zero_image_ball, disjoint_singleton]
        cases b <;> cases b' <;> simp_all
      | 0, b, 1, _ =>
        change Disjoint (IntervalCWComplex.characteristicMap 0 b '' ball 0 1) (IntervalCWComplex.characteristicMap 1 () '' ball 0 1)
        rw [characteristicMap_zero_image_ball, characteristicMap_one_image_ball, disjoint_singleton_left]; exact endpoint_not_mem_Ioo b
      | 1, _, 0, b =>
        change Disjoint (IntervalCWComplex.characteristicMap 1 () '' ball 0 1) (IntervalCWComplex.characteristicMap 0 b '' ball 0 1)
        rw [characteristicMap_zero_image_ball, characteristicMap_one_image_ball, disjoint_singleton_right]; exact endpoint_not_mem_Ioo b
      | 1, (), 1, () => exact (hne rfl).elim
      | _ + 2, e, _, _ => exact e.elim
      | _, _, _ + 2, e => exact e.elim)
    (mapsTo_iff_image_subset := fun n i => match n, i with
      | 0, b => by
        intro y hy
        exfalso
        have : ‖y‖ = 0 := by rw [Subsingleton.elim y 0, norm_zero]
        rw [mem_sphere_zero_iff_norm] at hy
        linarith
      | 1, _ => by
        intro y hy
        rw [mem_sphere_zero_iff_norm, norm_fin_one_eq_abs] at hy
        have h : IntervalCWComplex.characteristicMap 1 () y = endpoint true ∨ IntervalCWComplex.characteristicMap 1 () y = endpoint false := by
          rcases (abs_eq zero_le_one).mp hy with h | h
          · left; show affineToUnitInterval (y 0) = 1; ext; rw [coe_affineToUnitInterval_of_mem ⟨by rw [h]; norm_num, by rw [h]⟩, h]; norm_num
          · right; show affineToUnitInterval (y 0) = 0; ext; rw [coe_affineToUnitInterval_of_mem ⟨by rw [h], by rw [h]; norm_num⟩, h]; norm_num
        rcases h with h | h
        · refine mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr ⟨true, ?_⟩⟩
          rw [characteristicMap_zero_image_closedBall]; exact h
        · refine mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr ⟨false, ?_⟩⟩
          rw [characteristicMap_zero_image_closedBall]; exact h
      | _ + 2, e => e.elim)
    (union' := by
      apply subset_antisymm (subset_univ _)
      intro t _
      exact mem_iUnion₂.mpr ⟨1, (), by rw [characteristicMap_one_image_closedBall]; exact mem_univ _⟩)

instance instRelCWComplexFiniteUnitInterval : RelCWComplex.Finite (univ : Set I) := CWComplex.finite_mkFinite ..

lemma openCell_unitInterval_one (u : Unit) :
    RelCWComplex.openCell (C := (univ : Set I)) 1 u = {t : I | (t : ℝ) ∈ Ioo (0 : ℝ) 1} :=
  IntervalCWComplex.characteristicMap_one_image_ball

lemma openCell_unitInterval_zero (b : Bool) :
    RelCWComplex.openCell (C := (univ : Set I)) 0 b = {IntervalCWComplex.endpoint b} :=
  IntervalCWComplex.characteristicMap_zero_image_ball b

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
