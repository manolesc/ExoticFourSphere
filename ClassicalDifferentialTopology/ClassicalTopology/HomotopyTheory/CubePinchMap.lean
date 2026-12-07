import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyMap
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ClopenPartitionAdditivity
set_option backward.isDefEq.respectTransparency false

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Metric
open scoped unitInterval Topology Topology.Homotopy
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

attribute [local instance] Abelian.hasFiniteBiproducts

structure CubeBox (N : ℕ) where
  center : Fin N → ℝ
  radius : Fin N → ℝ
  radius_pos : ∀ j, 0 < radius j
  center_sub_radius_nonneg : ∀ j, 0 ≤ center j - radius j
  center_add_radius_le_one : ∀ j, center j + radius j ≤ 1

namespace CubeBox

variable {N : ℕ} (B : CubeBox N)

lemma center_mem (j : Fin N) : B.center j ∈ I := ⟨by linarith [B.center_sub_radius_nonneg j, B.radius_pos j], by linarith [B.center_add_radius_le_one j, B.radius_pos j]⟩

def centerPoint : I^ Fin N := fun j => ⟨B.center j, B.center_mem j⟩

def chart (y : I^ Fin N) : Fin N → ℝ := fun j => ((y j : ℝ) - B.center j) / B.radius j

def chartSymm (z : Fin N → ℝ) : I^ Fin N := fun j => Set.projIcc 0 1 zero_le_one (B.center j + B.radius j * z j)

lemma continuous_chart : Continuous B.chart :=
  continuous_pi fun j => ((continuous_subtype_val.comp (continuous_apply j)).sub continuous_const).div_const _

lemma continuous_chartSymm : Continuous B.chartSymm :=
  continuous_pi fun j => continuous_projIcc.comp (continuous_const.add (continuous_const.mul (continuous_apply j)))

@[simp] lemma chart_apply (y : I^ Fin N) (j : Fin N) : B.chart y j = ((y j : ℝ) - B.center j) / B.radius j := rfl

lemma chartSymm_apply_coe {z : Fin N → ℝ} (hz : z ∈ closedBall (0 : Fin N → ℝ) 1) (j : Fin N) :
    ((B.chartSymm z j : I) : ℝ) = B.center j + B.radius j * z j := by
  have hj : |z j| ≤ 1 := by
    have := norm_le_pi_norm z j
    rw [Real.norm_eq_abs] at this
    exact this.trans (mem_closedBall_zero_iff.mp hz)
  rw [abs_le] at hj
  have h1 : 0 ≤ B.center j + B.radius j * z j := by nlinarith [B.center_sub_radius_nonneg j, B.radius_pos j]
  have h2 : B.center j + B.radius j * z j ≤ 1 := by nlinarith [B.center_add_radius_le_one j, B.radius_pos j]
  simp only [chartSymm, Set.coe_projIcc, max_eq_right h1, min_eq_right h2]

@[simp] lemma chartSymm_chart (y : I^ Fin N) : B.chartSymm (B.chart y) = y := by
  funext j
  apply Subtype.ext
  have : B.center j + B.radius j * (((y j : ℝ) - B.center j) / B.radius j) = y j := by
    field_simp [(B.radius_pos j).ne']; ring
  simp only [chartSymm, chart_apply, this, Set.projIcc_val zero_le_one]

lemma chart_chartSymm {z : Fin N → ℝ} (hz : z ∈ closedBall (0 : Fin N → ℝ) 1) : B.chart (B.chartSymm z) = z := by
  funext j
  rw [chart_apply, B.chartSymm_apply_coe hz]
  field_simp [(B.radius_pos j).ne']
  ring

@[simp] lemma chart_centerPoint : B.chart B.centerPoint = 0 := by
  funext j; simp [centerPoint]

lemma chart_eq_zero_iff (y : I^ Fin N) : B.chart y = 0 ↔ y = B.centerPoint := by
  constructor
  · intro h
    rw [← B.chartSymm_chart y, h, ← B.chartSymm_chart B.centerPoint, chart_centerPoint]
  · rintro rfl; exact B.chart_centerPoint

def Mem (y : I^ Fin N) : Prop := B.chart y ∈ closedBall (0 : Fin N → ℝ) 1

lemma mem_iff (y : I^ Fin N) : B.Mem y ↔ ∀ j, |((y j : ℝ) - B.center j) / B.radius j| ≤ 1 := by
  rw [Mem, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs, chart_apply]

lemma abs_div_le_one_iff (j : Fin N) (t : ℝ) :
    |(t - B.center j) / B.radius j| ≤ 1 ↔ B.center j - B.radius j ≤ t ∧ t ≤ B.center j + B.radius j := by
  rw [abs_div, abs_of_pos (B.radius_pos j), div_le_one (B.radius_pos j), abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma abs_div_eq_one_iff (j : Fin N) (t : ℝ) :
    |(t - B.center j) / B.radius j| = 1 ↔ t = B.center j - B.radius j ∨ t = B.center j + B.radius j := by
  rw [abs_div, abs_of_pos (B.radius_pos j), div_eq_one_iff_eq (B.radius_pos j).ne', abs_eq (B.radius_pos j).le]
  constructor <;> rintro (h | h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

lemma exists_eq_of_norm_chart_eq_one {y : I^ Fin N} (h : ‖B.chart y‖ = 1) :
    ∃ j, (y j : ℝ) = B.center j - B.radius j ∨ (y j : ℝ) = B.center j + B.radius j := by
  by_contra hne
  push Not at hne
  have hle : ∀ j, |B.chart y j| ≤ 1 := fun j => by
    have := norm_le_pi_norm (B.chart y) j; rw [Real.norm_eq_abs, h] at this; exact this
  have hlt : ∀ j, ‖B.chart y j‖ < 1 := fun j => by
    rw [Real.norm_eq_abs]
    refine lt_of_le_of_ne (hle j) fun h' => ?_
    rcases (B.abs_div_eq_one_iff j _).mp h' with h' | h'
    · exact (hne j).1 h'
    · exact (hne j).2 h'
  have := (pi_norm_lt_iff zero_lt_one).mpr hlt
  rw [h] at this
  exact lt_irrefl _ this

lemma norm_chart_eq_one_of_mem_of_eq {y : I^ Fin N} (hy : B.Mem y) {j : Fin N}
    (h : (y j : ℝ) = B.center j - B.radius j ∨ (y j : ℝ) = B.center j + B.radius j) : ‖B.chart y‖ = 1 := by
  apply le_antisymm (mem_closedBall_zero_iff.mp hy)
  have := norm_le_pi_norm (B.chart y) j
  rw [Real.norm_eq_abs, chart_apply, (B.abs_div_eq_one_iff j _).mpr h] at this
  exact this

def radialDeformation (t : ℝ) (y : I^ Fin N) : I^ Fin N := B.chartSymm (radialHomotopy t (B.chart y))

lemma continuousOn_radialDeformation :
    ContinuousOn (fun p : ℝ × (I^ Fin N) => B.radialDeformation p.1 p.2) {p | p.2 ≠ B.centerPoint} := by
  refine B.continuous_chartSymm.comp_continuousOn
    (continuousOn_radialHomotopy.comp (continuous_fst.prodMk (B.continuous_chart.comp continuous_snd)).continuousOn
      fun p hp => ⟨mem_univ _, fun h => hp ((B.chart_eq_zero_iff p.2).mp h)⟩)

@[simp] lemma radialDeformation_zero (y : I^ Fin N) : B.radialDeformation 0 y = y := by simp [radialDeformation]

lemma continuous_radialDeformation_comp {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {y : Z → I^ Fin N}
    (ht : Continuous t) (hy : Continuous y) (h : ∀ z, y z ≠ B.centerPoint) :
    Continuous fun z => B.radialDeformation (t z) (y z) :=
  B.continuousOn_radialDeformation.comp_continuous (ht.prodMk hy) fun z => h z

lemma radialDeformation_of_norm_chart_eq_one (t : ℝ) {y : I^ Fin N} (h : ‖B.chart y‖ = 1) : B.radialDeformation t y = y := by
  rw [radialDeformation, radialHomotopy_of_norm_eq_one t h, chartSymm_chart]

lemma chart_ne_zero {y : I^ Fin N} (hy0 : y ≠ B.centerPoint) : B.chart y ≠ 0 := fun h => hy0 ((B.chart_eq_zero_iff y).mp h)

variable {t : ℝ} (ht : t ∈ I) {y : I^ Fin N} (hy : B.Mem y) (hy0 : y ≠ B.centerPoint)
include ht hy hy0

lemma radialHomotopy_chart_mem_closedBall : radialHomotopy t (B.chart y) ∈ closedBall (0 : Fin N → ℝ) 1 :=
  radialHomotopy_mem_closedBall ht hy (B.chart_ne_zero hy0)

lemma chart_radialDeformation : B.chart (B.radialDeformation t y) = radialHomotopy t (B.chart y) := B.chart_chartSymm (B.radialHomotopy_chart_mem_closedBall ht hy hy0)

lemma radialDeformation_mem : B.Mem (B.radialDeformation t y) := by
  rw [Mem, B.chart_radialDeformation ht hy hy0]; exact B.radialHomotopy_chart_mem_closedBall ht hy hy0

lemma radialDeformation_ne_centerPoint : B.radialDeformation t y ≠ B.centerPoint := by
  rw [Ne, ← B.chart_eq_zero_iff, B.chart_radialDeformation ht hy hy0]
  exact radialHomotopy_ne_zero ht (B.chart_ne_zero hy0)

omit ht in
lemma norm_chart_radialDeformation_one : ‖B.chart (B.radialDeformation 1 y)‖ = 1 := by
  rw [B.chart_radialDeformation ⟨zero_le_one, le_rfl⟩ hy hy0, radialHomotopy_one, norm_radialProjection (B.chart_ne_zero hy0)]

end CubeBox

section

variable (N : ℕ) (i : Fin N)

def middleSlice : Set (I^ Fin N) := {y | (y i : ℝ) = 2⁻¹}

def boundaryUnionMiddleSlice : Set (I^ Fin N) := Cube.boundary (Fin N) ∪ middleSlice N i

lemma boundary_subset_boundaryUnionMiddleSlice : Cube.boundary (Fin N) ⊆ boundaryUnionMiddleSlice N i := subset_union_left

lemma isClosed_middleSlice : IsClosed (middleSlice N i) :=
  isClosed_eq (continuous_subtype_val.comp (continuous_apply i)) continuous_const

lemma isClosed_boundaryUnionMiddleSlice : IsClosed (boundaryUnionMiddleSlice N i) := (isClosed_cube_boundary N).union (isClosed_middleSlice N i)

def leftHalfBox : CubeBox N where
  center j := if j = i then 4⁻¹ else 2⁻¹
  radius j := if j = i then 4⁻¹ else 2⁻¹
  radius_pos j := by split_ifs <;> norm_num
  center_sub_radius_nonneg j := by split_ifs <;> norm_num
  center_add_radius_le_one j := by split_ifs <;> norm_num

def rightHalfBox : CubeBox N where
  center j := if j = i then 3 / 4 else 2⁻¹
  radius j := if j = i then 4⁻¹ else 2⁻¹
  radius_pos j := by split_ifs <;> norm_num
  center_sub_radius_nonneg j := by split_ifs <;> norm_num
  center_add_radius_le_one j := by split_ifs <;> norm_num

@[simp] lemma leftHalfBox_center_self : (leftHalfBox N i).center i = 4⁻¹ := if_pos rfl
@[simp] lemma leftHalfBox_radius_self : (leftHalfBox N i).radius i = 4⁻¹ := if_pos rfl
lemma leftHalfBox_center_of_ne {j : Fin N} (h : j ≠ i) : (leftHalfBox N i).center j = 2⁻¹ := if_neg h
lemma leftHalfBox_radius_of_ne {j : Fin N} (h : j ≠ i) : (leftHalfBox N i).radius j = 2⁻¹ := if_neg h
@[simp] lemma rightHalfBox_center_self : (rightHalfBox N i).center i = 3 / 4 := if_pos rfl
@[simp] lemma rightHalfBox_radius_self : (rightHalfBox N i).radius i = 4⁻¹ := if_pos rfl
lemma rightHalfBox_center_of_ne {j : Fin N} (h : j ≠ i) : (rightHalfBox N i).center j = 2⁻¹ := if_neg h
lemma rightHalfBox_radius_of_ne {j : Fin N} (h : j ≠ i) : (rightHalfBox N i).radius j = 2⁻¹ := if_neg h

lemma leftHalfBox_mem_iff (y : I^ Fin N) : (leftHalfBox N i).Mem y ↔ (y i : ℝ) ≤ 2⁻¹ := by
  rw [CubeBox.mem_iff]
  constructor
  · intro h
    have := ((leftHalfBox N i).abs_div_le_one_iff i _).mp (h i)
    rw [leftHalfBox_center_self, leftHalfBox_radius_self] at this
    linarith [this.2]
  · intro h j
    rw [(leftHalfBox N i).abs_div_le_one_iff]
    by_cases hj : j = i
    · subst hj; rw [leftHalfBox_center_self, leftHalfBox_radius_self]; constructor <;> linarith [(y j).2.1]
    · rw [leftHalfBox_center_of_ne N i hj, leftHalfBox_radius_of_ne N i hj]; constructor <;> linarith [(y j).2.1, (y j).2.2]

lemma rightHalfBox_mem_iff (y : I^ Fin N) : (rightHalfBox N i).Mem y ↔ 2⁻¹ ≤ (y i : ℝ) := by
  rw [CubeBox.mem_iff]
  constructor
  · intro h
    have := ((rightHalfBox N i).abs_div_le_one_iff i _).mp (h i)
    rw [rightHalfBox_center_self, rightHalfBox_radius_self] at this
    linarith [this.1]
  · intro h j
    rw [(rightHalfBox N i).abs_div_le_one_iff]
    by_cases hj : j = i
    · subst hj; rw [rightHalfBox_center_self, rightHalfBox_radius_self]; constructor <;> linarith [(y j).2.2]
    · rw [rightHalfBox_center_of_ne N i hj, rightHalfBox_radius_of_ne N i hj]; constructor <;> linarith [(y j).2.1, (y j).2.2]

lemma norm_leftHalfBox_chart_eq_one {y : I^ Fin N} (hy : (y i : ℝ) ≤ 2⁻¹) (hK : y ∈ boundaryUnionMiddleSlice N i) :
    ‖(leftHalfBox N i).chart y‖ = 1 := by
  have hm := (leftHalfBox_mem_iff N i y).mpr hy
  rcases hK with ⟨j, hj | hj⟩ | hw
  · refine (leftHalfBox N i).norm_chart_eq_one_of_mem_of_eq hm (j := j) (Or.inl ?_)
    have hj' : ((y j : I) : ℝ) = 0 := by rw [hj]; rfl
    by_cases h : j = i
    · subst h; rw [hj', leftHalfBox_center_self, leftHalfBox_radius_self]; norm_num
    · rw [hj', leftHalfBox_center_of_ne N i h, leftHalfBox_radius_of_ne N i h]; norm_num
  · have hj' : ((y j : I) : ℝ) = 1 := by rw [hj]; rfl
    by_cases h : j = i
    · subst h; linarith
    · refine (leftHalfBox N i).norm_chart_eq_one_of_mem_of_eq hm (j := j) (Or.inr ?_)
      rw [hj', leftHalfBox_center_of_ne N i h, leftHalfBox_radius_of_ne N i h]; norm_num
  · refine (leftHalfBox N i).norm_chart_eq_one_of_mem_of_eq hm (j := i) (Or.inr ?_)
    rw [leftHalfBox_center_self, leftHalfBox_radius_self, show ((y i : I) : ℝ) = 2⁻¹ from hw]; norm_num

lemma norm_rightHalfBox_chart_eq_one {y : I^ Fin N} (hy : 2⁻¹ ≤ (y i : ℝ)) (hK : y ∈ boundaryUnionMiddleSlice N i) :
    ‖(rightHalfBox N i).chart y‖ = 1 := by
  have hm := (rightHalfBox_mem_iff N i y).mpr hy
  rcases hK with ⟨j, hj | hj⟩ | hw
  · have hj' : ((y j : I) : ℝ) = 0 := by rw [hj]; rfl
    by_cases h : j = i
    · subst h; linarith
    · refine (rightHalfBox N i).norm_chart_eq_one_of_mem_of_eq hm (j := j) (Or.inl ?_)
      rw [hj', rightHalfBox_center_of_ne N i h, rightHalfBox_radius_of_ne N i h]; norm_num
  · have hj' : ((y j : I) : ℝ) = 1 := by rw [hj]; rfl
    refine (rightHalfBox N i).norm_chart_eq_one_of_mem_of_eq hm (j := j) (Or.inr ?_)
    by_cases h : j = i
    · subst h; rw [hj', rightHalfBox_center_self, rightHalfBox_radius_self]; norm_num
    · rw [hj', rightHalfBox_center_of_ne N i h, rightHalfBox_radius_of_ne N i h]; norm_num
  · refine (rightHalfBox N i).norm_chart_eq_one_of_mem_of_eq hm (j := i) (Or.inl ?_)
    rw [rightHalfBox_center_self, rightHalfBox_radius_self, show ((y i : I) : ℝ) = 2⁻¹ from hw]; norm_num

lemma mem_boundaryUnionMiddleSlice_of_norm_leftHalfBox_chart {y : I^ Fin N} (h : ‖(leftHalfBox N i).chart y‖ = 1) : y ∈ boundaryUnionMiddleSlice N i := by
  obtain ⟨j, hj⟩ := (leftHalfBox N i).exists_eq_of_norm_chart_eq_one h
  by_cases hji : j = i
  · subst hji
    rw [leftHalfBox_center_self, leftHalfBox_radius_self] at hj
    rcases hj with hj | hj
    · exact Or.inl ⟨j, Or.inl (Subtype.ext (by rw [hj]; norm_num))⟩
    · exact Or.inr (by rw [middleSlice, mem_setOf_eq, hj]; norm_num)
  · rw [leftHalfBox_center_of_ne N i hji, leftHalfBox_radius_of_ne N i hji] at hj
    rcases hj with hj | hj
    · exact Or.inl ⟨j, Or.inl (Subtype.ext (by rw [hj]; norm_num))⟩
    · exact Or.inl ⟨j, Or.inr (Subtype.ext (by rw [hj]; norm_num))⟩

lemma mem_boundaryUnionMiddleSlice_of_norm_rightHalfBox_chart {y : I^ Fin N} (h : ‖(rightHalfBox N i).chart y‖ = 1) : y ∈ boundaryUnionMiddleSlice N i := by
  obtain ⟨j, hj⟩ := (rightHalfBox N i).exists_eq_of_norm_chart_eq_one h
  by_cases hji : j = i
  · subst hji
    rw [rightHalfBox_center_self, rightHalfBox_radius_self] at hj
    rcases hj with hj | hj
    · exact Or.inr (by rw [middleSlice, mem_setOf_eq, hj]; norm_num)
    · exact Or.inl ⟨j, Or.inr (Subtype.ext (by rw [hj]; norm_num))⟩
  · rw [rightHalfBox_center_of_ne N i hji, rightHalfBox_radius_of_ne N i hji] at hj
    rcases hj with hj | hj
    · exact Or.inl ⟨j, Or.inl (Subtype.ext (by rw [hj]; norm_num))⟩
    · exact Or.inl ⟨j, Or.inr (Subtype.ext (by rw [hj]; norm_num))⟩

abbrev leftHalfCenter : I^ Fin N := (leftHalfBox N i).centerPoint
abbrev rightHalfCenter : I^ Fin N := (rightHalfBox N i).centerPoint

@[simp] lemma leftHalfCenter_apply_self : ((leftHalfCenter N i i : I) : ℝ) = 4⁻¹ := leftHalfBox_center_self N i
@[simp] lemma rightHalfCenter_apply_self : ((rightHalfCenter N i i : I) : ℝ) = 3 / 4 := rightHalfBox_center_self N i

lemma leftHalfCenter_notMem_boundaryUnionMiddleSlice : leftHalfCenter N i ∉ boundaryUnionMiddleSlice N i := by
  intro h
  have := norm_leftHalfBox_chart_eq_one N i (by rw [leftHalfCenter_apply_self]; norm_num) h
  rw [CubeBox.chart_centerPoint, norm_zero] at this
  exact zero_ne_one this

lemma rightHalfCenter_notMem_boundaryUnionMiddleSlice : rightHalfCenter N i ∉ boundaryUnionMiddleSlice N i := by
  intro h
  have := norm_rightHalfBox_chart_eq_one N i (by rw [rightHalfCenter_apply_self]; norm_num) h
  rw [CubeBox.chart_centerPoint, norm_zero] at this
  exact zero_ne_one this

def complHalfCenters : Set (I^ Fin N) := {leftHalfCenter N i, rightHalfCenter N i}ᶜ

lemma isOpen_complHalfCenters : IsOpen (complHalfCenters N i) := (Set.toFinite _).isClosed.isOpen_compl

lemma mem_complHalfCenters_iff (y : I^ Fin N) : y ∈ complHalfCenters N i ↔ y ≠ leftHalfCenter N i ∧ y ≠ rightHalfCenter N i := by
  simp [complHalfCenters]

lemma boundaryUnionMiddleSlice_subset_complHalfCenters : boundaryUnionMiddleSlice N i ⊆ complHalfCenters N i := fun y hy =>
  (mem_complHalfCenters_iff N i y).mpr ⟨fun h => leftHalfCenter_notMem_boundaryUnionMiddleSlice N i (h ▸ hy), fun h => rightHalfCenter_notMem_boundaryUnionMiddleSlice N i (h ▸ hy)⟩

def gluedRadialDeformation (t : ℝ) (y : I^ Fin N) : I^ Fin N :=
  if (y i : ℝ) ≤ 2⁻¹ then (leftHalfBox N i).radialDeformation t y else (rightHalfBox N i).radialDeformation t y

lemma gluedRadialDeformation_of_mem_boundaryUnionMiddleSlice (t : ℝ) {y : I^ Fin N} (hy : y ∈ boundaryUnionMiddleSlice N i) : gluedRadialDeformation N i t y = y := by
  unfold gluedRadialDeformation
  split_ifs with h
  · exact (leftHalfBox N i).radialDeformation_of_norm_chart_eq_one t (norm_leftHalfBox_chart_eq_one N i h hy)
  · exact (rightHalfBox N i).radialDeformation_of_norm_chart_eq_one t (norm_rightHalfBox_chart_eq_one N i (le_of_lt (not_le.mp h)) hy)

@[simp] lemma gluedRadialDeformation_zero (y : I^ Fin N) : gluedRadialDeformation N i 0 y = y := by
  unfold gluedRadialDeformation; split_ifs <;> simp

lemma continuous_gluedRadialDeformation : Continuous fun p : I × ↥(complHalfCenters N i) => gluedRadialDeformation N i p.1 p.2.1 := by
  have hmem : ∀ p : I × ↥(complHalfCenters N i), p.2.1 ≠ leftHalfCenter N i ∧ p.2.1 ≠ rightHalfCenter N i :=
    fun p => (mem_complHalfCenters_iff N i _).mp p.2.2
  have hL : Continuous fun p : I × ↥(complHalfCenters N i) => (leftHalfBox N i).radialDeformation p.1 p.2.1 :=
    (leftHalfBox N i).continuous_radialDeformation_comp (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) fun p => (hmem p).1
  have hR : Continuous fun p : I × ↥(complHalfCenters N i) => (rightHalfBox N i).radialDeformation p.1 p.2.1 :=
    (rightHalfBox N i).continuous_radialDeformation_comp (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) fun p => (hmem p).2
  simp only [gluedRadialDeformation]
  refine continuous_if_le (f := fun p : I × ↥(complHalfCenters N i) => ((p.2.1 i : I) : ℝ)) (g := fun _ => (2⁻¹ : ℝ))
    ?_ continuous_const hL.continuousOn hR.continuousOn ?_
  · exact continuous_subtype_val.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  · rintro ⟨t, y⟩ h
    have h' : ((y.1 i : I) : ℝ) = 2⁻¹ := h
    exact ((leftHalfBox N i).radialDeformation_of_norm_chart_eq_one _ (norm_leftHalfBox_chart_eq_one N i h'.le (Or.inr h'))).trans
      ((rightHalfBox N i).radialDeformation_of_norm_chart_eq_one _ (norm_rightHalfBox_chart_eq_one N i h'.ge (Or.inr h'))).symm

lemma gluedRadialDeformation_mem_complHalfCenters {t : ℝ} (ht : t ∈ I) {y : I^ Fin N} (hy : y ∈ complHalfCenters N i) : gluedRadialDeformation N i t y ∈ complHalfCenters N i := by
  obtain ⟨hyL, hyR⟩ := (mem_complHalfCenters_iff N i y).mp hy
  rw [mem_complHalfCenters_iff]
  unfold gluedRadialDeformation
  split_ifs with h
  · have hm := (leftHalfBox_mem_iff N i y).mpr h
    refine ⟨(leftHalfBox N i).radialDeformation_ne_centerPoint ht hm hyL, fun hc => ?_⟩
    have h1 := (leftHalfBox_mem_iff N i _).mp ((leftHalfBox N i).radialDeformation_mem ht hm hyL)
    rw [hc] at h1
    change ((rightHalfCenter N i i : I) : ℝ) ≤ 2⁻¹ at h1
    rw [rightHalfCenter_apply_self] at h1
    norm_num at h1
  · have hm := (rightHalfBox_mem_iff N i y).mpr (le_of_lt (not_le.mp h))
    refine ⟨fun hc => ?_, (rightHalfBox N i).radialDeformation_ne_centerPoint ht hm hyR⟩
    have h1 := (rightHalfBox_mem_iff N i _).mp ((rightHalfBox N i).radialDeformation_mem ht hm hyR)
    rw [hc] at h1
    change 2⁻¹ ≤ ((leftHalfCenter N i i : I) : ℝ) at h1
    rw [leftHalfCenter_apply_self] at h1
    norm_num at h1

lemma gluedRadialDeformation_one_mem_boundaryUnionMiddleSlice {y : I^ Fin N} (hy : y ∈ complHalfCenters N i) : gluedRadialDeformation N i 1 y ∈ boundaryUnionMiddleSlice N i := by
  obtain ⟨hyL, hyR⟩ := (mem_complHalfCenters_iff N i y).mp hy
  unfold gluedRadialDeformation
  split_ifs with h
  · exact mem_boundaryUnionMiddleSlice_of_norm_leftHalfBox_chart N i ((leftHalfBox N i).norm_chart_radialDeformation_one ((leftHalfBox_mem_iff N i y).mpr h) hyL)
  · exact mem_boundaryUnionMiddleSlice_of_norm_rightHalfBox_chart N i
      ((rightHalfBox N i).norm_chart_radialDeformation_one ((rightHalfBox_mem_iff N i y).mpr (le_of_lt (not_le.mp h))) hyR)

lemma continuous_gluedRadialDeformation_one : Continuous fun y : ↥(complHalfCenters N i) => gluedRadialDeformation N i 1 y.1 :=
  (continuous_gluedRadialDeformation N i).comp ((continuous_const (y := (1 : I))).prodMk continuous_id)

def boundaryMidplaneRetraction : C(↥(complHalfCenters N i), ↥(boundaryUnionMiddleSlice N i)) :=
  ⟨fun y => ⟨gluedRadialDeformation N i 1 y.1, gluedRadialDeformation_one_mem_boundaryUnionMiddleSlice N i y.2⟩, (continuous_gluedRadialDeformation_one N i).subtype_mk _⟩

def boundaryMidplaneInclusion : C(↥(boundaryUnionMiddleSlice N i), ↥(complHalfCenters N i)) := ⟨Set.inclusion (boundaryUnionMiddleSlice_subset_complHalfCenters N i), continuous_inclusion _⟩

lemma boundaryMidplaneRetraction_comp_boundaryMidplaneInclusion : (boundaryMidplaneRetraction N i).comp (boundaryMidplaneInclusion N i) = ContinuousMap.id _ := by
  ext y : 1
  exact Subtype.ext (gluedRadialDeformation_of_mem_boundaryUnionMiddleSlice N i 1 y.2)

def boundaryMidplaneRetractionHomotopy : ContinuousMap.Homotopy ((boundaryMidplaneInclusion N i).comp (boundaryMidplaneRetraction N i)) (ContinuousMap.id _) where
  toFun p := ⟨gluedRadialDeformation N i (unitInterval.symm p.1 : ℝ) p.2.1,
    gluedRadialDeformation_mem_complHalfCenters N i (unitInterval.symm p.1).2 p.2.2⟩
  continuous_toFun := ((continuous_gluedRadialDeformation N i).comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  map_zero_left y := by
    apply Subtype.ext
    change gluedRadialDeformation N i (unitInterval.symm 0 : ℝ) y.1 = gluedRadialDeformation N i 1 y.1
    rw [unitInterval.symm_zero]; rfl
  map_one_left y := by
    apply Subtype.ext
    change gluedRadialDeformation N i (unitInterval.symm 1 : ℝ) y.1 = y.1
    rw [unitInterval.symm_one]
    exact gluedRadialDeformation_zero N i y.1

def boundaryMidplaneHomotopyEquiv : ContinuousMap.HomotopyEquiv ↥(boundaryUnionMiddleSlice N i) ↥(complHalfCenters N i) where
  toFun := boundaryMidplaneInclusion N i
  invFun := boundaryMidplaneRetraction N i
  left_inv := by rw [boundaryMidplaneRetraction_comp_boundaryMidplaneInclusion]
  right_inv := ⟨boundaryMidplaneRetractionHomotopy N i⟩

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isIso_singularHomologyMap_inclusion_complHalfCenters (k : ℕ) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := cubeTopCat N) (boundaryUnionMiddleSlice_subset_complHalfCenters N i)) k) :=
  isIso_singularHomologyMap_inclusion_of_homotopyEquiv C R (Y := cubeTopCat N) (boundaryUnionMiddleSlice_subset_complHalfCenters N i)
    (boundaryMidplaneHomotopyEquiv N i) (fun _ => rfl) k

end

section

variable (N : ℕ) (i : Fin N)

lemma div_two_mem_unitInterval (t : I) : (t : ℝ) / 2 ∈ I := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
lemma one_add_div_two_mem_unitInterval (t : I) : (1 + (t : ℝ)) / 2 ∈ I := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

def leftHalfEmbedding : C(I^ Fin N, I^ Fin N) :=
  ⟨fun y => Function.update y i ⟨(y i : ℝ) / 2, div_two_mem_unitInterval (y i)⟩,
    continuous_id.update i ((continuous_subtype_val.comp (continuous_apply i)).div_const _ |>.subtype_mk _)⟩

def rightHalfEmbedding : C(I^ Fin N, I^ Fin N) :=
  ⟨fun y => Function.update y i ⟨(1 + (y i : ℝ)) / 2, one_add_div_two_mem_unitInterval (y i)⟩,
    continuous_id.update i ((continuous_const.add (continuous_subtype_val.comp (continuous_apply i))).div_const _
      |>.subtype_mk _)⟩

def leftCollapse : C(I^ Fin N, I^ Fin N) :=
  ⟨fun y => Function.update y i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y i : ℝ))),
    continuous_id.update i (continuous_projIcc.comp (continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply i))))⟩

def rightCollapse : C(I^ Fin N, I^ Fin N) :=
  ⟨fun y => Function.update y i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y i : ℝ) - 1)),
    continuous_id.update i (continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const))⟩

@[simp] lemma leftHalfEmbedding_apply_self (y : I^ Fin N) : ((leftHalfEmbedding N i y i : I) : ℝ) = (y i : ℝ) / 2 := by simp [leftHalfEmbedding]
@[simp] lemma rightHalfEmbedding_apply_self (y : I^ Fin N) : ((rightHalfEmbedding N i y i : I) : ℝ) = (1 + (y i : ℝ)) / 2 := by simp [rightHalfEmbedding]
@[simp] lemma leftHalfEmbedding_apply_of_ne (y : I^ Fin N) {j : Fin N} (h : j ≠ i) : leftHalfEmbedding N i y j = y j := by simp [leftHalfEmbedding, h]
@[simp] lemma rightHalfEmbedding_apply_of_ne (y : I^ Fin N) {j : Fin N} (h : j ≠ i) : rightHalfEmbedding N i y j = y j := by simp [rightHalfEmbedding, h]
@[simp] lemma leftCollapse_apply_of_ne (y : I^ Fin N) {j : Fin N} (h : j ≠ i) : leftCollapse N i y j = y j := by simp [leftCollapse, h]
@[simp] lemma rightCollapse_apply_of_ne (y : I^ Fin N) {j : Fin N} (h : j ≠ i) : rightCollapse N i y j = y j := by simp [rightCollapse, h]
lemma leftCollapse_apply_self (y : I^ Fin N) : leftCollapse N i y i = Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y i : ℝ)) := by simp [leftCollapse]
lemma rightCollapse_apply_self (y : I^ Fin N) : rightCollapse N i y i = Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (y i : ℝ) - 1) := by simp [rightCollapse]

lemma leftCollapse_leftHalfEmbedding (y : I^ Fin N) : leftCollapse N i (leftHalfEmbedding N i y) = y := by
  funext j
  by_cases h : j = i
  · subst h
    rw [leftCollapse_apply_self]
    apply Subtype.ext
    rw [leftHalfEmbedding_apply_self, show (2 : ℝ) * ((y j : ℝ) / 2) = y j by ring, Set.projIcc_val zero_le_one]
  · rw [leftCollapse_apply_of_ne N i _ h, leftHalfEmbedding_apply_of_ne N i _ h]

lemma rightCollapse_rightHalfEmbedding (y : I^ Fin N) : rightCollapse N i (rightHalfEmbedding N i y) = y := by
  funext j
  by_cases h : j = i
  · subst h
    rw [rightCollapse_apply_self]
    apply Subtype.ext
    rw [rightHalfEmbedding_apply_self, show (2 : ℝ) * ((1 + (y j : ℝ)) / 2) - 1 = y j by ring, Set.projIcc_val zero_le_one]
  · rw [rightCollapse_apply_of_ne N i _ h, rightHalfEmbedding_apply_of_ne N i _ h]

lemma leftCollapse_rightHalfEmbedding (y : I^ Fin N) : leftCollapse N i (rightHalfEmbedding N i y) = Function.update y i 1 := by
  funext j
  by_cases h : j = i
  · subst h
    rw [leftCollapse_apply_self, Function.update_self, rightHalfEmbedding_apply_self]
    exact Set.projIcc_of_right_le zero_le_one (by linarith [(y j).2.1])
  · rw [leftCollapse_apply_of_ne N i _ h, rightHalfEmbedding_apply_of_ne N i _ h, Function.update_of_ne h]

lemma rightCollapse_leftHalfEmbedding (y : I^ Fin N) : rightCollapse N i (leftHalfEmbedding N i y) = Function.update y i 0 := by
  funext j
  by_cases h : j = i
  · subst h
    rw [rightCollapse_apply_self, Function.update_self, leftHalfEmbedding_apply_self]
    exact Set.projIcc_of_le_left zero_le_one (by linarith [(y j).2.2])
  · rw [rightCollapse_apply_of_ne N i _ h, leftHalfEmbedding_apply_of_ne N i _ h, Function.update_of_ne h]

lemma update_mem_boundary (y : I^ Fin N) {v : I} (hv : v = 0 ∨ v = 1) : Function.update y i v ∈ Cube.boundary (Fin N) :=
  ⟨i, by rw [Function.update_self]; exact hv⟩

lemma mem_boundary_of_apply_eq_of_eq_zero_or_one {y z : I^ Fin N} {j : Fin N} (hzy : z j = y j)
    (h : y j = 0 ∨ y j = 1) : z ∈ Cube.boundary (Fin N) := ⟨j, by rw [hzy]; exact h⟩

lemma leftHalfEmbedding_mapsTo_boundaryUnionMiddleSlice : MapsTo (leftHalfEmbedding N i) (Cube.boundary (Fin N)) (boundaryUnionMiddleSlice N i) := by
  rintro y ⟨j, hj⟩
  by_cases h : j = i
  · subst h
    rcases hj with hj | hj
    · left; exact ⟨j, Or.inl (Subtype.ext (by rw [leftHalfEmbedding_apply_self, hj]; norm_num))⟩
    · right; change ((leftHalfEmbedding N j y j : I) : ℝ) = 2⁻¹; rw [leftHalfEmbedding_apply_self, hj]; norm_num
  · left; exact mem_boundary_of_apply_eq_of_eq_zero_or_one N (leftHalfEmbedding_apply_of_ne N i y h) hj

lemma rightHalfEmbedding_mapsTo_boundaryUnionMiddleSlice : MapsTo (rightHalfEmbedding N i) (Cube.boundary (Fin N)) (boundaryUnionMiddleSlice N i) := by
  rintro y ⟨j, hj⟩
  by_cases h : j = i
  · subst h
    rcases hj with hj | hj
    · right; change ((rightHalfEmbedding N j y j : I) : ℝ) = 2⁻¹; rw [rightHalfEmbedding_apply_self, hj]; norm_num
    · left; exact ⟨j, Or.inr (Subtype.ext (by rw [rightHalfEmbedding_apply_self, hj]; norm_num))⟩
  · left; exact mem_boundary_of_apply_eq_of_eq_zero_or_one N (rightHalfEmbedding_apply_of_ne N i y h) hj

lemma leftCollapse_boundaryUnionMiddleSlice_mapsTo_boundary : MapsTo (leftCollapse N i) (boundaryUnionMiddleSlice N i) (Cube.boundary (Fin N)) := by
  rintro y (⟨j, hj⟩ | hw)
  · by_cases h : j = i
    · subst h
      refine ⟨j, ?_⟩
      rw [leftCollapse_apply_self]
      rcases hj with hj | hj
      · left; rw [hj]; exact Set.projIcc_of_le_left zero_le_one (by norm_num)
      · right; rw [hj]; exact Set.projIcc_of_right_le zero_le_one (by norm_num)
    · exact mem_boundary_of_apply_eq_of_eq_zero_or_one N (leftCollapse_apply_of_ne N i y h) hj
  · refine ⟨i, Or.inr ?_⟩
    rw [leftCollapse_apply_self, show ((y i : I) : ℝ) = 2⁻¹ from hw]
    exact Set.projIcc_of_right_le zero_le_one (by norm_num)

lemma rightCollapse_boundaryUnionMiddleSlice_mapsTo_boundary : MapsTo (rightCollapse N i) (boundaryUnionMiddleSlice N i) (Cube.boundary (Fin N)) := by
  rintro y (⟨j, hj⟩ | hw)
  · by_cases h : j = i
    · subst h
      refine ⟨j, ?_⟩
      rw [rightCollapse_apply_self]
      rcases hj with hj | hj
      · left; rw [hj]; exact Set.projIcc_of_le_left zero_le_one (by norm_num)
      · right; rw [hj]; exact Set.projIcc_of_right_le zero_le_one (by norm_num)
    · exact mem_boundary_of_apply_eq_of_eq_zero_or_one N (rightCollapse_apply_of_ne N i y h) hj
  · refine ⟨i, Or.inl ?_⟩
    rw [rightCollapse_apply_self, show ((y i : I) : ℝ) = 2⁻¹ from hw]
    exact Set.projIcc_of_le_left zero_le_one (by norm_num)

lemma leftCollapse_boundary_mapsTo_boundary : MapsTo (leftCollapse N i) (Cube.boundary (Fin N)) (Cube.boundary (Fin N)) :=
  fun _ hy => leftCollapse_boundaryUnionMiddleSlice_mapsTo_boundary N i (boundary_subset_boundaryUnionMiddleSlice N i hy)

lemma rightCollapse_boundary_mapsTo_boundary : MapsTo (rightCollapse N i) (Cube.boundary (Fin N)) (Cube.boundary (Fin N)) :=
  fun _ hy => rightCollapse_boundaryUnionMiddleSlice_mapsTo_boundary N i (boundary_subset_boundaryUnionMiddleSlice N i hy)

def leftCollapseHomotopy : (ContinuousMap.id (I^ Fin N)).Homotopy (leftCollapse N i) where
  toFun p := Function.update p.2 i (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (p.1 : ℝ)) * (p.2 i : ℝ)))
  continuous_toFun := continuous_snd.update i (continuous_projIcc.comp
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))
  map_zero_left y := by
    change Function.update y i _ = y
    conv_rhs => rw [← Function.update_eq_self i y]
    congr 1
    rw [show (1 + ((0 : I) : ℝ)) * (y i : ℝ) = y i by simp, Set.projIcc_val zero_le_one]
  map_one_left y := by
    change Function.update y i _ = leftCollapse N i y
    funext j
    by_cases h : j = i
    · subst h; rw [Function.update_self, leftCollapse_apply_self]; congr 1; rw [show ((1 : I) : ℝ) = 1 from rfl]; ring
    · rw [Function.update_of_ne h, leftCollapse_apply_of_ne N i y h]

lemma leftCollapseHomotopy_mem_boundary (t : I) {y : I^ Fin N} (hy : y ∈ Cube.boundary (Fin N)) :
    leftCollapseHomotopy N i (t, y) ∈ Cube.boundary (Fin N) := by
  obtain ⟨j, hj⟩ := hy
  change Function.update y i (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (t : ℝ)) * (y i : ℝ))) ∈ Cube.boundary (Fin N)
  by_cases h : j = i
  · subst h
    refine ⟨j, ?_⟩
    rw [Function.update_self]
    rcases hj with hj | hj
    · left; rw [hj]; exact Set.projIcc_of_le_left zero_le_one (by simp)
    · right; rw [hj]; exact Set.projIcc_of_right_le zero_le_one (by simp; linarith [t.2.1])
  · exact ⟨j, by rw [Function.update_of_ne h]; exact hj⟩

def rightCollapseHomotopy : (ContinuousMap.id (I^ Fin N)).Homotopy (rightCollapse N i) where
  toFun p := Function.update p.2 i (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (p.1 : ℝ)) * (p.2 i : ℝ) - p.1))
  continuous_toFun := continuous_snd.update i (continuous_projIcc.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
      (continuous_subtype_val.comp continuous_fst)))
  map_zero_left y := by
    change Function.update y i _ = y
    conv_rhs => rw [← Function.update_eq_self i y]
    congr 1
    rw [show (1 + ((0 : I) : ℝ)) * (y i : ℝ) - (0 : I) = y i by simp, Set.projIcc_val zero_le_one]
  map_one_left y := by
    change Function.update y i _ = rightCollapse N i y
    funext j
    by_cases h : j = i
    · subst h; rw [Function.update_self, rightCollapse_apply_self]; congr 1; rw [show ((1 : I) : ℝ) = 1 from rfl]; ring
    · rw [Function.update_of_ne h, rightCollapse_apply_of_ne N i y h]

lemma rightCollapseHomotopy_mem_boundary (t : I) {y : I^ Fin N} (hy : y ∈ Cube.boundary (Fin N)) :
    rightCollapseHomotopy N i (t, y) ∈ Cube.boundary (Fin N) := by
  obtain ⟨j, hj⟩ := hy
  change Function.update y i (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (t : ℝ)) * (y i : ℝ) - t)) ∈ Cube.boundary (Fin N)
  by_cases h : j = i
  · subst h
    refine ⟨j, ?_⟩
    rw [Function.update_self]
    rcases hj with hj | hj
    · left; rw [hj]; exact Set.projIcc_of_le_left zero_le_one (by simp; linarith [t.2.1])
    · right; rw [hj]; exact Set.projIcc_of_right_le zero_le_one (by simp)
  · exact ⟨j, by rw [Function.update_of_ne h]; exact hj⟩

end

section

variable (N : ℕ) (i : Fin N) (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev relativeSingularHomologyBoundaryMidplane (k : ℕ) : C := relativeSingularHomology C R (subspaceInclusion (cubeTopCat N) (boundaryUnionMiddleSlice N i)) k

abbrev leftHalfEmbeddingHomologyMap (k : ℕ) : relativeSingularHomologyCube C R N k ⟶ relativeSingularHomologyBoundaryMidplane N i C R k := relativeSingularHomologyMapOfMapsTo C R (leftHalfEmbedding N i) (leftHalfEmbedding_mapsTo_boundaryUnionMiddleSlice N i) k
abbrev rightHalfEmbeddingHomologyMap (k : ℕ) : relativeSingularHomologyCube C R N k ⟶ relativeSingularHomologyBoundaryMidplane N i C R k := relativeSingularHomologyMapOfMapsTo C R (rightHalfEmbedding N i) (rightHalfEmbedding_mapsTo_boundaryUnionMiddleSlice N i) k
abbrev pairInclusionHomologyMap (k : ℕ) : relativeSingularHomologyCube C R N k ⟶ relativeSingularHomologyBoundaryMidplane N i C R k :=
  relativeSingularHomologyMapOfMapsTo C R (ContinuousMap.id (I^ Fin N)) (boundary_subset_boundaryUnionMiddleSlice N i) k
abbrev leftCollapseHomologyMap (k : ℕ) : relativeSingularHomologyBoundaryMidplane N i C R k ⟶ relativeSingularHomologyCube C R N k := relativeSingularHomologyMapOfMapsTo C R (leftCollapse N i) (leftCollapse_boundaryUnionMiddleSlice_mapsTo_boundary N i) k
abbrev rightCollapseHomologyMap (k : ℕ) : relativeSingularHomologyBoundaryMidplane N i C R k ⟶ relativeSingularHomologyCube C R N k := relativeSingularHomologyMapOfMapsTo C R (rightCollapse N i) (rightCollapse_boundaryUnionMiddleSlice_mapsTo_boundary N i) k

omit i in
lemma relativeSingularHomologyMapOfMapsTo_eq_zero_of_forall_mem (φ : C(I^ Fin N, I^ Fin N))
    (hφ : MapsTo φ (Cube.boundary (Fin N)) (Cube.boundary (Fin N))) (hall : ∀ y, φ y ∈ Cube.boundary (Fin N))
    (k : ℕ) : relativeSingularHomologyMapOfMapsTo C R φ hφ k = 0 := by
  let g : cubeTopCat N ⟶ TopCat.of ↥(Cube.boundary (Fin N)) :=
    TopCat.ofHom ⟨fun y => ⟨φ y, hall y⟩, φ.continuous.subtype_mk _⟩
  have hA : restrictMapsToHom φ hφ = (cubeBoundaryInclusion N ≫ g) ≫ 𝟙 _ := rfl
  have hX : TopCat.ofHom φ = g ≫ cubeBoundaryInclusion N := rfl
  rw [relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_congr C R _ _ hA hX _ (by rfl) k,
    ← relativeSingularHomologyMap_comp C R (cubeBoundaryInclusion N) (𝟙 (TopCat.of ↥(Cube.boundary (Fin N)))) (cubeBoundaryInclusion N)
      (cubeBoundaryInclusion N ≫ g) g (by rfl) (𝟙 _) (cubeBoundaryInclusion N) rfl]
  rw [(isZero_relativeSingularHomology_id C R (TopCat.of ↥(Cube.boundary (Fin N))) k).eq_of_src
    (relativeSingularHomologyMap C R (𝟙 _) (cubeBoundaryInclusion N) (𝟙 _) (cubeBoundaryInclusion N) rfl k) 0, comp_zero]

lemma leftHalfEmbeddingHomologyMap_comp_leftCollapseHomologyMap (k : ℕ) : leftHalfEmbeddingHomologyMap N i C R k ≫ leftCollapseHomologyMap N i C R k = 𝟙 _ := by
  rw [leftHalfEmbeddingHomologyMap, leftCollapseHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · refine (relativeSingularHomologyMap_congr C R _ _ ?_ ?_ _ (by rw [Category.comp_id, Category.id_comp]) k).trans
      (relativeSingularHomologyMap_id C R _ _ k)
    · apply TopCat.ext; intro a; exact Subtype.ext (leftCollapse_leftHalfEmbedding N i a.1)
    · apply TopCat.ext; intro y; exact leftCollapse_leftHalfEmbedding N i y
  · rfl

lemma rightHalfEmbeddingHomologyMap_comp_rightCollapseHomologyMap (k : ℕ) : rightHalfEmbeddingHomologyMap N i C R k ≫ rightCollapseHomologyMap N i C R k = 𝟙 _ := by
  rw [rightHalfEmbeddingHomologyMap, rightCollapseHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · refine (relativeSingularHomologyMap_congr C R _ _ ?_ ?_ _ (by rw [Category.comp_id, Category.id_comp]) k).trans
      (relativeSingularHomologyMap_id C R _ _ k)
    · apply TopCat.ext; intro a; exact Subtype.ext (rightCollapse_rightHalfEmbedding N i a.1)
    · apply TopCat.ext; intro y; exact rightCollapse_rightHalfEmbedding N i y
  · rfl

lemma leftHalfEmbeddingHomologyMap_comp_rightCollapseHomologyMap (k : ℕ) : leftHalfEmbeddingHomologyMap N i C R k ≫ rightCollapseHomologyMap N i C R k = 0 := by
  rw [leftHalfEmbeddingHomologyMap, rightCollapseHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · refine (relativeSingularHomologyMap_congr C R _ _ rfl rfl _
      (subspaceInclusion_comp_ofHom ((rightCollapse N i).comp (leftHalfEmbedding N i)) ((rightCollapse_boundaryUnionMiddleSlice_mapsTo_boundary N i).comp (leftHalfEmbedding_mapsTo_boundaryUnionMiddleSlice N i))) k).trans ?_
    exact relativeSingularHomologyMapOfMapsTo_eq_zero_of_forall_mem N C R _ _
      (fun y => by rw [ContinuousMap.comp_apply, rightCollapse_leftHalfEmbedding]; exact update_mem_boundary N i y (Or.inl rfl)) k
  · rfl

lemma rightHalfEmbeddingHomologyMap_comp_leftCollapseHomologyMap (k : ℕ) : rightHalfEmbeddingHomologyMap N i C R k ≫ leftCollapseHomologyMap N i C R k = 0 := by
  rw [rightHalfEmbeddingHomologyMap, leftCollapseHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · refine (relativeSingularHomologyMap_congr C R _ _ rfl rfl _
      (subspaceInclusion_comp_ofHom ((leftCollapse N i).comp (rightHalfEmbedding N i)) ((leftCollapse_boundaryUnionMiddleSlice_mapsTo_boundary N i).comp (rightHalfEmbedding_mapsTo_boundaryUnionMiddleSlice N i))) k).trans ?_
    exact relativeSingularHomologyMapOfMapsTo_eq_zero_of_forall_mem N C R _ _
      (fun y => by rw [ContinuousMap.comp_apply, leftCollapse_rightHalfEmbedding]; exact update_mem_boundary N i y (Or.inr rfl)) k
  · rfl

lemma pairInclusionHomologyMap_comp_leftCollapseHomologyMap (k : ℕ) : pairInclusionHomologyMap N i C R k ≫ leftCollapseHomologyMap N i C R k = 𝟙 _ := by
  rw [pairInclusionHomologyMap, leftCollapseHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · refine (relativeSingularHomologyMap_congr C R _ _ rfl rfl _ (subspaceInclusion_comp_ofHom (leftCollapse N i) (leftCollapse_boundary_mapsTo_boundary N i)) k).trans ?_
    rw [← relativeSingularHomologyMapOfMapsTo, ← relativeSingularHomologyMapOfMapsTo_eq_of_homotopy C R (ContinuousMap.id _) (leftCollapse N i)
      (fun _ h => h) (leftCollapse_boundary_mapsTo_boundary N i) (leftCollapseHomotopy N i) (fun t _ ha => leftCollapseHomotopy_mem_boundary N i t ha) k,
      relativeSingularHomologyMapOfMapsTo]
    exact (relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k).trans (relativeSingularHomologyMap_id C R _ (by rfl) k)
  · rfl

lemma pairInclusionHomologyMap_comp_rightCollapseHomologyMap (k : ℕ) : pairInclusionHomologyMap N i C R k ≫ rightCollapseHomologyMap N i C R k = 𝟙 _ := by
  rw [pairInclusionHomologyMap, rightCollapseHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · refine (relativeSingularHomologyMap_congr C R _ _ rfl rfl _ (subspaceInclusion_comp_ofHom (rightCollapse N i) (rightCollapse_boundary_mapsTo_boundary N i)) k).trans ?_
    rw [← relativeSingularHomologyMapOfMapsTo, ← relativeSingularHomologyMapOfMapsTo_eq_of_homotopy C R (ContinuousMap.id _) (rightCollapse N i)
      (fun _ h => h) (rightCollapse_boundary_mapsTo_boundary N i) (rightCollapseHomotopy N i) (fun t _ ha => rightCollapseHomotopy_mem_boundary N i t ha) k,
      relativeSingularHomologyMapOfMapsTo]
    exact (relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k).trans (relativeSingularHomologyMap_id C R _ (by rfl) k)
  · rfl

abbrev halfEmbeddingsHomologyMap (k : ℕ) : relativeSingularHomologyCube C R N k ⊞ relativeSingularHomologyCube C R N k ⟶ relativeSingularHomologyBoundaryMidplane N i C R k :=
  biprod.desc (leftHalfEmbeddingHomologyMap N i C R k) (rightHalfEmbeddingHomologyMap N i C R k)

abbrev collapsesHomologyMap (k : ℕ) : relativeSingularHomologyBoundaryMidplane N i C R k ⟶ relativeSingularHomologyCube C R N k ⊞ relativeSingularHomologyCube C R N k :=
  biprod.lift (leftCollapseHomologyMap N i C R k) (rightCollapseHomologyMap N i C R k)

lemma halfEmbeddingsHomologyMap_comp_collapsesHomologyMap (k : ℕ) : halfEmbeddingsHomologyMap N i C R k ≫ collapsesHomologyMap N i C R k = 𝟙 _ := by
  apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
    simp [leftHalfEmbeddingHomologyMap_comp_leftCollapseHomologyMap, rightHalfEmbeddingHomologyMap_comp_rightCollapseHomologyMap, leftHalfEmbeddingHomologyMap_comp_rightCollapseHomologyMap, rightHalfEmbeddingHomologyMap_comp_leftCollapseHomologyMap]

theorem pairInclusionHomologyMap_eq_add_of_isIso (k : ℕ) [IsIso (halfEmbeddingsHomologyMap N i C R k)] :
    pairInclusionHomologyMap N i C R k = leftHalfEmbeddingHomologyMap N i C R k + rightHalfEmbeddingHomologyMap N i C R k := by
  haveI : Mono (collapsesHomologyMap N i C R k) := by
    rw [← IsIso.inv_eq_of_hom_inv_id (halfEmbeddingsHomologyMap_comp_collapsesHomologyMap N i C R k)]; infer_instance
  rw [← sub_eq_zero, ← cancel_mono (collapsesHomologyMap N i C R k), zero_comp]
  apply biprod.hom_ext
  · simp [Preadditive.sub_comp, pairInclusionHomologyMap_comp_leftCollapseHomologyMap, leftHalfEmbeddingHomologyMap_comp_leftCollapseHomologyMap, rightHalfEmbeddingHomologyMap_comp_leftCollapseHomologyMap]
  · simp [Preadditive.sub_comp, pairInclusionHomologyMap_comp_rightCollapseHomologyMap, leftHalfEmbeddingHomologyMap_comp_rightCollapseHomologyMap, rightHalfEmbeddingHomologyMap_comp_rightCollapseHomologyMap]

end

section

variable (N : ℕ) (i : Fin N)

lemma leftHalfEmbedding_inj (y y' : I^ Fin N) : leftHalfEmbedding N i y = leftHalfEmbedding N i y' ↔ y = y' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← leftCollapse_leftHalfEmbedding N i y, ← leftCollapse_leftHalfEmbedding N i y', h]

lemma rightHalfEmbedding_inj (y y' : I^ Fin N) : rightHalfEmbedding N i y = rightHalfEmbedding N i y' ↔ y = y' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← rightCollapse_rightHalfEmbedding N i y, ← rightCollapse_rightHalfEmbedding N i y', h]

lemma leftHalfEmbedding_cubeCenter : leftHalfEmbedding N i (cubeCenter N) = leftHalfCenter N i := by
  funext j; apply Subtype.ext
  by_cases h : j = i
  · subst h; rw [leftHalfEmbedding_apply_self]; simp [cubeCenter, CubeBox.centerPoint, leftHalfBox]; norm_num
  · rw [leftHalfEmbedding_apply_of_ne N i _ h]; simp [cubeCenter, CubeBox.centerPoint, leftHalfBox, h]

lemma rightHalfEmbedding_cubeCenter : rightHalfEmbedding N i (cubeCenter N) = rightHalfCenter N i := by
  funext j; apply Subtype.ext
  by_cases h : j = i
  · subst h; rw [rightHalfEmbedding_apply_self]; simp [cubeCenter, CubeBox.centerPoint, rightHalfBox]; norm_num
  · rw [rightHalfEmbedding_apply_of_ne N i _ h]; simp [cubeCenter, CubeBox.centerPoint, rightHalfBox, h]

lemma leftHalfEmbedding_apply_lt_half_of_notMem_boundary (y : I^ Fin N) (hy : y ∉ Cube.boundary (Fin N)) : ((leftHalfEmbedding N i y i : I) : ℝ) < 2⁻¹ := by
  rw [leftHalfEmbedding_apply_self]
  have : ((y i : I) : ℝ) < 1 := lt_of_le_of_ne (y i).2.2 fun h => hy ⟨i, Or.inr (Subtype.ext h)⟩
  linarith

lemma half_lt_rightHalfEmbedding_apply_of_notMem_boundary (y : I^ Fin N) (hy : y ∉ Cube.boundary (Fin N)) : 2⁻¹ < ((rightHalfEmbedding N i y i : I) : ℝ) := by
  rw [rightHalfEmbedding_apply_self]
  have : (0 : ℝ) < (y i : I) := lt_of_le_of_ne (y i).2.1 fun h => hy ⟨i, Or.inl (Subtype.ext h.symm)⟩
  linarith

lemma leftHalfEmbedding_notMem_boundaryUnionMiddleSlice {y : I^ Fin N} (hy : y ∉ Cube.boundary (Fin N)) : leftHalfEmbedding N i y ∉ boundaryUnionMiddleSlice N i := by
  rintro (⟨j, hj⟩ | hw)
  · by_cases h : j = i
    · subst h
      have h0 : (0 : ℝ) < (y j : I) := lt_of_le_of_ne (y j).2.1 fun h => hy ⟨j, Or.inl (Subtype.ext h.symm)⟩
      have := leftHalfEmbedding_apply_lt_half_of_notMem_boundary N j y hy
      rcases hj with hj | hj
      · have h1 := congrArg (fun t : I => (t : ℝ)) hj; simp only [leftHalfEmbedding_apply_self] at h1
        change ((y j : I) : ℝ) / 2 = 0 at h1; linarith
      · have h1 := congrArg (fun t : I => (t : ℝ)) hj
        change ((leftHalfEmbedding N j y j : I) : ℝ) = 1 at h1; linarith
    · exact hy ⟨j, by rwa [leftHalfEmbedding_apply_of_ne N i y h] at hj⟩
  · exact (leftHalfEmbedding_apply_lt_half_of_notMem_boundary N i y hy).ne hw

lemma rightHalfEmbedding_notMem_boundaryUnionMiddleSlice {y : I^ Fin N} (hy : y ∉ Cube.boundary (Fin N)) : rightHalfEmbedding N i y ∉ boundaryUnionMiddleSlice N i := by
  rintro (⟨j, hj⟩ | hw)
  · by_cases h : j = i
    · subst h
      have h0 : ((y j : I) : ℝ) < 1 := lt_of_le_of_ne (y j).2.2 fun h => hy ⟨j, Or.inr (Subtype.ext h)⟩
      have := half_lt_rightHalfEmbedding_apply_of_notMem_boundary N j y hy
      rcases hj with hj | hj
      · have h1 := congrArg (fun t : I => (t : ℝ)) hj
        change ((rightHalfEmbedding N j y j : I) : ℝ) = 0 at h1; linarith
      · have h1 := congrArg (fun t : I => (t : ℝ)) hj; simp only [rightHalfEmbedding_apply_self] at h1
        change (1 + ((y j : I) : ℝ)) / 2 = 1 at h1; linarith
    · exact hy ⟨j, by rwa [rightHalfEmbedding_apply_of_ne N i y h] at hj⟩
  · exact (half_lt_rightHalfEmbedding_apply_of_notMem_boundary N i y hy).ne' hw

lemma leftHalfEmbedding_mem_complHalfCenters {y : I^ Fin N} (hy : y ∈ puncturedCube N) : leftHalfEmbedding N i y ∈ complHalfCenters N i := by
  rw [mem_complHalfCenters_iff]
  constructor
  · rw [← leftHalfEmbedding_cubeCenter, Ne, leftHalfEmbedding_inj]; exact hy
  · intro h
    have h1 := congrArg (fun z : I^ Fin N => ((z i : I) : ℝ)) h
    simp only [leftHalfEmbedding_apply_self, rightHalfCenter_apply_self] at h1
    linarith [(y i).2.2]

lemma rightHalfEmbedding_mem_complHalfCenters {y : I^ Fin N} (hy : y ∈ puncturedCube N) : rightHalfEmbedding N i y ∈ complHalfCenters N i := by
  rw [mem_complHalfCenters_iff]
  constructor
  · intro h
    have h1 := congrArg (fun z : I^ Fin N => ((z i : I) : ℝ)) h
    simp only [rightHalfEmbedding_apply_self, leftHalfCenter_apply_self] at h1
    linarith [(y i).2.1]
  · rw [← rightHalfEmbedding_cubeCenter, Ne, rightHalfEmbedding_inj]; exact hy

lemma leftHalfEmbedding_mapsTo_complHalfCenters : MapsTo (leftHalfEmbedding N i) (puncturedCube N) (complHalfCenters N i) := fun _ hy => leftHalfEmbedding_mem_complHalfCenters N i hy
lemma rightHalfEmbedding_mapsTo_complHalfCenters : MapsTo (rightHalfEmbedding N i) (puncturedCube N) (complHalfCenters N i) := fun _ hy => rightHalfEmbedding_mem_complHalfCenters N i hy

abbrev boundaryMidplaneCompl : Type := ↥((boundaryUnionMiddleSlice N i)ᶜ)
abbrev boundaryMidplaneComplTopCat : TopCat.{0} := TopCat.of (boundaryMidplaneCompl N i)

lemma coord_ne_half (z : boundaryMidplaneCompl N i) : ((z.1 i : I) : ℝ) ≠ 2⁻¹ := fun h => z.2 (Or.inr h)

def openHalf (b : Bool) : Set (boundaryMidplaneCompl N i) := {z | cond b (((z.1 i : I) : ℝ) < 2⁻¹) (2⁻¹ < ((z.1 i : I) : ℝ))}

lemma mem_openHalf_true_iff (z : boundaryMidplaneCompl N i) : z ∈ openHalf N i true ↔ ((z.1 i : I) : ℝ) < 2⁻¹ := Iff.rfl
lemma mem_openHalf_false_iff (z : boundaryMidplaneCompl N i) : z ∈ openHalf N i false ↔ 2⁻¹ < ((z.1 i : I) : ℝ) := Iff.rfl

lemma continuous_coord : Continuous fun z : boundaryMidplaneCompl N i => ((z.1 i : I) : ℝ) :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)

lemma openHalf_false_eq_compl : openHalf N i false = (openHalf N i true)ᶜ := by
  ext z
  rw [mem_openHalf_false_iff, mem_compl_iff, mem_openHalf_true_iff, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (coord_ne_half N i z).symm⟩

lemma isOpen_openHalf (b : Bool) : IsOpen (openHalf N i b) := by
  cases b
  · exact isOpen_lt continuous_const (continuous_coord N i)
  · exact isOpen_lt (continuous_coord N i) continuous_const

lemma isClopen_openHalf (b : Bool) : IsClopen (openHalf N i b) := by
  cases b
  · refine ⟨⟨?_⟩, isOpen_openHalf N i false⟩
    rw [openHalf_false_eq_compl, compl_compl]; exact isOpen_openHalf N i true
  · refine ⟨⟨?_⟩, isOpen_openHalf N i true⟩
    rw [← openHalf_false_eq_compl]; exact isOpen_openHalf N i false

lemma disjoint_openHalf (b b' : Bool) (h : b ≠ b') : Disjoint (openHalf N i b) (openHalf N i b') := by
  cases b <;> cases b' <;> simp_all only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true]
  · rw [openHalf_false_eq_compl]; exact disjoint_compl_left
  · rw [openHalf_false_eq_compl]; exact disjoint_compl_right

lemma exists_mem_openHalf (z : boundaryMidplaneCompl N i) : ∃ b, z ∈ openHalf N i b := by
  rcases lt_or_gt_of_ne (coord_ne_half N i z) with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

abbrev twicePuncturedCubeTrace : Set (boundaryMidplaneCompl N i) := Subtype.val ⁻¹' complHalfCenters N i

def interHomeoTwicePuncturedCubeTrace : ↥(complHalfCenters N i ∩ (boundaryUnionMiddleSlice N i)ᶜ) ≃ₜ ↥(twicePuncturedCubeTrace N i) where
  toFun y := ⟨⟨y.1, y.2.2⟩, y.2.1⟩
  invFun z := ⟨z.1.1, ⟨z.2, z.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

lemma interInclusionRight_complHalfCenters_square :
    interInclusionRight (X := cubeTopCat N) (complHalfCenters N i) (boundaryUnionMiddleSlice N i)ᶜ ≫ 𝟙 (boundaryMidplaneComplTopCat N i) =
      (TopCat.isoOfHomeo (interHomeoTwicePuncturedCubeTrace N i)).hom ≫ subspaceInclusion (boundaryMidplaneComplTopCat N i) (twicePuncturedCubeTrace N i) := rfl

lemma two_mul_mem_unitInterval_of_mem_left_openHalf {z : boundaryMidplaneCompl N i} (hz : z ∈ openHalf N i true) : 2 * ((z.1 i : I) : ℝ) ∈ I :=
  ⟨by linarith [(z.1 i).2.1], by rw [mem_openHalf_true_iff] at hz; linarith⟩

lemma two_mul_sub_one_mem_unitInterval_of_mem_right_openHalf {z : boundaryMidplaneCompl N i} (hz : z ∈ openHalf N i false) : 2 * ((z.1 i : I) : ℝ) - 1 ∈ I :=
  ⟨by rw [mem_openHalf_false_iff] at hz; linarith, by linarith [(z.1 i).2.2]⟩

def leftHalfDoubling (z : ↥(openHalf N i true)) : I^ Fin N := Function.update z.1.1 i ⟨_, two_mul_mem_unitInterval_of_mem_left_openHalf N i z.2⟩

def rightHalfDoubling (z : ↥(openHalf N i false)) : I^ Fin N := Function.update z.1.1 i ⟨_, two_mul_sub_one_mem_unitInterval_of_mem_right_openHalf N i z.2⟩

lemma not_coord_eq_zero_or_one (z : boundaryMidplaneCompl N i) {j : Fin N} : ¬ (z.1 j = 0 ∨ z.1 j = 1) :=
  fun h => z.2 (Or.inl ⟨j, h⟩)

lemma leftHalfDoubling_notMem_boundary (z : ↥(openHalf N i true)) : leftHalfDoubling N i z ∉ Cube.boundary (Fin N) := by
  rintro ⟨j, hj⟩
  by_cases h : j = i
  · subst h
    rw [leftHalfDoubling, Function.update_self] at hj
    have hne := coord_ne_half N j z.1
    have hb := not_coord_eq_zero_or_one N j z.1 (j := j)
    rcases hj with hj | hj
    · have h1 := congrArg (fun t : I => (t : ℝ)) hj
      change 2 * ((z.1.1 j : I) : ℝ) = 0 at h1
      exact hb (Or.inl (Subtype.ext (by change ((z.1.1 j : I) : ℝ) = 0; linarith)))
    · have h1 := congrArg (fun t : I => (t : ℝ)) hj
      change 2 * ((z.1.1 j : I) : ℝ) = 1 at h1
      exact hne (by linarith)
  · rw [leftHalfDoubling, Function.update_of_ne h] at hj
    exact not_coord_eq_zero_or_one N i z.1 hj

lemma rightHalfDoubling_notMem_boundary (z : ↥(openHalf N i false)) : rightHalfDoubling N i z ∉ Cube.boundary (Fin N) := by
  rintro ⟨j, hj⟩
  by_cases h : j = i
  · subst h
    rw [rightHalfDoubling, Function.update_self] at hj
    have hne := coord_ne_half N j z.1
    have hb := not_coord_eq_zero_or_one N j z.1 (j := j)
    rcases hj with hj | hj
    · have h1 := congrArg (fun t : I => (t : ℝ)) hj
      change 2 * ((z.1.1 j : I) : ℝ) - 1 = 0 at h1
      exact hne (by linarith)
    · have h1 := congrArg (fun t : I => (t : ℝ)) hj
      change 2 * ((z.1.1 j : I) : ℝ) - 1 = 1 at h1
      exact hb (Or.inr (Subtype.ext (by change ((z.1.1 j : I) : ℝ) = 1; linarith)))
  · rw [rightHalfDoubling, Function.update_of_ne h] at hj
    exact not_coord_eq_zero_or_one N i z.1 hj

lemma leftHalfEmbedding_leftHalfDoubling (z : ↥(openHalf N i true)) : leftHalfEmbedding N i (leftHalfDoubling N i z) = z.1.1 := by
  funext j
  by_cases h : j = i
  · subst h; apply Subtype.ext; rw [leftHalfEmbedding_apply_self, leftHalfDoubling, Function.update_self]; change 2 * _ / 2 = _; ring
  · rw [leftHalfEmbedding_apply_of_ne N i _ h, leftHalfDoubling, Function.update_of_ne h]

lemma rightHalfEmbedding_rightHalfDoubling (z : ↥(openHalf N i false)) : rightHalfEmbedding N i (rightHalfDoubling N i z) = z.1.1 := by
  funext j
  by_cases h : j = i
  · subst h; apply Subtype.ext; rw [rightHalfEmbedding_apply_self, rightHalfDoubling, Function.update_self]
    change (1 + (2 * _ - 1)) / 2 = _; ring
  · rw [rightHalfEmbedding_apply_of_ne N i _ h, rightHalfDoubling, Function.update_of_ne h]

lemma leftHalfDoubling_leftHalfEmbedding (y : ↥((Cube.boundary (Fin N))ᶜ)) (h) :
    leftHalfDoubling N i ⟨⟨leftHalfEmbedding N i y.1, leftHalfEmbedding_notMem_boundaryUnionMiddleSlice N i y.2⟩, h⟩ = y.1 := by
  have := (leftHalfEmbedding_inj N i _ _).mp (leftHalfEmbedding_leftHalfDoubling N i ⟨⟨leftHalfEmbedding N i y.1, leftHalfEmbedding_notMem_boundaryUnionMiddleSlice N i y.2⟩, h⟩)
  exact this

lemma rightHalfDoubling_rightHalfEmbedding (y : ↥((Cube.boundary (Fin N))ᶜ)) (h) :
    rightHalfDoubling N i ⟨⟨rightHalfEmbedding N i y.1, rightHalfEmbedding_notMem_boundaryUnionMiddleSlice N i y.2⟩, h⟩ = y.1 := by
  have := (rightHalfEmbedding_inj N i _ _).mp (rightHalfEmbedding_rightHalfDoubling N i ⟨⟨rightHalfEmbedding N i y.1, rightHalfEmbedding_notMem_boundaryUnionMiddleSlice N i y.2⟩, h⟩)
  exact this

lemma continuous_leftHalfDoubling : Continuous (leftHalfDoubling N i) :=
  (continuous_subtype_val.comp continuous_subtype_val).update i
    ((continuous_const.mul ((continuous_coord N i).comp continuous_subtype_val)).subtype_mk _)

lemma continuous_rightHalfDoubling : Continuous (rightHalfDoubling N i) :=
  (continuous_subtype_val.comp continuous_subtype_val).update i
    (((continuous_const.mul ((continuous_coord N i).comp continuous_subtype_val)).sub continuous_const).subtype_mk _)

def leftHalfEmbeddingHomeo : ↥((Cube.boundary (Fin N))ᶜ) ≃ₜ ↥(openHalf N i true) where
  toFun y := ⟨⟨leftHalfEmbedding N i y.1, leftHalfEmbedding_notMem_boundaryUnionMiddleSlice N i y.2⟩, leftHalfEmbedding_apply_lt_half_of_notMem_boundary N i y.1 y.2⟩
  invFun z := ⟨leftHalfDoubling N i z, leftHalfDoubling_notMem_boundary N i z⟩
  left_inv y := Subtype.ext (leftHalfDoubling_leftHalfEmbedding N i y _)
  right_inv z := by apply Subtype.ext; apply Subtype.ext; exact leftHalfEmbedding_leftHalfDoubling N i z
  continuous_toFun := (((leftHalfEmbedding N i).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_leftHalfDoubling N i).subtype_mk _

def rightHalfEmbeddingHomeo : ↥((Cube.boundary (Fin N))ᶜ) ≃ₜ ↥(openHalf N i false) where
  toFun y := ⟨⟨rightHalfEmbedding N i y.1, rightHalfEmbedding_notMem_boundaryUnionMiddleSlice N i y.2⟩, half_lt_rightHalfEmbedding_apply_of_notMem_boundary N i y.1 y.2⟩
  invFun z := ⟨rightHalfDoubling N i z, rightHalfDoubling_notMem_boundary N i z⟩
  left_inv y := Subtype.ext (rightHalfDoubling_rightHalfEmbedding N i y _)
  right_inv z := by apply Subtype.ext; apply Subtype.ext; exact rightHalfEmbedding_rightHalfDoubling N i z
  continuous_toFun := (((rightHalfEmbedding N i).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_rightHalfDoubling N i).subtype_mk _

def leftHalfEmbeddingPuncturedHomeo : ↥(puncturedCube N ∩ (Cube.boundary (Fin N))ᶜ) ≃ₜ
    ↥(traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) true) where
  toFun y := ⟨⟨⟨leftHalfEmbedding N i y.1, leftHalfEmbedding_notMem_boundaryUnionMiddleSlice N i y.2.2⟩, leftHalfEmbedding_apply_lt_half_of_notMem_boundary N i y.1 y.2.2⟩, leftHalfEmbedding_mem_complHalfCenters N i y.2.1⟩
  invFun z := ⟨leftHalfDoubling N i z.1, by
      have h : leftHalfEmbedding N i (leftHalfDoubling N i z.1) ∈ complHalfCenters N i := by rw [leftHalfEmbedding_leftHalfDoubling]; exact z.2
      rw [mem_complHalfCenters_iff] at h
      intro hc; rw [mem_singleton_iff] at hc
      exact h.1 (by rw [hc, leftHalfEmbedding_cubeCenter]), leftHalfDoubling_notMem_boundary N i z.1⟩
  left_inv y := Subtype.ext (leftHalfDoubling_leftHalfEmbedding N i ⟨y.1, y.2.2⟩ _)
  right_inv z := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact leftHalfEmbedding_leftHalfDoubling N i z.1
  continuous_toFun := ((((leftHalfEmbedding N i).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_leftHalfDoubling N i).comp continuous_subtype_val).subtype_mk _

def rightHalfEmbeddingPuncturedHomeo : ↥(puncturedCube N ∩ (Cube.boundary (Fin N))ᶜ) ≃ₜ
    ↥(traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) false) where
  toFun y := ⟨⟨⟨rightHalfEmbedding N i y.1, rightHalfEmbedding_notMem_boundaryUnionMiddleSlice N i y.2.2⟩, half_lt_rightHalfEmbedding_apply_of_notMem_boundary N i y.1 y.2.2⟩, rightHalfEmbedding_mem_complHalfCenters N i y.2.1⟩
  invFun z := ⟨rightHalfDoubling N i z.1, by
      have h : rightHalfEmbedding N i (rightHalfDoubling N i z.1) ∈ complHalfCenters N i := by rw [rightHalfEmbedding_rightHalfDoubling]; exact z.2
      rw [mem_complHalfCenters_iff] at h
      intro hc; rw [mem_singleton_iff] at hc
      exact h.2 (by rw [hc, rightHalfEmbedding_cubeCenter]), rightHalfDoubling_notMem_boundary N i z.1⟩
  left_inv y := Subtype.ext (rightHalfDoubling_rightHalfEmbedding N i ⟨y.1, y.2.2⟩ _)
  right_inv z := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact rightHalfEmbedding_rightHalfDoubling N i z.1
  continuous_toFun := ((((rightHalfEmbedding N i).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_rightHalfDoubling N i).comp continuous_subtype_val).subtype_mk _

lemma leftHalfEmbeddingHomeo_square :
    interInclusionRight (X := cubeTopCat N) (puncturedCube N) (Cube.boundary (Fin N))ᶜ ≫ (TopCat.isoOfHomeo (leftHalfEmbeddingHomeo N i)).hom =
      (TopCat.isoOfHomeo (leftHalfEmbeddingPuncturedHomeo N i)).hom ≫
        subspaceInclusion (TopCat.of ↥(openHalf N i true)) (traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) true) :=
  rfl

lemma rightHalfEmbeddingHomeo_square :
    interInclusionRight (X := cubeTopCat N) (puncturedCube N) (Cube.boundary (Fin N))ᶜ ≫ (TopCat.isoOfHomeo (rightHalfEmbeddingHomeo N i)).hom =
      (TopCat.isoOfHomeo (rightHalfEmbeddingPuncturedHomeo N i)).hom ≫
        subspaceInclusion (TopCat.of ↥(openHalf N i false)) (traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) false) :=
  rfl

end

section

variable (N : ℕ) (i : Fin N) (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

def boundaryMidplaneLocalizationIso (k : ℕ) :
    relativeSingularHomologyBoundaryMidplane N i C R k ≅ relativeSingularHomology C R (interInclusionRight (X := cubeTopCat N) (complHalfCenters N i) (boundaryUnionMiddleSlice N i)ᶜ) k :=
  relativeSingularHomologyLocalizationIso C R (cubeTopCat N) (isClosed_boundaryUnionMiddleSlice N i) (isOpen_complHalfCenters N i) (boundaryUnionMiddleSlice_subset_complHalfCenters N i)
    (isIso_singularHomologyMap_inclusion_complHalfCenters N i C R) k

abbrev boundaryMidplaneExcisionMap (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeTopCat N) (complHalfCenters N i) (boundaryUnionMiddleSlice N i)ᶜ) k ⟶
      relativeSingularHomology C R (subspaceInclusion (cubeTopCat N) (complHalfCenters N i)) k :=
  relativeSingularHomologyMap C R (interInclusionRight (X := cubeTopCat N) (complHalfCenters N i) (boundaryUnionMiddleSlice N i)ᶜ) (subspaceInclusion (cubeTopCat N) (complHalfCenters N i))
    (subspaceInclusionOfSubset Set.inter_subset_left) (subspaceInclusion (cubeTopCat N) (boundaryUnionMiddleSlice N i)ᶜ) rfl k

lemma isIso_boundaryMidplaneExcisionMap (k : ℕ) : IsIso (boundaryMidplaneExcisionMap N i C R k) := by
  rw [boundaryMidplaneExcisionMap, ← excisionIso_hom C R (cubeTopCat N) (complHalfCenters N i) (boundaryUnionMiddleSlice N i)ᶜ (isOpen_complHalfCenters N i)
    (isClosed_boundaryUnionMiddleSlice N i).isOpen_compl (union_compl_eq_univ_of_subset (cubeTopCat N) (boundaryUnionMiddleSlice_subset_complHalfCenters N i)) k]
  infer_instance

section

variable (m : C(I^ Fin N, I^ Fin N)) (hmK : MapsTo m (Cube.boundary (Fin N)) (boundaryUnionMiddleSlice N i))
  (hmU : MapsTo m (puncturedCube N) (complHalfCenters N i))
  (hmc : ∀ y, y ∉ Cube.boundary (Fin N) → m y ∉ boundaryUnionMiddleSlice N i)

def localizedMapSpace : TopCat.of ↥((Cube.boundary (Fin N))ᶜ) ⟶ TopCat.of ↥((boundaryUnionMiddleSlice N i)ᶜ) :=
  TopCat.ofHom ⟨fun y => ⟨m y.1, hmc y.1 y.2⟩, (m.continuous.comp continuous_subtype_val).subtype_mk _⟩

def localizedMapSubspace : TopCat.of ↥(puncturedCube N ∩ (Cube.boundary (Fin N))ᶜ) ⟶ TopCat.of ↥(complHalfCenters N i ∩ (boundaryUnionMiddleSlice N i)ᶜ) :=
  TopCat.ofHom ⟨fun y => ⟨m y.1, hmU y.2.1, hmc y.1 y.2.2⟩, (m.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit hmK in
lemma localizedMap_square :
    interInclusionRight (X := cubeTopCat N) (puncturedCube N) (Cube.boundary (Fin N))ᶜ ≫ localizedMapSpace N i m hmc =
      localizedMapSubspace N i m hmU hmc ≫ interInclusionRight (X := cubeTopCat N) (complHalfCenters N i) (boundaryUnionMiddleSlice N i)ᶜ := rfl

abbrev localizedRelativeHomologyMap (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeTopCat N) (puncturedCube N) (Cube.boundary (Fin N))ᶜ) k ⟶
      relativeSingularHomology C R (interInclusionRight (X := cubeTopCat N) (complHalfCenters N i) (boundaryUnionMiddleSlice N i)ᶜ) k :=
  relativeSingularHomologyMap C R _ _ (localizedMapSubspace N i m hmU hmc) (localizedMapSpace N i m hmc) (localizedMap_square N i m hmU hmc) k

lemma cubeLocalizationIso_hom_comp_localizedRelativeHomologyMap (k : ℕ) :
    (cubeRelativeHomologyLocalizationIso N C R k).hom ≫ localizedRelativeHomologyMap N i C R m hmU hmc k =
      relativeSingularHomologyMapOfMapsTo C R m hmK k ≫ (boundaryMidplaneLocalizationIso N i C R k).hom := by
  haveI := isIso_boundaryMidplaneExcisionMap N i C R k
  rw [← cancel_mono (boundaryMidplaneExcisionMap N i C R k), Category.assoc, Category.assoc]
  have hK : (boundaryMidplaneLocalizationIso N i C R k).hom ≫ boundaryMidplaneExcisionMap N i C R k =
      relativeSingularHomologyMapOfSubset C R (cubeTopCat N) (boundaryUnionMiddleSlice_subset_complHalfCenters N i) k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (cubeTopCat N) (isClosed_boundaryUnionMiddleSlice N i) (isOpen_complHalfCenters N i)
      (boundaryUnionMiddleSlice_subset_complHalfCenters N i) (isIso_singularHomologyMap_inclusion_complHalfCenters N i C R) k
  have h₁ : (cubeRelativeHomologyLocalizationIso N C R k).hom ≫ cubeExcisionMap N C R k =
      relativeSingularHomologyMapOfSubset C R (cubeTopCat N) (boundary_subset_puncturedCube N) k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (cubeTopCat N) (isClosed_cube_boundary N) (isOpen_puncturedCube N)
      (boundary_subset_puncturedCube N) (isIso_singularHomologyMap_boundary_subset_puncturedCube N C R) k
  have h₂ : localizedRelativeHomologyMap N i C R m hmU hmc k ≫ boundaryMidplaneExcisionMap N i C R k =
      cubeExcisionMap N C R k ≫ relativeSingularHomologyMapOfMapsTo C R m hmU k := by
    rw [localizedRelativeHomologyMap, boundaryMidplaneExcisionMap, cubeExcisionMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
    · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
    all_goals rfl
  rw [hK, h₂, reassoc_of% h₁, relativeSingularHomologyMapOfSubset, relativeSingularHomologyMapOfSubset, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo,
    relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

end

abbrev openHalfRelativeHomology (k : ℕ) : Bool → C := fun b =>
  relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(openHalf N i b)) (traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) b)) k

def boundaryMidplaneComplRebracketIso (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeTopCat N) (complHalfCenters N i) (boundaryUnionMiddleSlice N i)ᶜ) k ≅
      relativeSingularHomology C R (subspaceInclusion (boundaryMidplaneComplTopCat N i) (twicePuncturedCubeTrace N i)) k :=
  relativeSingularHomologyIsoOfIsIsoPair C R _ _ (TopCat.isoOfHomeo (interHomeoTwicePuncturedCubeTrace N i)).hom (𝟙 (boundaryMidplaneComplTopCat N i))
    (interInclusionRight_complHalfCenters_square N i) (interInclusionRight_injective (X := cubeTopCat N) _ _) (subspaceInclusion_injective _ _) k

def boundaryMidplaneComplSplitIso (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (boundaryMidplaneComplTopCat N i) (twicePuncturedCubeTrace N i)) k ≅
      ⨁ fun b : Bool => relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(openHalf N i b))
        (traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) b)) k :=
  relativeSingularHomologyIsoBiproductOfClopenPartition C R (boundaryMidplaneComplTopCat N i) (openHalf N i) (isClopen_openHalf N i)
    (disjoint_openHalf N i) (exists_mem_openHalf N i) (twicePuncturedCubeTrace N i) k

def leftHalfEmbeddingHomologyIso (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeTopCat N) (puncturedCube N) (Cube.boundary (Fin N))ᶜ) k ≅
      relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(openHalf N i true))
        (traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) true)) k :=
  relativeSingularHomologyIsoOfIsIsoPair C R _ _ (TopCat.isoOfHomeo (leftHalfEmbeddingPuncturedHomeo N i)).hom
    (TopCat.isoOfHomeo (leftHalfEmbeddingHomeo N i)).hom (leftHalfEmbeddingHomeo_square N i)
    (interInclusionRight_injective (X := cubeTopCat N) _ _) (subspaceInclusion_injective _ _) k

def rightHalfEmbeddingHomologyIso (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeTopCat N) (puncturedCube N) (Cube.boundary (Fin N))ᶜ) k ≅
      relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(openHalf N i false))
        (traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) false)) k :=
  relativeSingularHomologyIsoOfIsIsoPair C R _ _ (TopCat.isoOfHomeo (rightHalfEmbeddingPuncturedHomeo N i)).hom
    (TopCat.isoOfHomeo (rightHalfEmbeddingHomeo N i)).hom (rightHalfEmbeddingHomeo_square N i)
    (interInclusionRight_injective (X := cubeTopCat N) _ _) (subspaceInclusion_injective _ _) k

lemma localizedRelativeHomologyMap_leftHalfEmbedding_rebracket (k : ℕ) :
    localizedRelativeHomologyMap N i C R (leftHalfEmbedding N i) (leftHalfEmbedding_mapsTo_complHalfCenters N i) (fun _ h => leftHalfEmbedding_notMem_boundaryUnionMiddleSlice N i h) k ≫ (boundaryMidplaneComplRebracketIso N i C R k).hom =
      (leftHalfEmbeddingHomologyIso N i C R k).hom ≫ biproduct.ι (openHalfRelativeHomology N i C R k) true ≫ (boundaryMidplaneComplSplitIso N i C R k).inv := by
  rw [boundaryMidplaneComplSplitIso, biproductInclusion_comp_relativeHomologyIsoBiproduct_inv, leftHalfEmbeddingHomologyIso, boundaryMidplaneComplRebracketIso, relativeSingularHomologyIsoOfIsIsoPair,
    relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, relativeSingularHomologyIsoOfHomologyIso_hom, localizedRelativeHomologyMap, relativeSingularHomologyMap_comp,
    relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

lemma localizedRelativeHomologyMap_rightHalfEmbedding_rebracket (k : ℕ) :
    localizedRelativeHomologyMap N i C R (rightHalfEmbedding N i) (rightHalfEmbedding_mapsTo_complHalfCenters N i) (fun _ h => rightHalfEmbedding_notMem_boundaryUnionMiddleSlice N i h) k ≫ (boundaryMidplaneComplRebracketIso N i C R k).hom =
      (rightHalfEmbeddingHomologyIso N i C R k).hom ≫ biproduct.ι (openHalfRelativeHomology N i C R k) false ≫ (boundaryMidplaneComplSplitIso N i C R k).inv := by
  rw [boundaryMidplaneComplSplitIso, biproductInclusion_comp_relativeHomologyIsoBiproduct_inv, rightHalfEmbeddingHomologyIso, boundaryMidplaneComplRebracketIso, relativeSingularHomologyIsoOfIsIsoPair,
    relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, relativeSingularHomologyIsoOfHomologyIso_hom, localizedRelativeHomologyMap, relativeSingularHomologyMap_comp,
    relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

def openHalvesBiproductIso (k : ℕ) :
    (⨁ fun b : Bool => relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(openHalf N i b))
        (traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) b)) k) ≅ relativeSingularHomologyBoundaryMidplane N i C R k :=
  (boundaryMidplaneComplSplitIso N i C R k).symm ≪≫ (boundaryMidplaneComplRebracketIso N i C R k).symm ≪≫ (boundaryMidplaneLocalizationIso N i C R k).symm

lemma leftHalfEmbeddingHomologyMap_eq (k : ℕ) : leftHalfEmbeddingHomologyMap N i C R k =
    ((cubeRelativeHomologyLocalizationIso N C R k).hom ≫ (leftHalfEmbeddingHomologyIso N i C R k).hom) ≫ biproduct.ι (openHalfRelativeHomology N i C R k) true ≫ (openHalvesBiproductIso N i C R k).hom := by
  rw [openHalvesBiproductIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    ← reassoc_of% (localizedRelativeHomologyMap_leftHalfEmbedding_rebracket N i C R k), Iso.hom_inv_id_assoc,
    reassoc_of% (cubeLocalizationIso_hom_comp_localizedRelativeHomologyMap N i C R (leftHalfEmbedding N i) (leftHalfEmbedding_mapsTo_boundaryUnionMiddleSlice N i) (leftHalfEmbedding_mapsTo_complHalfCenters N i)
      (fun _ h => leftHalfEmbedding_notMem_boundaryUnionMiddleSlice N i h) k), Iso.hom_inv_id, Category.comp_id]

lemma rightHalfEmbeddingHomologyMap_eq (k : ℕ) : rightHalfEmbeddingHomologyMap N i C R k =
    ((cubeRelativeHomologyLocalizationIso N C R k).hom ≫ (rightHalfEmbeddingHomologyIso N i C R k).hom) ≫ biproduct.ι (openHalfRelativeHomology N i C R k) false ≫ (openHalvesBiproductIso N i C R k).hom := by
  rw [openHalvesBiproductIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    ← reassoc_of% (localizedRelativeHomologyMap_rightHalfEmbedding_rebracket N i C R k), Iso.hom_inv_id_assoc,
    reassoc_of% (cubeLocalizationIso_hom_comp_localizedRelativeHomologyMap N i C R (rightHalfEmbedding N i) (rightHalfEmbedding_mapsTo_boundaryUnionMiddleSlice N i) (rightHalfEmbedding_mapsTo_complHalfCenters N i)
      (fun _ h => rightHalfEmbedding_notMem_boundaryUnionMiddleSlice N i h) k), Iso.hom_inv_id, Category.comp_id]

def relativeHomologyCubeBiprodIsoHalves (k : ℕ) :
    relativeSingularHomologyCube C R N k ⊞ relativeSingularHomologyCube C R N k ≅
      ⨁ fun b : Bool => relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(openHalf N i b))
        (traceOnPiece (boundaryMidplaneComplTopCat N i) (openHalf N i) (twicePuncturedCubeTrace N i) b)) k where
  hom := biprod.desc (((cubeRelativeHomologyLocalizationIso N C R k).hom ≫ (leftHalfEmbeddingHomologyIso N i C R k).hom) ≫ biproduct.ι (openHalfRelativeHomology N i C R k) true)
    (((cubeRelativeHomologyLocalizationIso N C R k).hom ≫ (rightHalfEmbeddingHomologyIso N i C R k).hom) ≫ biproduct.ι (openHalfRelativeHomology N i C R k) false)
  inv := biproduct.desc (f := openHalfRelativeHomology N i C R k) fun b => match b with
    | true => ((leftHalfEmbeddingHomologyIso N i C R k).inv ≫ (cubeRelativeHomologyLocalizationIso N C R k).inv) ≫ biprod.inl
    | false => ((rightHalfEmbeddingHomologyIso N i C R k).inv ≫ (cubeRelativeHomologyLocalizationIso N C R k).inv) ≫ biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext' <;> simp
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro b
    cases b <;> simp

lemma halfEmbeddingsHomologyMap_eq (k : ℕ) : halfEmbeddingsHomologyMap N i C R k = (relativeHomologyCubeBiprodIsoHalves N i C R k).hom ≫ (openHalvesBiproductIso N i C R k).hom := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc, relativeHomologyCubeBiprodIsoHalves, biprod.inl_desc_assoc, leftHalfEmbeddingHomologyMap_eq]; simp only [Category.assoc]
  · rw [biprod.inr_desc, relativeHomologyCubeBiprodIsoHalves, biprod.inr_desc_assoc, rightHalfEmbeddingHomologyMap_eq]; simp only [Category.assoc]

instance instIsIsoBiprodDescHalfMaps (k : ℕ) : IsIso (halfEmbeddingsHomologyMap N i C R k) := by
  rw [halfEmbeddingsHomologyMap_eq]; infer_instance

theorem pairInclusionHomologyMap_eq_add (k : ℕ) : pairInclusionHomologyMap N i C R k = leftHalfEmbeddingHomologyMap N i C R k + rightHalfEmbeddingHomologyMap N i C R k :=
  pairInclusionHomologyMap_eq_add_of_isIso N i C R k

theorem cubeFundamentalClass_comp_pairInclusionHomologyMap_eq_add : cubeFundamentalClass C R N ≫ pairInclusionHomologyMap N i C R N = cubeFundamentalClass C R N ≫ leftHalfEmbeddingHomologyMap N i C R N + cubeFundamentalClass C R N ≫ rightHalfEmbeddingHomologyMap N i C R N := by
  rw [pairInclusionHomologyMap_eq_add, Preadditive.comp_add]

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
