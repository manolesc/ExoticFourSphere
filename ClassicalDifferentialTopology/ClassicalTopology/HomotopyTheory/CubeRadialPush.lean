import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section

open Set
open scoped unitInterval Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace CubeRadialPush

variable {d : ℕ}

def smallCoordCount (y : I^ Fin d) : ℕ := (Finset.univ.filter fun l => (y l : ℝ) < 1 / 2).card

def largeCoordCount (y : I^ Fin d) : ℕ := (Finset.univ.filter fun l => 1 / 2 < (y l : ℝ)).card

variable (d)

def smallCoordSet (p : ℕ) : Set (I^ Fin d) := {y | p ≤ smallCoordCount y}

def largeCoordSet (q : ℕ) : Set (I^ Fin d) := {y | q ≤ largeCoordCount y}

variable {d}

@[simp] lemma mem_smallCoordSet {p : ℕ} {y : I^ Fin d} : y ∈ smallCoordSet d p ↔ p ≤ smallCoordCount y := Iff.rfl
@[simp] lemma mem_largeCoordSet {q : ℕ} {y : I^ Fin d} : y ∈ largeCoordSet d q ↔ q ≤ largeCoordCount y := Iff.rfl

lemma smallCoordCount_eq_of_forall_lt_half {y : I^ Fin d} (h : ∀ l, (y l : ℝ) < 1 / 2) : smallCoordCount y = d := by
  rw [smallCoordCount, Finset.filter_true_of_mem (fun l _ => h l), Finset.card_univ, Fintype.card_fin]

lemma largeCoordCount_eq_of_forall_half_lt {y : I^ Fin d} (h : ∀ l, 1 / 2 < (y l : ℝ)) : largeCoordCount y = d := by
  rw [largeCoordCount, Finset.filter_true_of_mem (fun l _ => h l), Finset.card_univ, Fintype.card_fin]

lemma smallCoordCount_mono {y y' : I^ Fin d} (h : ∀ l, 1 / 2 ≤ (y l : ℝ) → 1 / 2 ≤ (y' l : ℝ)) :
    smallCoordCount y' ≤ smallCoordCount y := by
  apply Finset.card_le_card
  intro l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hl
  by_contra h'
  exact (h l (not_lt.mp h')).not_gt hl

lemma largeCoordCount_mono {y y' : I^ Fin d} (h : ∀ l, (y l : ℝ) ≤ 1 / 2 → (y' l : ℝ) ≤ 1 / 2) :
    largeCoordCount y' ≤ largeCoordCount y := by
  apply Finset.card_le_card
  intro l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hl
  by_contra h'
  exact (h l (not_lt.mp h')).not_gt hl

lemma continuous_coord (l : Fin d) : Continuous fun y : I^ Fin d => (y l : ℝ) :=
  continuous_subtype_val.comp (continuous_apply l)

lemma mem_boundary_iff (y : I^ Fin d) :
    y ∈ Cube.boundary (Fin d) ↔ ∃ l, (y l : ℝ) = 0 ∨ (y l : ℝ) = 1 := by
  simp only [Cube.boundary, mem_setOf_eq]
  refine exists_congr fun l => ?_
  rw [Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one]

def scaledDisplacement (v : Fin d → ℝ) : Fin d → ℝ := fun l => max (4 / 3 * v l) (-4 * v l)

def boxGauge (v : Fin d → ℝ) : ℝ := ‖scaledDisplacement v‖

lemma scaledDisplacement_nonneg (v : Fin d → ℝ) (l : Fin d) : 0 ≤ scaledDisplacement v l := by
  unfold scaledDisplacement
  rcases le_or_gt 0 (v l) with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

lemma continuous_scaledDisplacement : Continuous (scaledDisplacement : (Fin d → ℝ) → Fin d → ℝ) :=
  continuous_pi fun l => ((continuous_const.mul (continuous_apply l)).max
    (continuous_const.mul (continuous_apply l)))

lemma continuous_boxGauge : Continuous (boxGauge : (Fin d → ℝ) → ℝ) := continuous_norm.comp continuous_scaledDisplacement

lemma scaledDisplacement_smul {μ : ℝ} (hμ : 0 ≤ μ) (v : Fin d → ℝ) : scaledDisplacement (μ • v) = μ • scaledDisplacement v := by
  funext l
  simp only [scaledDisplacement, Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hμ]
  ring_nf

lemma boxGauge_smul {μ : ℝ} (hμ : 0 ≤ μ) (v : Fin d → ℝ) : boxGauge (μ • v) = μ * boxGauge v := by
  rw [boxGauge, scaledDisplacement_smul hμ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ, boxGauge]

lemma scaledDisplacement_le_boxGauge (v : Fin d → ℝ) (l : Fin d) : scaledDisplacement v l ≤ boxGauge v := by
  have := norm_le_pi_norm (scaledDisplacement v) l
  rwa [Real.norm_eq_abs, abs_of_nonneg (scaledDisplacement_nonneg v l)] at this

lemma scaledDisplacement_le_one_iff (v : Fin d → ℝ) (l : Fin d) : scaledDisplacement v l ≤ 1 ↔ -(1 / 4) ≤ v l ∧ v l ≤ 3 / 4 := by
  simp only [scaledDisplacement, max_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma boxGauge_le_one_iff (v : Fin d → ℝ) : boxGauge v ≤ 1 ↔ ∀ l, -(1 / 4) ≤ v l ∧ v l ≤ 3 / 4 := by
  rw [boxGauge, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun l => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (scaledDisplacement_nonneg v l), scaledDisplacement_le_one_iff]

lemma boxGauge_lt_iff {r : ℝ} (hr : 0 < r) (v : Fin d → ℝ) : boxGauge v < r ↔ ∀ l, scaledDisplacement v l < r := by
  rw [boxGauge, pi_norm_lt_iff hr]
  refine forall_congr' fun l => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (scaledDisplacement_nonneg v l)]

lemma scaledDisplacement_eq_one_iff (v : Fin d → ℝ) (l : Fin d) : scaledDisplacement v l = 1 ↔ v l = -(1 / 4) ∨ v l = 3 / 4 := by
  constructor
  · intro h
    unfold scaledDisplacement at h
    rcases max_choice (4 / 3 * v l) (-4 * v l) with h' | h' <;> rw [h'] at h
    · right; linarith
    · left; linarith
  · rintro (h | h) <;> simp only [scaledDisplacement, h] <;> norm_num

def displacement (y : I^ Fin d) : Fin d → ℝ := fun l => (y l : ℝ) - 1 / 4

lemma continuous_displacement : Continuous (displacement : (I^ Fin d) → Fin d → ℝ) :=
  continuous_pi fun l => (continuous_coord l).sub continuous_const

lemma boxGauge_displacement_le_one (y : I^ Fin d) : boxGauge (displacement y) ≤ 1 :=
  (boxGauge_le_one_iff _).mpr fun l => by
    constructor <;> simp only [displacement] <;> linarith [(y l).2.1, (y l).2.2]

lemma boxGauge_displacement_eq_one_of_mem_boundary {y : I^ Fin d} (hy : y ∈ Cube.boundary (Fin d)) :
    boxGauge (displacement y) = 1 := by
  refine le_antisymm (boxGauge_displacement_le_one y) ?_
  obtain ⟨l, hl⟩ := (mem_boundary_iff y).mp hy
  have : scaledDisplacement (displacement y) l = 1 := (scaledDisplacement_eq_one_iff _ l).mpr (by
    rcases hl with h | h <;> simp only [displacement, h] <;> norm_num)
  rw [← this]
  exact scaledDisplacement_le_boxGauge _ l

lemma mem_boundary_of_boxGauge_displacement_eq_one {y : I^ Fin d} (h : boxGauge (displacement y) = 1) :
    y ∈ Cube.boundary (Fin d) := by
  by_contra hy
  rw [mem_boundary_iff, not_exists] at hy
  have hlt : boxGauge (displacement y) < 1 := (boxGauge_lt_iff zero_lt_one _).mpr fun l => by
    refine lt_of_le_of_ne ((boxGauge_le_one_iff _).mp (boxGauge_displacement_le_one y) l |> (scaledDisplacement_le_one_iff _ l).mpr) ?_
    intro h1
    rcases (scaledDisplacement_eq_one_iff _ l).mp h1 with h2 | h2 <;> simp only [displacement] at h2
    · exact hy l (Or.inl (by linarith))
    · exact hy l (Or.inr (by linarith))
  exact hlt.ne h

lemma third_le_boxGauge_displacement_of_half_le {y : I^ Fin d} {l : Fin d} (hl : 1 / 2 ≤ (y l : ℝ)) : 1 / 3 ≤ boxGauge (displacement y) := by
  refine le_trans ?_ (scaledDisplacement_le_boxGauge _ l)
  unfold scaledDisplacement displacement
  exact le_max_of_le_left (by linarith)

def dilationFactor (y : I^ Fin d) : ℝ := (max (boxGauge (displacement y)) (1 / 4))⁻¹

lemma dilationFactor_pos (y : I^ Fin d) : 0 < dilationFactor y :=
  inv_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

lemma one_le_dilationFactor (y : I^ Fin d) : 1 ≤ dilationFactor y := by
  rw [dilationFactor, one_le_inv_iff₀]
  exact ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_le (boxGauge_displacement_le_one y) (by norm_num)⟩

lemma continuous_dilationFactor : Continuous (dilationFactor : (I^ Fin d) → ℝ) := by
  unfold dilationFactor
  refine ((continuous_boxGauge.comp continuous_displacement).max continuous_const).inv₀ fun y => ?_
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

lemma dilationFactor_mul_boxGauge_le_one (y : I^ Fin d) : dilationFactor y * boxGauge (displacement y) ≤ 1 := by
  rw [dilationFactor, inv_mul_le_iff₀ (lt_of_lt_of_le (by norm_num) (le_max_right _ _)), mul_one]
  exact le_max_left _ _

lemma dilationFactor_eq_one_of_mem_boundary {y : I^ Fin d} (hy : y ∈ Cube.boundary (Fin d)) : dilationFactor y = 1 := by
  rw [dilationFactor, boxGauge_displacement_eq_one_of_mem_boundary hy, max_eq_left (by norm_num), inv_one]

def pushCoord (y : I^ Fin d) (l : Fin d) : ℝ := 1 / 4 + dilationFactor y * displacement y l

lemma pushCoord_mem_Icc (y : I^ Fin d) (l : Fin d) : pushCoord y l ∈ Icc (0 : ℝ) 1 := by
  have h : boxGauge (dilationFactor y • displacement y) ≤ 1 := by
    rw [boxGauge_smul (dilationFactor_pos y).le]; exact dilationFactor_mul_boxGauge_le_one y
  have := (boxGauge_le_one_iff _).mp h l
  simp only [Pi.smul_apply, smul_eq_mul] at this
  constructor <;> simp only [pushCoord] <;> linarith [this.1, this.2]

def pushMap (d : ℕ) : C(I^ Fin d, I^ Fin d) where
  toFun y l := ⟨pushCoord y l, pushCoord_mem_Icc y l⟩
  continuous_toFun := continuous_pi fun l => Continuous.subtype_mk
    (continuous_const.add (continuous_dilationFactor.mul ((continuous_coord l).sub continuous_const))) _

@[simp] lemma pushMap_apply_coe (y : I^ Fin d) (l : Fin d) : (pushMap d y l : ℝ) = pushCoord y l := rfl

lemma pushMap_of_mem_boundary {y : I^ Fin d} (hy : y ∈ Cube.boundary (Fin d)) : pushMap d y = y := by
  funext l; apply Subtype.ext
  simp [pushCoord, dilationFactor_eq_one_of_mem_boundary hy, displacement]

lemma displacement_pushMap (y : I^ Fin d) : displacement (pushMap d y) = dilationFactor y • displacement y := by
  funext l; simp [displacement, pushCoord]

lemma boxGauge_displacement_pushMap (y : I^ Fin d) : boxGauge (displacement (pushMap d y)) = dilationFactor y * boxGauge (displacement y) := by
  rw [displacement_pushMap, boxGauge_smul (dilationFactor_pos y).le]

lemma pushMap_mem_boundary_of_quarter_le_boxGauge {y : I^ Fin d} (h : 1 / 4 ≤ boxGauge (displacement y)) :
    pushMap d y ∈ Cube.boundary (Fin d) := by
  apply mem_boundary_of_boxGauge_displacement_eq_one
  rw [boxGauge_displacement_pushMap, dilationFactor, max_eq_left h]
  exact inv_mul_cancel₀ (by linarith)

lemma le_pushMap_coe_of_quarter_le {y : I^ Fin d} {l : Fin d} (hl : 1 / 4 ≤ (y l : ℝ)) : (y l : ℝ) ≤ (pushMap d y l : ℝ) := by
  rw [pushMap_apply_coe, pushCoord]
  have h1 : 0 ≤ displacement y l := by simp only [displacement]; linarith
  have := one_le_dilationFactor y
  have : displacement y l ≤ dilationFactor y * displacement y l := le_mul_of_one_le_left h1 this
  simp only [displacement] at this ⊢; linarith

lemma half_le_pushMap_coe {y : I^ Fin d} {l : Fin d} (hl : 1 / 2 ≤ (y l : ℝ)) :
    1 / 2 ≤ (pushMap d y l : ℝ) :=
  hl.trans (le_pushMap_coe_of_quarter_le (by linarith))

lemma smallCoordCount_pushMap_le (y : I^ Fin d) : smallCoordCount (pushMap d y) ≤ smallCoordCount y :=
  smallCoordCount_mono fun _ hl => half_le_pushMap_coe hl

lemma coe_lt_half_of_pushMap_notMem_boundary {y : I^ Fin d} (h : pushMap d y ∉ Cube.boundary (Fin d)) (l : Fin d) :
    (y l : ℝ) < 1 / 2 := by
  by_contra hl
  exact h (pushMap_mem_boundary_of_quarter_le_boxGauge (le_trans (by norm_num) (third_le_boxGauge_displacement_of_half_le (not_lt.mp hl))))

theorem pushMap_mem_boundary_and_smallCoordCount_lt {p : ℕ} (hp : p ≤ d) {y : I^ Fin d} (hy : smallCoordCount y < p) :
    pushMap d y ∈ Cube.boundary (Fin d) ∧ smallCoordCount (pushMap d y) < p := by
  refine ⟨?_, (smallCoordCount_pushMap_le y).trans_lt hy⟩
  by_contra h
  have := smallCoordCount_eq_of_forall_lt_half (coe_lt_half_of_pushMap_notMem_boundary h)
  omega

theorem le_smallCoordCount_of_pushMap_notMem_boundary {p : ℕ} (hp : p ≤ d) {y : I^ Fin d}
    (h : pushMap d y ∉ Cube.boundary (Fin d)) : p ≤ smallCoordCount y := by
  rw [smallCoordCount_eq_of_forall_lt_half (coe_lt_half_of_pushMap_notMem_boundary h)]; exact hp

def pushHomotopyCoord (t : I) (y : I^ Fin d) (l : Fin d) : ℝ := (1 - (t : ℝ)) * (y l : ℝ) + (t : ℝ) * pushCoord y l

lemma pushHomotopyCoord_mem_Icc (t : I) (y : I^ Fin d) (l : Fin d) : pushHomotopyCoord t y l ∈ Icc (0 : ℝ) 1 := by
  have h1 := pushCoord_mem_Icc y l
  have ht0 := t.2.1; have ht1 := t.2.2
  have hy0 := (y l).2.1; have hy1 := (y l).2.2
  constructor <;> simp only [pushHomotopyCoord] <;> nlinarith [h1.1, h1.2]

def pushHomotopy (d : ℕ) :
    (ContinuousMap.id (I^ Fin d)).HomotopyRel (pushMap d) (Cube.boundary (Fin d)) where
  toFun q l := ⟨pushHomotopyCoord q.1 q.2 l, pushHomotopyCoord_mem_Icc q.1 q.2 l⟩
  continuous_toFun := by
    refine continuous_pi fun l => Continuous.subtype_mk ?_ _
    unfold pushHomotopyCoord
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_coord l).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_const.add (continuous_dilationFactor.mul ((continuous_coord l).sub continuous_const))).comp
          continuous_snd))
  map_zero_left y := by
    funext l; apply Subtype.ext; simp [pushHomotopyCoord]
  map_one_left y := by
    funext l; apply Subtype.ext; simp [pushHomotopyCoord]
  prop' t y hy := by
    funext l; apply Subtype.ext
    change pushHomotopyCoord t y l = (y l : ℝ)
    have : pushCoord y l = (y l : ℝ) := by
      have := congrArg (fun z : I^ Fin d => (z l : ℝ)) (pushMap_of_mem_boundary hy)
      simpa using this
    simp only [pushHomotopyCoord, this]; ring

@[simp] lemma pushHomotopy_apply_coe (t : I) (y : I^ Fin d) (l : Fin d) :
    (pushHomotopy d (t, y) l : ℝ) = (1 - (t : ℝ)) * (y l : ℝ) + (t : ℝ) * (pushMap d y l : ℝ) := rfl

lemma pushHomotopy_zero (y : I^ Fin d) : pushHomotopy d (0, y) = y := (pushHomotopy d).apply_zero y

lemma pushHomotopy_one (y : I^ Fin d) : pushHomotopy d (1, y) = pushMap d y := (pushHomotopy d).apply_one y

lemma pushHomotopy_of_mem_boundary (t : I) {y : I^ Fin d} (hy : y ∈ Cube.boundary (Fin d)) :
    pushHomotopy d (t, y) = y :=
  (pushHomotopy d).eq_fst t hy

def reflect (d : ℕ) : (I^ Fin d) ≃ₜ (I^ Fin d) where
  toFun y l := unitInterval.symm (y l)
  invFun y l := unitInterval.symm (y l)
  left_inv y := by funext l; simp
  right_inv y := by funext l; simp
  continuous_toFun := continuous_pi fun l => unitInterval.continuous_symm.comp (continuous_apply l)
  continuous_invFun := continuous_pi fun l => unitInterval.continuous_symm.comp (continuous_apply l)

@[simp] lemma reflect_apply_coe (y : I^ Fin d) (l : Fin d) : (reflect d y l : ℝ) = 1 - (y l : ℝ) :=
  unitInterval.coe_symm_eq (y l)

@[simp] lemma reflect_reflect (y : I^ Fin d) : reflect d (reflect d y) = y := (reflect d).symm_apply_apply y

@[simp] lemma reflect_symm : (reflect d).symm = reflect d := rfl

lemma reflect_mem_boundary_iff {y : I^ Fin d} : reflect d y ∈ Cube.boundary (Fin d) ↔ y ∈ Cube.boundary (Fin d) := by
  simp only [mem_boundary_iff, reflect_apply_coe]
  refine exists_congr fun l => ?_
  constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith

@[simp] lemma smallCoordCount_reflect (y : I^ Fin d) : smallCoordCount (reflect d y) = largeCoordCount y := by
  unfold smallCoordCount largeCoordCount
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, reflect_apply_coe]
  constructor <;> intro h <;> linarith

@[simp] lemma largeCoordCount_reflect (y : I^ Fin d) : largeCoordCount (reflect d y) = smallCoordCount y := by
  rw [← smallCoordCount_reflect, reflect_reflect]

def mirroredPushMap (d : ℕ) : C(I^ Fin d, I^ Fin d) :=
  ((reflect d : C(_, _)).comp (pushMap d)).comp (reflect d : C(_, _))

@[simp] lemma mirroredPushMap_apply (y : I^ Fin d) : mirroredPushMap d y = reflect d (pushMap d (reflect d y)) := rfl

lemma mirroredPushMap_coe_le {y : I^ Fin d} {l : Fin d} (hl : (y l : ℝ) ≤ 3 / 4) : (mirroredPushMap d y l : ℝ) ≤ (y l : ℝ) := by
  rw [mirroredPushMap_apply, reflect_apply_coe]
  have := le_pushMap_coe_of_quarter_le (d := d) (y := reflect d y) (l := l) (by rw [reflect_apply_coe]; linarith)
  rw [reflect_apply_coe] at this
  linarith

lemma mirroredPushMap_coe_le_half {y : I^ Fin d} {l : Fin d} (hl : (y l : ℝ) ≤ 1 / 2) :
    (mirroredPushMap d y l : ℝ) ≤ 1 / 2 :=
  (mirroredPushMap_coe_le (by linarith)).trans hl

lemma largeCoordCount_mirroredPushMap_le (y : I^ Fin d) : largeCoordCount (mirroredPushMap d y) ≤ largeCoordCount y :=
  largeCoordCount_mono fun _ hl => mirroredPushMap_coe_le_half hl

lemma half_lt_coe_of_mirroredPushMap_notMem {y : I^ Fin d} (h : mirroredPushMap d y ∉ Cube.boundary (Fin d)) (l : Fin d) :
    1 / 2 < (y l : ℝ) := by
  rw [mirroredPushMap_apply, reflect_mem_boundary_iff] at h
  have := coe_lt_half_of_pushMap_notMem_boundary h l
  rw [reflect_apply_coe] at this
  linarith

theorem mirroredPushMap_mem_boundary_and_largeCoordCount_lt {q : ℕ} (hq : q ≤ d) {y : I^ Fin d} (hy : largeCoordCount y < q) :
    mirroredPushMap d y ∈ Cube.boundary (Fin d) ∧ largeCoordCount (mirroredPushMap d y) < q := by
  refine ⟨?_, (largeCoordCount_mirroredPushMap_le y).trans_lt hy⟩
  by_contra h
  have := largeCoordCount_eq_of_forall_half_lt (half_lt_coe_of_mirroredPushMap_notMem h)
  omega

theorem le_largeCoordCount_of_mirroredPushMap_notMem {q : ℕ} (hq : q ≤ d) {y : I^ Fin d}
    (h : mirroredPushMap d y ∉ Cube.boundary (Fin d)) : q ≤ largeCoordCount y := by
  rw [largeCoordCount_eq_of_forall_half_lt (half_lt_coe_of_mirroredPushMap_notMem h)]; exact hq

def mirroredPushHomotopy (d : ℕ) :
    (ContinuousMap.id (I^ Fin d)).HomotopyRel (mirroredPushMap d) (Cube.boundary (Fin d)) where
  toFun q := reflect d (pushHomotopy d (q.1, reflect d q.2))
  continuous_toFun := (reflect d).continuous.comp ((pushHomotopy d).continuous.comp
    (continuous_fst.prodMk ((reflect d).continuous.comp continuous_snd)))
  map_zero_left y := by
    change reflect d (pushHomotopy d (0, reflect d y)) = y
    rw [pushHomotopy_zero, reflect_reflect]
  map_one_left y := by
    change reflect d (pushHomotopy d (1, reflect d y)) = mirroredPushMap d y
    rw [pushHomotopy_one, mirroredPushMap_apply]
  prop' t y hy := by
    change reflect d (pushHomotopy d (t, reflect d y)) = y
    rw [pushHomotopy_of_mem_boundary t (reflect_mem_boundary_iff.mpr hy), reflect_reflect]

lemma mirroredPushHomotopy_apply (t : I) (y : I^ Fin d) :
    mirroredPushHomotopy d (t, y) = reflect d (pushHomotopy d (t, reflect d y)) := rfl

lemma mirroredPushHomotopy_zero (y : I^ Fin d) : mirroredPushHomotopy d (0, y) = y := (mirroredPushHomotopy d).apply_zero y

lemma mirroredPushHomotopy_one (y : I^ Fin d) : mirroredPushHomotopy d (1, y) = mirroredPushMap d y := (mirroredPushHomotopy d).apply_one y

lemma mirroredPushHomotopy_of_mem_boundary (t : I) {y : I^ Fin d} (hy : y ∈ Cube.boundary (Fin d)) :
    mirroredPushHomotopy d (t, y) = y :=
  (mirroredPushHomotopy d).eq_fst t hy

theorem false_of_inter_subset_singleton_of_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) {m n : ℕ}
    (hcard : Fintype.card ι ≤ m + n) (S T : Finset ι) (hS : m + 1 ≤ S.card) (hT : n + 1 ≤ T.card)
    (hST : S ∩ T ⊆ {i₀}) : False := by
  have h1 : (S ∩ T).card ≤ 1 := (Finset.card_le_card hST).trans (Finset.card_singleton i₀).le
  have h2 := Finset.card_union_add_card_inter S T
  have h3 : (S ∪ T).card ≤ Fintype.card ι := Finset.card_le_univ _
  omega

theorem false_of_inter_subset_singleton_last {N' m n : ℕ} (hN : N' + 1 ≤ m + n) (S T : Finset (Fin (N' + 1)))
    (hS : m + 1 ≤ S.card) (hT : n + 1 ≤ T.card) (hST : S ∩ T ⊆ {Fin.last N'}) : False :=
  false_of_inter_subset_singleton_of_card_le (Fin.last N') (by simpa using hN) S T hS hT hST

end CubeRadialPush

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
