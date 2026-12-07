import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.OrderClosed

noncomputable section

open Set Metric
open scoped unitInterval RealInnerProductSpace Topology ContinuousMap

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology (unitSphere)
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.unitSphere (northPole)

namespace Hemisphere

variable {n : ℕ}

section

def dropLast (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j => x (Fin.castSucc j)

@[simp] lemma dropLast_apply (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) (j : Fin (n + 1)) :
    dropLast x j = x (Fin.castSucc j) := rfl

@[fun_prop]
lemma continuous_dropLast : Continuous (dropLast : EuclideanSpace ℝ (Fin (n + 1 + 1)) → _) := by
  unfold dropLast; fun_prop

def snoc (y : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) : EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun j => y j) a : Fin (n + 1 + 1) → ℝ)

@[simp] lemma snoc_apply_castSucc (y : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) (j : Fin (n + 1)) :
    snoc y a (Fin.castSucc j) = y j := by
  simp [snoc]

@[simp] lemma snoc_apply_last (y : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) :
    snoc y a (Fin.last (n + 1)) = a := by
  simp [snoc]

@[simp] lemma dropLast_snoc (y : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) : dropLast (snoc y a) = y := by
  ext j; simp

lemma snoc_dropLast (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) : snoc (dropLast x) (x (Fin.last (n + 1))) = x := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

lemma Continuous.snoc_comp {X : Type*} [TopologicalSpace X] {f : X → EuclideanSpace ℝ (Fin (n + 1))}
    {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun a => snoc (f a) (g a) := by
  unfold snoc
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact Continuous.finSnoc (by fun_prop) hg

lemma norm_sq_eq_norm_sq_dropLast_add_sq (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    ‖x‖ ^ 2 = ‖dropLast x‖ ^ 2 + x (Fin.last (n + 1)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp

lemma norm_sq_snoc (y : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ) : ‖snoc y a‖ ^ 2 = ‖y‖ ^ 2 + a ^ 2 := by
  rw [norm_sq_eq_norm_sq_dropLast_add_sq, dropLast_snoc, snoc_apply_last]

lemma norm_eq_one_of_sq_eq_one {X : Type*} [SeminormedAddCommGroup X] {x : X} (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  have := (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp h
  exact this

end

section

variable (n)

def closedHemisphere (ε : ℝ) : Set (unitSphere (n + 1)) := {x | 0 ≤ ε * x.1 (Fin.last (n + 1))}

def openHemisphere (ε : ℝ) : Set (unitSphere (n + 1)) := {x | 0 < ε * x.1 (Fin.last (n + 1))}

def equator : Set (unitSphere (n + 1)) := {x | x.1 (Fin.last (n + 1)) = 0}

abbrev openUpper : Set (unitSphere (n + 1)) := openHemisphere n 1
abbrev openLower : Set (unitSphere (n + 1)) := openHemisphere n (-1)
abbrev closedUpper : Set (unitSphere (n + 1)) := closedHemisphere n 1
abbrev closedLower : Set (unitSphere (n + 1)) := closedHemisphere n (-1)

variable {n}

lemma continuous_lastCoord :
    Continuous fun x : unitSphere (n + 1) => x.1 (Fin.last (n + 1)) := by
  fun_prop

@[simp] lemma mem_closedHemisphere {ε : ℝ} {x : unitSphere (n + 1)} :
    x ∈ closedHemisphere n ε ↔ 0 ≤ ε * x.1 (Fin.last (n + 1)) := Iff.rfl
@[simp] lemma mem_openHemisphere {ε : ℝ} {x : unitSphere (n + 1)} :
    x ∈ openHemisphere n ε ↔ 0 < ε * x.1 (Fin.last (n + 1)) := Iff.rfl
@[simp] lemma mem_equator {x : unitSphere (n + 1)} :
    x ∈ equator n ↔ x.1 (Fin.last (n + 1)) = 0 := Iff.rfl
lemma mem_openUpper {x : unitSphere (n + 1)} : x ∈ openUpper n ↔ 0 < x.1 (Fin.last (n + 1)) := by simp
lemma mem_closedUpper {x : unitSphere (n + 1)} : x ∈ closedUpper n ↔ 0 ≤ x.1 (Fin.last (n + 1)) := by simp
lemma mem_closedLower {x : unitSphere (n + 1)} : x ∈ closedLower n ↔ x.1 (Fin.last (n + 1)) ≤ 0 := by simp

lemma isOpen_openHemisphere (ε : ℝ) : IsOpen (openHemisphere n ε) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_lastCoord)

lemma isOpen_openUpper : IsOpen (openUpper n) := isOpen_openHemisphere 1
lemma isOpen_openLower : IsOpen (openLower n) := isOpen_openHemisphere (-1)

lemma openHemisphere_subset_closedHemisphere (ε : ℝ) : openHemisphere n ε ⊆ closedHemisphere n ε := fun _ hx =>
  mem_closedHemisphere.mpr (mem_openHemisphere.mp hx).le

lemma equator_subset_closedHemisphere (ε : ℝ) : equator n ⊆ closedHemisphere n ε := fun x hx => by
  simp only [mem_equator] at hx; simp [hx]

lemma compl_openHemisphere (ε : ℝ) : (openHemisphere n ε)ᶜ = closedHemisphere n (-ε) := by
  ext x; simp [neg_mul]

lemma disjoint_openHemisphere_closedHemisphere_neg (ε : ℝ) : Disjoint (openHemisphere n ε) (closedHemisphere n (-ε)) := by
  rw [← compl_openHemisphere]; exact disjoint_compl_right

lemma disjoint_openHemisphere_openHemisphere_neg (ε : ℝ) : Disjoint (openHemisphere n ε) (openHemisphere n (-ε)) :=
  (disjoint_openHemisphere_closedHemisphere_neg ε).mono_right (openHemisphere_subset_closedHemisphere _)

lemma disjoint_openHemisphere_equator (ε : ℝ) : Disjoint (openHemisphere n ε) (equator n) :=
  (disjoint_openHemisphere_closedHemisphere_neg ε).mono_right (equator_subset_closedHemisphere _)

lemma closedHemisphere_inter_closedHemisphere_neg {ε : ℝ} (hε : ε ≠ 0) : closedHemisphere n ε ∩ closedHemisphere n (-ε) = equator n := by
  ext x
  simp only [mem_inter_iff, mem_closedHemisphere, neg_mul, Left.nonneg_neg_iff, mem_equator]
  constructor
  · rintro ⟨h1, h2⟩
    have : ε * x.1 (Fin.last (n + 1)) = 0 := le_antisymm h2 h1
    simpa [hε] using this
  · intro h; simp [h]

lemma openLower_subset_closedLower : openLower n ⊆ closedLower n := openHemisphere_subset_closedHemisphere (-1)
lemma equator_subset_closedUpper : equator n ⊆ closedUpper n := equator_subset_closedHemisphere 1
lemma equator_subset_closedLower : equator n ⊆ closedLower n := equator_subset_closedHemisphere (-1)
lemma disjoint_openUpper_openLower : Disjoint (openUpper n) (openLower n) := disjoint_openHemisphere_openHemisphere_neg 1
lemma disjoint_openUpper_closedLower : Disjoint (openUpper n) (closedLower n) := disjoint_openHemisphere_closedHemisphere_neg 1
lemma disjoint_openLower_closedUpper : Disjoint (openLower n) (closedUpper n) := by
  have := disjoint_openHemisphere_closedHemisphere_neg (n := n) (-1); rwa [neg_neg] at this

lemma norm_dropLast_sq (x : unitSphere (n + 1)) :
    ‖dropLast x.1‖ ^ 2 = 1 - x.1 (Fin.last (n + 1)) ^ 2 := by
  have h1 : ‖x.1‖ = 1 := by simp
  have := norm_sq_eq_norm_sq_dropLast_add_sq x.1
  rw [h1, one_pow] at this
  linarith

lemma norm_dropLast_le_one (x : unitSphere (n + 1)) : ‖dropLast x.1‖ ≤ 1 := by
  have := norm_dropLast_sq x
  nlinarith [norm_nonneg (dropLast x.1), sq_nonneg (x.1 (Fin.last (n + 1)))]

lemma norm_dropLast_lt_one {x : unitSphere (n + 1)} (hx : x.1 (Fin.last (n + 1)) ≠ 0) :
    ‖dropLast x.1‖ < 1 := by
  have := norm_dropLast_sq x
  have hp : 0 < x.1 (Fin.last (n + 1)) ^ 2 := by positivity
  nlinarith [norm_nonneg (dropLast x.1)]

lemma norm_dropLast_eq_one_iff {x : unitSphere (n + 1)} :
    ‖dropLast x.1‖ = 1 ↔ x.1 (Fin.last (n + 1)) = 0 := by
  constructor
  · intro h
    have := norm_dropLast_sq x
    rw [h] at this
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linarith)
  · intro h
    exact norm_eq_one_of_sq_eq_one (by rw [norm_dropLast_sq, h]; ring)

def equatorHomeomorphSphere : equator n ≃ₜ unitSphere n where
  toFun x := ⟨dropLast x.1.1, by
    rw [mem_sphere_zero_iff_norm]; exact norm_dropLast_eq_one_iff.mpr x.2⟩
  invFun y := ⟨⟨snoc y.1 0, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_eq_one_of_sq_eq_one (by rw [norm_sq_snoc]; simp)⟩, by simp [equator]⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    change snoc (dropLast x.1.1) 0 = x.1.1
    conv_rhs => rw [← snoc_dropLast x.1.1]
    rw [show x.1.1 (Fin.last (n + 1)) = 0 from x.2]
  right_inv y := by
    apply Subtype.ext
    change dropLast (snoc y.1 0) = y.1
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact Continuous.snoc_comp (by fun_prop) continuous_const

@[simp] lemma equatorHomeomorphSphere_apply_coe (x : equator n) :
    (equatorHomeomorphSphere x : EuclideanSpace ℝ (Fin (n + 1))) = dropLast x.1.1 := rfl

@[simp] lemma equatorHomeomorphSphere_symm_apply_coe (y : unitSphere n) :
    ((equatorHomeomorphSphere (n := n)).symm y : unitSphere (n + 1)).1 = snoc y.1 0 := rfl

def equatorBasepoint : equator n := (equatorHomeomorphSphere (n := n)).symm (northPole n)

lemma equatorBasepoint_coe : (equatorBasepoint (n := n) : unitSphere (n + 1)).1 = snoc (northPole n).1 0 := rfl

end

section

variable {ε : ℝ}

def liftToSphere (ε : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  snoc y (ε * √(1 - ‖y‖ ^ 2))

@[simp] lemma dropLast_liftToSphere (y : EuclideanSpace ℝ (Fin (n + 1))) : dropLast (liftToSphere ε y) = y := by
  simp [liftToSphere]

@[simp] lemma liftToSphere_apply_last (y : EuclideanSpace ℝ (Fin (n + 1))) :
    liftToSphere ε y (Fin.last (n + 1)) = ε * √(1 - ‖y‖ ^ 2) := by
  simp [liftToSphere]

@[fun_prop]
lemma continuous_liftToSphere : Continuous (liftToSphere (n := n) ε) := by
  unfold liftToSphere
  exact Continuous.snoc_comp continuous_id (by fun_prop)

lemma norm_liftToSphere (hε : ε = 1 ∨ ε = -1) {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ ≤ 1) :
    ‖liftToSphere ε y‖ = 1 := by
  apply norm_eq_one_of_sq_eq_one
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  rw [liftToSphere, norm_sq_snoc, mul_pow, Real.sq_sqrt h1, hε2]
  ring

lemma mul_liftToSphere_last (hε : ε = 1 ∨ ε = -1) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ε * liftToSphere ε y (Fin.last (n + 1)) = √(1 - ‖y‖ ^ 2) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [liftToSphere_apply_last, ← mul_assoc, hε2, one_mul]

lemma mul_liftToSphere_last_nonneg (hε : ε = 1 ∨ ε = -1) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ ε * liftToSphere ε y (Fin.last (n + 1)) := by
  rw [mul_liftToSphere_last hε]; exact Real.sqrt_nonneg _

lemma mul_liftToSphere_last_pos (hε : ε = 1 ∨ ε = -1) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : ‖y‖ < 1) : 0 < ε * liftToSphere ε y (Fin.last (n + 1)) := by
  rw [mul_liftToSphere_last hε]
  exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])

lemma liftToSphere_last_eq_zero {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1) :
    liftToSphere ε y (Fin.last (n + 1)) = 0 := by
  simp [hy]

lemma liftToSphere_dropLast (hε : ε = 1 ∨ ε = -1) (x : unitSphere (n + 1)) (hx : x ∈ closedHemisphere n ε) :
    liftToSphere ε (dropLast x.1) = x.1 := by
  rw [liftToSphere]
  conv_rhs => rw [← snoc_dropLast x.1]
  congr 1
  rw [norm_dropLast_sq, sub_sub_cancel, Real.sqrt_sq_eq_abs]
  rw [mem_closedHemisphere] at hx
  rcases hε with rfl | rfl
  · rw [one_mul] at hx ⊢; exact abs_of_nonneg hx
  · rw [neg_one_mul, Left.nonneg_neg_iff] at hx
    rw [abs_of_nonpos hx, neg_one_mul, neg_neg]

def openHemisphereHomeomorphBall (hε : ε = 1 ∨ ε = -1) :
    openHemisphere n ε ≃ₜ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun x := ⟨dropLast x.1.1, by
    rw [mem_ball_zero_iff]
    refine norm_dropLast_lt_one fun h => ?_
    have := x.2; rw [mem_openHemisphere, h, mul_zero] at this; exact lt_irrefl _ this⟩
  invFun y := ⟨⟨liftToSphere ε y.1, by
    rw [mem_sphere_zero_iff_norm]; exact norm_liftToSphere hε (le_of_lt (mem_ball_zero_iff.mp y.2))⟩,
    mul_liftToSphere_last_pos hε (mem_ball_zero_iff.mp y.2)⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact liftToSphere_dropLast hε x.1 (openHemisphere_subset_closedHemisphere ε x.2)
  right_inv y := by
    apply Subtype.ext
    exact dropLast_liftToSphere y.1
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop

@[simp] lemma openHemisphereHomeomorphBall_apply_coe (hε : ε = 1 ∨ ε = -1) (x : openHemisphere n ε) :
    (openHemisphereHomeomorphBall hε x : EuclideanSpace ℝ (Fin (n + 1))) = dropLast x.1.1 := rfl

@[simp] lemma openHemisphereHomeomorphBall_symm_apply_coe (hε : ε = 1 ∨ ε = -1)
    (y : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ((openHemisphereHomeomorphBall (n := n) hε).symm y : unitSphere (n + 1)).1 = liftToSphere ε y.1 := rfl

def closedHemisphereHomeomorphClosedBall (hε : ε = 1 ∨ ε = -1) :
    closedHemisphere n ε ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun x := ⟨dropLast x.1.1, by rw [mem_closedBall_zero_iff]; exact norm_dropLast_le_one x.1⟩
  invFun y := ⟨⟨liftToSphere ε y.1, by
    rw [mem_sphere_zero_iff_norm]; exact norm_liftToSphere hε (mem_closedBall_zero_iff.mp y.2)⟩,
    mul_liftToSphere_last_nonneg hε y.1⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact liftToSphere_dropLast hε x.1 x.2
  right_inv y := by
    apply Subtype.ext
    exact dropLast_liftToSphere y.1
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop

@[simp] lemma closedHemisphereHomeomorphClosedBall_apply_coe (hε : ε = 1 ∨ ε = -1) (x : closedHemisphere n ε) :
    (closedHemisphereHomeomorphClosedBall hε x : EuclideanSpace ℝ (Fin (n + 1))) = dropLast x.1.1 := rfl

@[simp] lemma closedHemisphereHomeomorphClosedBall_symm_apply_coe (hε : ε = 1 ∨ ε = -1)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ((closedHemisphereHomeomorphClosedBall (n := n) hε).symm y : unitSphere (n + 1)).1 = liftToSphere ε y.1 := rfl

def openUpperHomeomorphBall : openUpper n ≃ₜ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := openHemisphereHomeomorphBall (Or.inl rfl)
def openLowerHomeomorphBall : openLower n ≃ₜ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := openHemisphereHomeomorphBall (Or.inr rfl)

@[simp] lemma openUpperHomeomorphBall_apply_coe (x : openUpper n) :
    (openUpperHomeomorphBall x : EuclideanSpace ℝ (Fin (n + 1))) = dropLast x.1.1 := rfl
@[simp] lemma openLowerHomeomorphBall_apply_coe (x : openLower n) :
    (openLowerHomeomorphBall x : EuclideanSpace ℝ (Fin (n + 1))) = dropLast x.1.1 := rfl
@[simp] lemma openUpperHomeomorphBall_symm_apply_coe (y : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ((openUpperHomeomorphBall (n := n)).symm y : unitSphere (n + 1)).1 = snoc y.1 (√(1 - ‖y.1‖ ^ 2)) := by
  change liftToSphere 1 y.1 = _; simp [liftToSphere]
@[simp] lemma openLowerHomeomorphBall_symm_apply_coe (y : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ((openLowerHomeomorphBall (n := n)).symm y : unitSphere (n + 1)).1 = snoc y.1 (-√(1 - ‖y.1‖ ^ 2)) := by
  change liftToSphere (-1) y.1 = _; simp [liftToSphere]

end

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def rayExitParam (c x : F) : ℝ :=
  (-⟪c, x - c⟫ + √(⟪c, x - c⟫ ^ 2 + ‖x - c‖ ^ 2 * (1 - ‖c‖ ^ 2))) / ‖x - c‖ ^ 2

def radialProjection (c x : F) : F := c + rayExitParam c x • (x - c)

def radialProjectionHomotopy (c : F) (s : ℝ) (x : F) : F := x + s • (radialProjection c x - x)

lemma radialProjectionHomotopy_zero (c x : F) : radialProjectionHomotopy c 0 x = x := by simp [radialProjectionHomotopy]

lemma radialProjectionHomotopy_one (c x : F) : radialProjectionHomotopy c 1 x = radialProjection c x := by simp [radialProjectionHomotopy]

lemma radialProjectionHomotopy_eq (c : F) (s : ℝ) (x : F) :
    radialProjectionHomotopy c s x = c + (1 + s * (rayExitParam c x - 1)) • (x - c) := by
  simp only [radialProjectionHomotopy, radialProjection]
  module

lemma radialProjectionHomotopy_eq_lineMap (c : F) (s : ℝ) (x : F) :
    radialProjectionHomotopy c s x = (1 - s) • x + s • radialProjection c x := by
  simp only [radialProjectionHomotopy]
  module

lemma continuousOn_rayExitParam (c : F) : ContinuousOn (rayExitParam c) {c}ᶜ := by
  unfold rayExitParam
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
  intro x hx
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

lemma continuousOn_radialProjectionHomotopy (c : F) : ContinuousOn (fun q : ℝ × F => radialProjectionHomotopy c q.1 q.2) {q | q.2 ≠ c} := by
  have hT : ContinuousOn (fun q : ℝ × F => rayExitParam c q.2) {q | q.2 ≠ c} :=
    (continuousOn_rayExitParam c).comp continuous_snd.continuousOn fun q hq => hq
  simp only [radialProjectionHomotopy_eq]
  refine continuousOn_const.add (ContinuousOn.smul ?_ (Continuous.continuousOn (by fun_prop)))
  exact continuousOn_const.add (continuous_fst.continuousOn.mul (hT.sub continuousOn_const))

variable {c x : F}

private lemma norm_sub_sq_mul_rayExitParam_eq_and_nonneg (hc : ‖c‖ ≤ 1) (hx : x ≠ c) :
    ‖x - c‖ ^ 2 * rayExitParam c x =
      -⟪c, x - c⟫ + √(⟪c, x - c⟫ ^ 2 + ‖x - c‖ ^ 2 * (1 - ‖c‖ ^ 2)) ∧
    0 ≤ ⟪c, x - c⟫ ^ 2 + ‖x - c‖ ^ 2 * (1 - ‖c‖ ^ 2) := by
  have ha : ‖x - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  refine ⟨by rw [rayExitParam, mul_div_cancel₀ _ ha], ?_⟩
  have : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  positivity

lemma quadratic_rayExitParam_eq_zero (hc : ‖c‖ ≤ 1) (hx : x ≠ c) :
    ‖x - c‖ ^ 2 * rayExitParam c x ^ 2 + 2 * ⟪c, x - c⟫ * rayExitParam c x - (1 - ‖c‖ ^ 2) = 0 := by
  obtain ⟨h1, hD⟩ := norm_sub_sq_mul_rayExitParam_eq_and_nonneg hc hx
  have ha : ‖x - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  have hsq := Real.sq_sqrt hD
  set D := ⟪c, x - c⟫ ^ 2 + ‖x - c‖ ^ 2 * (1 - ‖c‖ ^ 2)
  set a := ‖x - c‖ ^ 2
  set b := ⟪c, x - c⟫
  set t := rayExitParam c x
  have key : a * (a * t ^ 2 + 2 * b * t - (1 - ‖c‖ ^ 2)) = 0 := by
    have : a * (a * t ^ 2 + 2 * b * t - (1 - ‖c‖ ^ 2)) = (a * t) ^ 2 + 2 * b * (a * t) - a * (1 - ‖c‖ ^ 2) := by
      ring
    rw [this, h1]
    linear_combination hsq
  exact (mul_eq_zero.mp key).resolve_left ha

lemma norm_sub_sq_mul_rayExitParam_add_inner_nonneg (hc : ‖c‖ ≤ 1) (hx : x ≠ c) : 0 ≤ ‖x - c‖ ^ 2 * rayExitParam c x + ⟪c, x - c⟫ := by
  obtain ⟨h1, hD⟩ := norm_sub_sq_mul_rayExitParam_eq_and_nonneg hc hx
  rw [h1]
  linarith [Real.sqrt_nonneg (⟪c, x - c⟫ ^ 2 + ‖x - c‖ ^ 2 * (1 - ‖c‖ ^ 2))]

lemma norm_sq_sub_one_eq (c x : F) :
    ‖x‖ ^ 2 - 1 = ‖x - c‖ ^ 2 + 2 * ⟪c, x - c⟫ - (1 - ‖c‖ ^ 2) := by
  have : x = c + (x - c) := by abel
  conv_lhs => rw [this]
  rw [norm_add_sq_real]
  ring

lemma norm_radialProjection (hc : ‖c‖ ≤ 1) (hx : x ≠ c) : ‖radialProjection c x‖ = 1 := by
  apply norm_eq_one_of_sq_eq_one
  rw [radialProjection, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linear_combination quadratic_rayExitParam_eq_zero hc hx

lemma one_le_rayExitParam (hc : ‖c‖ < 1) (hx : x ≠ c) (hx1 : ‖x‖ ≤ 1) : 1 ≤ rayExitParam c x := by
  have hq := quadratic_rayExitParam_eq_zero hc.le hx
  have hr := norm_sub_sq_mul_rayExitParam_add_inner_nonneg hc.le hx
  have h1 := norm_sq_sub_one_eq c x
  have ha : 0 < ‖x - c‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hx); positivity
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  set a := ‖x - c‖ ^ 2
  set b := ⟪c, x - c⟫
  set t := rayExitParam c x
  by_contra h
  push Not at h
  have h3 : 0 < a * (1 - t) := mul_pos ha (by linarith)
  nlinarith [h3, sub_pos.mpr h]

lemma rayExitParam_eq_one (hc : ‖c‖ < 1) (hx1 : ‖x‖ = 1) : rayExitParam c x = 1 := by
  have hx : x ≠ c := by rintro rfl; exact (lt_irrefl _) (hx1 ▸ hc)
  have ht := one_le_rayExitParam hc hx hx1.le
  have hq := quadratic_rayExitParam_eq_zero hc.le hx
  have h1 := norm_sq_sub_one_eq c x
  rw [hx1, one_pow, sub_self] at h1
  have ha : 0 < ‖x - c‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hx); positivity
  have hd : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  set a := ‖x - c‖ ^ 2
  set b := ⟪c, x - c⟫
  set t := rayExitParam c x
  by_contra h
  have ht' : 1 < t := lt_of_le_of_ne ht (Ne.symm h)
  have : 0 < (t - 1) * ((1 - ‖c‖ ^ 2) + a * t) := mul_pos (by linarith) (by positivity)
  nlinarith [this]

lemma radialProjection_eq_self (hc : ‖c‖ < 1) (hx1 : ‖x‖ = 1) : radialProjection c x = x := by
  rw [radialProjection, rayExitParam_eq_one hc hx1, one_smul, add_sub_cancel]

lemma radialProjectionHomotopy_eq_self (hc : ‖c‖ < 1) (hx1 : ‖x‖ = 1) (s : ℝ) : radialProjectionHomotopy c s x = x := by
  rw [radialProjectionHomotopy, radialProjection_eq_self hc hx1, sub_self, smul_zero, add_zero]

lemma radialProjectionHomotopy_ne (hc : ‖c‖ < 1) (hx : x ≠ c) (hx1 : ‖x‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) : radialProjectionHomotopy c s x ≠ c := by
  rw [radialProjectionHomotopy_eq]
  intro h
  have h' : (1 + s * (rayExitParam c x - 1)) • (x - c) = 0 := by
    have := congrArg (fun z => z - c) h
    simpa using this
  rcases smul_eq_zero.mp h' with h0 | h0
  · have : 0 ≤ s * (rayExitParam c x - 1) := mul_nonneg hs (by linarith [one_le_rayExitParam hc hx hx1])
    linarith
  · exact hx (sub_eq_zero.mp h0)

lemma norm_radialProjectionHomotopy_le (hc : ‖c‖ < 1) (hx : x ≠ c) (hx1 : ‖x‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖radialProjectionHomotopy c s x‖ ≤ 1 := by
  rw [radialProjectionHomotopy_eq_lineMap]
  calc ‖(1 - s) • x + s • radialProjection c x‖ ≤ ‖(1 - s) • x‖ + ‖s • radialProjection c x‖ := norm_add_le _ _
    _ = (1 - s) * ‖x‖ + s * ‖radialProjection c x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_nonneg hs0]
    _ ≤ (1 - s) * 1 + s * 1 := by
      gcongr
      exact (norm_radialProjection hc.le hx).le
    _ = 1 := by ring

end

section

variable {ε τ : ℝ}

lemma dropLast_ne_dropLast (hε : ε = 1 ∨ ε = -1) {p x : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε)
    (hx : x ∈ closedHemisphere n ε) (hne : x ≠ p) : dropLast x.1 ≠ dropLast p.1 := by
  intro h
  apply hne
  apply Subtype.ext
  rw [← liftToSphere_dropLast hε x hx, ← liftToSphere_dropLast hε p (openHemisphere_subset_closedHemisphere ε hp), h]

lemma norm_dropLast_lt_one_of_mem_openHemisphere {p : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε) :
    ‖dropLast p.1‖ < 1 :=
  norm_dropLast_lt_one fun h => by rw [mem_openHemisphere, h, mul_zero] at hp; exact lt_irrefl _ hp

lemma not_mem_equator_of_mem_openHemisphere {p : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε) :
    p ∉ equator n :=
  fun h => (disjoint_openHemisphere_equator ε).ne_of_mem hp h rfl

lemma ne_of_mem_equator {p x : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε) (hx : x ∈ equator n) :
    x ≠ p :=
  fun h => not_mem_equator_of_mem_openHemisphere hp (h ▸ hx)

lemma ne_of_mem_closedHemisphere_neg {p x : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε) (hx : x ∈ closedHemisphere n (-ε)) :
    x ≠ p :=
  fun h => (disjoint_openHemisphere_closedHemisphere_neg ε).ne_of_mem hp hx h.symm

lemma mem_equator_of_mul_eq_zero (hε : ε = 1 ∨ ε = -1) {x : unitSphere (n + 1)}
    (h : ε * x.1 (Fin.last (n + 1)) = 0) : x ∈ equator n := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  simpa [hε0] using h

def hemisphereDeformation (ε : ℝ) (p : unitSphere (n + 1)) (s : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  liftToSphere ε (radialProjectionHomotopy (dropLast p.1) s (dropLast x))

@[simp] lemma dropLast_hemisphereDeformation (p : unitSphere (n + 1)) (s : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    dropLast (hemisphereDeformation ε p s x) = radialProjectionHomotopy (dropLast p.1) s (dropLast x) := by
  simp [hemisphereDeformation]

lemma continuousOn_hemisphereDeformation (p : unitSphere (n + 1)) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1 + 1)) => hemisphereDeformation ε p q.1 q.2)
      {q | dropLast q.2 ≠ dropLast p.1} := by
  unfold hemisphereDeformation
  refine continuous_liftToSphere.comp_continuousOn ?_
  have hf : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1 + 1)) => (q.1, dropLast q.2) := by
    fun_prop
  exact (continuousOn_radialProjectionHomotopy (dropLast p.1)).comp hf.continuousOn fun q hq => hq

section

variable (hε : ε = 1 ∨ ε = -1) {p x : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε)
  (hx : x ∈ closedHemisphere n ε) (hne : x ≠ p)
include hε hp hx hne

lemma norm_hemisphereDeformation {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ‖hemisphereDeformation ε p s x.1‖ = 1 :=
  norm_liftToSphere hε (norm_radialProjectionHomotopy_le (norm_dropLast_lt_one_of_mem_openHemisphere hp) (dropLast_ne_dropLast hε hp hx hne)
    (norm_dropLast_le_one x) hs0 hs1)

lemma hemisphereDeformation_ne {s : ℝ} (hs0 : 0 ≤ s) : hemisphereDeformation ε p s x.1 ≠ p.1 := fun h =>
  radialProjectionHomotopy_ne (norm_dropLast_lt_one_of_mem_openHemisphere hp) (dropLast_ne_dropLast hε hp hx hne) (norm_dropLast_le_one x)
    hs0 (by simpa using congrArg dropLast h)

omit hp hne in
lemma hemisphereDeformation_zero : hemisphereDeformation ε p 0 x.1 = x.1 := by
  rw [hemisphereDeformation, radialProjectionHomotopy_zero, liftToSphere_dropLast hε x hx]

lemma hemisphereDeformation_one_apply_last : hemisphereDeformation ε p 1 x.1 (Fin.last (n + 1)) = 0 := by
  rw [hemisphereDeformation, radialProjectionHomotopy_one]
  exact liftToSphere_last_eq_zero (norm_radialProjection (norm_dropLast_lt_one_of_mem_openHemisphere hp).le
    (dropLast_ne_dropLast hε hp hx hne))

end

lemma mul_hemisphereDeformation_last_nonneg (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    0 ≤ ε * hemisphereDeformation ε p s x (Fin.last (n + 1)) :=
  mul_liftToSphere_last_nonneg hε _

lemma hemisphereDeformation_of_mem_equator (hε : ε = 1 ∨ ε = -1) {p x : unitSphere (n + 1)}
    (hp : p ∈ openHemisphere n ε) (hxe : x ∈ equator n) (s : ℝ) : hemisphereDeformation ε p s x.1 = x.1 := by
  rw [hemisphereDeformation, radialProjectionHomotopy_eq_self (norm_dropLast_lt_one_of_mem_openHemisphere hp) (norm_dropLast_eq_one_iff.mpr hxe),
    liftToSphere_dropLast hε x (equator_subset_closedHemisphere ε hxe)]

def puncturedClosedHemisphereRetraction (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε) :
    C(↥(closedHemisphere n ε \ {p}), ↥(equator n)) where
  toFun x := ⟨⟨hemisphereDeformation ε p 1 x.1.1, by
      rw [mem_sphere_zero_iff_norm]
      exact norm_hemisphereDeformation hε hp x.2.1 x.2.2 zero_le_one le_rfl⟩,
    hemisphereDeformation_one_apply_last hε hp x.2.1 x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuousOn_hemisphereDeformation (ε := ε) p).comp_continuous
      (f := fun x : ↥(closedHemisphere n ε \ {p}) => ((1 : ℝ), x.1.1)) (by fun_prop)
      fun x => dropLast_ne_dropLast hε hp x.2.1 x.2.2

@[simp] lemma puncturedClosedHemisphereRetraction_apply_coe (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1))
    (hp : p ∈ openHemisphere n ε) (x : ↥(closedHemisphere n ε \ {p})) :
    ((puncturedClosedHemisphereRetraction hε p hp x : unitSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1))) =
      hemisphereDeformation ε p 1 x.1.1 := rfl

def equatorInclusionPunctured (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε) :
    C(↥(equator n), ↥(closedHemisphere n ε \ {p})) where
  toFun x := ⟨x.1, equator_subset_closedHemisphere ε x.2, fun h => ne_of_mem_equator hp x.2 h⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

@[simp] lemma equatorInclusionPunctured_apply_coe (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε)
    (x : equator n) : (equatorInclusionPunctured p hp x : unitSphere (n + 1)) = x.1 := rfl

lemma puncturedClosedHemisphereRetraction_comp_equatorInclusionPunctured (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1))
    (hp : p ∈ openHemisphere n ε) :
    (puncturedClosedHemisphereRetraction hε p hp).comp (equatorInclusionPunctured p hp) = ContinuousMap.id _ := by
  ext x : 1
  apply Subtype.ext; apply Subtype.ext
  exact hemisphereDeformation_of_mem_equator hε hp x.2 1

def puncturedClosedHemisphereHomotopyRel (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε) :
    (ContinuousMap.id ↥(closedHemisphere n ε \ {p})).HomotopyRel
      ((equatorInclusionPunctured p hp).comp (puncturedClosedHemisphereRetraction hε p hp)) (Subtype.val ⁻¹' equator n) where
  toFun q := ⟨⟨hemisphereDeformation ε p q.1 q.2.1.1, by
      rw [mem_sphere_zero_iff_norm]
      exact norm_hemisphereDeformation hε hp q.2.2.1 q.2.2.2 q.1.2.1 q.1.2.2⟩,
    mul_hemisphereDeformation_last_nonneg hε p _ _,
    fun h => hemisphereDeformation_ne hε hp q.2.2.1 q.2.2.2 q.1.2.1 (congrArg Subtype.val h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuousOn_hemisphereDeformation (ε := ε) p).comp_continuous
      (f := fun q : I × ↥(closedHemisphere n ε \ {p}) => ((q.1 : ℝ), q.2.1.1)) (by fun_prop)
      fun q => dropLast_ne_dropLast hε hp q.2.2.1 q.2.2.2
  map_zero_left x := by
    apply Subtype.ext; apply Subtype.ext
    exact hemisphereDeformation_zero hε x.2.1
  map_one_left x := rfl
  prop' t x hx := by
    apply Subtype.ext; apply Subtype.ext
    exact hemisphereDeformation_of_mem_equator hε hp hx t

@[simp] lemma puncturedClosedHemisphereHomotopyRel_apply_coe (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1))
    (hp : p ∈ openHemisphere n ε) (q : I × ↥(closedHemisphere n ε \ {p})) :
    ((puncturedClosedHemisphereHomotopyRel hε p hp q : unitSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1))) =
      hemisphereDeformation ε p q.1 q.2.1.1 := rfl

def equatorHomotopyEquivPunctured (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1))
    (hp : p ∈ openHemisphere n ε) : ↥(equator n) ≃ₕ ↥(closedHemisphere n ε \ {p}) where
  toFun := equatorInclusionPunctured p hp
  invFun := puncturedClosedHemisphereRetraction hε p hp
  left_inv := by rw [puncturedClosedHemisphereRetraction_comp_equatorInclusionPunctured]
  right_inv := ⟨(puncturedClosedHemisphereHomotopyRel hε p hp).toHomotopy.symm⟩

def puncturedSphereDeformation (ε : ℝ) (p : unitSphere (n + 1)) (s : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  if 0 ≤ ε * x (Fin.last (n + 1)) then hemisphereDeformation ε p s x else x

lemma puncturedSphereDeformation_of_mem_closedHemisphere {p x : unitSphere (n + 1)} (hx : x ∈ closedHemisphere n ε) (s : ℝ) :
    puncturedSphereDeformation ε p s x.1 = hemisphereDeformation ε p s x.1 := if_pos hx

lemma puncturedSphereDeformation_of_not_mem_closedHemisphere {p x : unitSphere (n + 1)} (hx : x ∉ closedHemisphere n ε) (s : ℝ) :
    puncturedSphereDeformation ε p s x.1 = x.1 := if_neg hx

section

variable (hε : ε = 1 ∨ ε = -1) {p x : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε) (hne : x ≠ p)
include hε hp hne

lemma norm_puncturedSphereDeformation {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ‖puncturedSphereDeformation ε p s x.1‖ = 1 := by
  by_cases hx : x ∈ closedHemisphere n ε
  · rw [puncturedSphereDeformation_of_mem_closedHemisphere hx]; exact norm_hemisphereDeformation hε hp hx hne hs0 hs1
  · rw [puncturedSphereDeformation_of_not_mem_closedHemisphere hx]; simp

lemma puncturedSphereDeformation_ne {s : ℝ} (hs0 : 0 ≤ s) : puncturedSphereDeformation ε p s x.1 ≠ p.1 := by
  by_cases hx : x ∈ closedHemisphere n ε
  · rw [puncturedSphereDeformation_of_mem_closedHemisphere hx]; exact hemisphereDeformation_ne hε hp hx hne hs0
  · rw [puncturedSphereDeformation_of_not_mem_closedHemisphere hx]; exact fun h => hne (Subtype.ext h)

omit hp hne in
lemma puncturedSphereDeformation_zero : puncturedSphereDeformation ε p 0 x.1 = x.1 := by
  by_cases hx : x ∈ closedHemisphere n ε
  · rw [puncturedSphereDeformation_of_mem_closedHemisphere hx]; exact hemisphereDeformation_zero hε hx
  · rw [puncturedSphereDeformation_of_not_mem_closedHemisphere hx]

omit hne in
lemma puncturedSphereDeformation_of_mem_closedHemisphere_neg (hx : x ∈ closedHemisphere n (-ε)) (s : ℝ) : puncturedSphereDeformation ε p s x.1 = x.1 := by
  by_cases hx' : x ∈ closedHemisphere n ε
  · rw [puncturedSphereDeformation_of_mem_closedHemisphere hx']
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have : x ∈ equator n := by rw [← closedHemisphere_inter_closedHemisphere_neg hε0]; exact ⟨hx', hx⟩
    exact hemisphereDeformation_of_mem_equator hε hp this s
  · rw [puncturedSphereDeformation_of_not_mem_closedHemisphere hx']

lemma mul_puncturedSphereDeformation_one_last_nonpos : ε * puncturedSphereDeformation ε p 1 x.1 (Fin.last (n + 1)) ≤ 0 := by
  by_cases hx : x ∈ closedHemisphere n ε
  · rw [puncturedSphereDeformation_of_mem_closedHemisphere hx, hemisphereDeformation_one_apply_last hε hp hx hne, mul_zero]
  · rw [puncturedSphereDeformation_of_not_mem_closedHemisphere hx]; exact le_of_not_ge hx

omit hp hne in
lemma puncturedSphereDeformation_ne_of_mem_openHemisphere_neg {p' : unitSphere (n + 1)} (hp' : p' ∈ openHemisphere n (-ε))
    (hx : x ≠ p') (s : ℝ) : puncturedSphereDeformation ε p s x.1 ≠ p'.1 := by
  by_cases hxc : x ∈ closedHemisphere n ε
  · rw [puncturedSphereDeformation_of_mem_closedHemisphere hxc]
    intro h
    have h1 := mul_hemisphereDeformation_last_nonneg hε p s x.1
    rw [h] at h1
    rw [mem_openHemisphere, neg_mul] at hp'
    linarith
  · rw [puncturedSphereDeformation_of_not_mem_closedHemisphere hxc]; exact fun h => hx (Subtype.ext h)

end

lemma continuous_puncturedSphereDeformation (hε : ε = 1 ∨ ε = -1) {p : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε) :
    Continuous fun q : I × ↥({p}ᶜ : Set (unitSphere (n + 1))) => puncturedSphereDeformation ε p q.1 q.2.1.1 := by
  have hg : Continuous fun q : I × ↥({p}ᶜ : Set (unitSphere (n + 1))) =>
      ε * q.2.1.1 (Fin.last (n + 1)) := by fun_prop
  have hf' : ContinuousOn (fun q : I × ↥({p}ᶜ : Set (unitSphere (n + 1))) =>
      hemisphereDeformation ε p q.1 q.2.1.1) {q | 0 ≤ ε * q.2.1.1 (Fin.last (n + 1))} := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuousOn_hemisphereDeformation (ε := ε) p).comp_continuous
      (f := fun q : ↥{q : I × ↥({p}ᶜ : Set (unitSphere (n + 1))) |
          0 ≤ ε * q.2.1.1 (Fin.last (n + 1))} => ((q.1.1 : ℝ), q.1.2.1.1)) (by fun_prop)
      (fun q => dropLast_ne_dropLast hε hp (x := q.1.2.1)
        (show 0 ≤ ε * q.1.2.1.1 (Fin.last (n + 1)) from q.2) q.1.2.2)
  have hg' : Continuous fun q : I × ↥({p}ᶜ : Set (unitSphere (n + 1))) => q.2.1.1 := by fun_prop
  refine continuous_if_le (f := fun _ => (0 : ℝ))
    (g := fun q : I × ↥({p}ᶜ : Set (unitSphere (n + 1))) => ε * q.2.1.1 (Fin.last (n + 1)))
    (f' := fun q : I × ↥({p}ᶜ : Set (unitSphere (n + 1))) => hemisphereDeformation ε p q.1 q.2.1.1)
    (g' := fun q : I × ↥({p}ᶜ : Set (unitSphere (n + 1))) => q.2.1.1)
    continuous_const hg hf' hg'.continuousOn ?_
  intro q hq
  exact hemisphereDeformation_of_mem_equator hε hp (mem_equator_of_mul_eq_zero hε hq.symm) _

lemma ne_of_mem_closedHemisphere_of_eq_neg {p x : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε) (hτ : τ = -ε)
    (hx : x ∈ closedHemisphere n τ) : x ≠ p := by
  subst hτ; exact ne_of_mem_closedHemisphere_neg hp hx

lemma mk_mem_closedHemisphere_of_mul_le_zero (hτ : τ = -ε) {v : EuclideanSpace ℝ (Fin (n + 1 + 1))}
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) (h : ε * v (Fin.last (n + 1)) ≤ 0) :
    (⟨v, hv⟩ : unitSphere (n + 1)) ∈ closedHemisphere n τ := by
  subst hτ; rw [mem_closedHemisphere, neg_mul, Left.nonneg_neg_iff]; exact h

lemma mem_closedHemisphere_neg_of_eq_neg (hτ : τ = -ε) {x : unitSphere (n + 1)} (h : x ∈ closedHemisphere n τ) :
    x ∈ closedHemisphere n (-ε) := hτ ▸ h

lemma mem_openHemisphere_neg_of_eq_neg (hτ : τ = -ε) {x : unitSphere (n + 1)} (h : x ∈ openHemisphere n τ) :
    x ∈ openHemisphere n (-ε) := hτ ▸ h

def oppositeCapInclusionPunctured (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε) (hτ : τ = -ε) :
    C(↥(closedHemisphere n τ), ↥({p}ᶜ : Set (unitSphere (n + 1)))) where
  toFun x := ⟨x.1, ne_of_mem_closedHemisphere_of_eq_neg hp hτ x.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

@[simp] lemma oppositeCapInclusionPunctured_apply_coe (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε)
    (hτ : τ = -ε) (x : closedHemisphere n τ) : (oppositeCapInclusionPunctured p hp hτ x : unitSphere (n + 1)) = x.1 := rfl

def retractionOntoOppositeCap (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε)
    (hτ : τ = -ε) : C(↥({p}ᶜ : Set (unitSphere (n + 1))), ↥(closedHemisphere n τ)) where
  toFun x := ⟨⟨puncturedSphereDeformation ε p 1 x.1.1, by
      rw [mem_sphere_zero_iff_norm]; exact norm_puncturedSphereDeformation hε hp x.2 zero_le_one le_rfl⟩,
      mk_mem_closedHemisphere_of_mul_le_zero hτ _ (mul_puncturedSphereDeformation_one_last_nonpos hε hp x.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_puncturedSphereDeformation hε hp).comp
      ((continuous_const (y := (1 : I))).prodMk continuous_id)

@[simp] lemma retractionOntoOppositeCap_apply_coe (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1))
    (hp : p ∈ openHemisphere n ε) (hτ : τ = -ε) (x : ↥({p}ᶜ : Set (unitSphere (n + 1)))) :
    ((retractionOntoOppositeCap hε p hp hτ x : unitSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1))) =
      puncturedSphereDeformation ε p 1 x.1.1 := rfl

lemma retractionOntoOppositeCap_comp_oppositeCapInclusionPunctured (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1))
    (hp : p ∈ openHemisphere n ε) (hτ : τ = -ε) :
    (retractionOntoOppositeCap hε p hp hτ).comp (oppositeCapInclusionPunctured p hp hτ) = ContinuousMap.id _ := by
  ext x : 1
  apply Subtype.ext; apply Subtype.ext
  exact puncturedSphereDeformation_of_mem_closedHemisphere_neg hε hp (mem_closedHemisphere_neg_of_eq_neg hτ x.2) 1

def deformationRetractOntoOppositeCap (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε)
    (hτ : τ = -ε) :
    (ContinuousMap.id ↥({p}ᶜ : Set (unitSphere (n + 1)))).HomotopyRel
      ((oppositeCapInclusionPunctured p hp hτ).comp (retractionOntoOppositeCap hε p hp hτ))
      (Subtype.val ⁻¹' closedHemisphere n τ) where
  toFun q := ⟨⟨puncturedSphereDeformation ε p q.1 q.2.1.1, by
      rw [mem_sphere_zero_iff_norm]; exact norm_puncturedSphereDeformation hε hp q.2.2 q.1.2.1 q.1.2.2⟩,
    fun h => puncturedSphereDeformation_ne hε hp q.2.2 q.1.2.1 (congrArg Subtype.val h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_puncturedSphereDeformation hε hp
  map_zero_left x := by
    apply Subtype.ext; apply Subtype.ext
    exact puncturedSphereDeformation_zero hε
  map_one_left x := rfl
  prop' t x hx := by
    apply Subtype.ext; apply Subtype.ext
    exact puncturedSphereDeformation_of_mem_closedHemisphere_neg hε hp (mem_closedHemisphere_neg_of_eq_neg hτ hx) t

@[simp] lemma deformationRetractOntoOppositeCap_apply_coe (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1))
    (hp : p ∈ openHemisphere n ε) (hτ : τ = -ε) (q : I × ↥({p}ᶜ : Set (unitSphere (n + 1)))) :
    ((deformationRetractOntoOppositeCap hε p hp hτ q : unitSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1))) =
      puncturedSphereDeformation ε p q.1 q.2.1.1 := rfl

def oppositeCapHomotopyEquivPunctured (hε : ε = 1 ∨ ε = -1) (p : unitSphere (n + 1))
    (hp : p ∈ openHemisphere n ε) (hτ : τ = -ε) :
    ↥(closedHemisphere n τ) ≃ₕ ↥({p}ᶜ : Set (unitSphere (n + 1))) where
  toFun := oppositeCapInclusionPunctured p hp hτ
  invFun := retractionOntoOppositeCap hε p hp hτ
  left_inv := by rw [retractionOntoOppositeCap_comp_oppositeCapInclusionPunctured]
  right_inv := ⟨(deformationRetractOntoOppositeCap hε p hp hτ).toHomotopy.symm⟩

section

variable (hε : ε = 1 ∨ ε = -1) {p : unitSphere (n + 1)} (hp : p ∈ openHemisphere n ε) (hτ : τ = -ε)

lemma deformationRetractOntoOppositeCap_apply_of_mem (t : I) (x : ↥({p}ᶜ : Set (unitSphere (n + 1))))
    (hx : (x : unitSphere (n + 1)) ∈ closedHemisphere n τ) : deformationRetractOntoOppositeCap hε p hp hτ (t, x) = x :=
  (deformationRetractOntoOppositeCap hε p hp hτ).eq_fst t hx

lemma deformationRetractOntoOppositeCap_ne (p' : unitSphere (n + 1)) (hp' : p' ∈ openHemisphere n τ) (t : I)
    (x : ↥({p}ᶜ : Set (unitSphere (n + 1)))) (hx : (x : unitSphere (n + 1)) ≠ p') :
    (deformationRetractOntoOppositeCap hε p hp hτ (t, x) : unitSphere (n + 1)) ≠ p' :=
  fun h => puncturedSphereDeformation_ne_of_mem_openHemisphere_neg hε (p := p) (mem_openHemisphere_neg_of_eq_neg hτ hp') hx (t : ℝ)
    (congrArg Subtype.val h)

end

section

private lemma one_eq_one_or_eq_neg_one : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
private lemma neg_one_eq_one_or_eq_neg_one : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
private lemma neg_one_eq_neg_one : (-1 : ℝ) = -(1 : ℝ) := rfl
private lemma one_eq_neg_neg_one : (1 : ℝ) = -(-1 : ℝ) := by norm_num

def equatorHomotopyEquivUpperCapPunctured (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) :
    ↥(equator n) ≃ₕ ↥(closedUpper n \ {p}) := equatorHomotopyEquivPunctured one_eq_one_or_eq_neg_one p hp

@[simp] lemma equatorHomotopyEquivUpperCapPunctured_apply_coe (p : unitSphere (n + 1)) (hp : p ∈ openUpper n)
    (x : equator n) : (equatorHomotopyEquivUpperCapPunctured p hp x : unitSphere (n + 1)) = x.1 := rfl

def retractionOntoLowerCap (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) :
    C(↥({p}ᶜ : Set (unitSphere (n + 1))), ↥(closedLower n)) := retractionOntoOppositeCap one_eq_one_or_eq_neg_one p hp neg_one_eq_neg_one

def lowerCapInclusionPunctured (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) :
    C(↥(closedLower n), ↥({p}ᶜ : Set (unitSphere (n + 1)))) := oppositeCapInclusionPunctured p hp neg_one_eq_neg_one

def deformationRetractOntoLowerCap (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) :
    (ContinuousMap.id ↥({p}ᶜ : Set (unitSphere (n + 1)))).HomotopyRel
      ((lowerCapInclusionPunctured p hp).comp (retractionOntoLowerCap p hp)) (Subtype.val ⁻¹' closedLower n) :=
  deformationRetractOntoOppositeCap one_eq_one_or_eq_neg_one p hp neg_one_eq_neg_one

def lowerCapHomotopyEquivPunctured (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) :
    ↥(closedLower n) ≃ₕ ↥({p}ᶜ : Set (unitSphere (n + 1))) := oppositeCapHomotopyEquivPunctured one_eq_one_or_eq_neg_one p hp neg_one_eq_neg_one

@[simp] lemma lowerCapHomotopyEquivPunctured_apply_coe (p : unitSphere (n + 1)) (hp : p ∈ openUpper n)
    (x : closedLower n) : (lowerCapHomotopyEquivPunctured p hp x : unitSphere (n + 1)) = x.1 := rfl

@[simp] lemma deformationRetractOntoLowerCap_apply_coe (p : unitSphere (n + 1)) (hp : p ∈ openUpper n)
    (q : I × ↥({p}ᶜ : Set (unitSphere (n + 1)))) :
    ((deformationRetractOntoLowerCap p hp q : unitSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1))) =
      puncturedSphereDeformation 1 p q.1 q.2.1.1 := rfl

def retractionOntoUpperCap (q : unitSphere (n + 1)) (hq : q ∈ openLower n) :
    C(↥({q}ᶜ : Set (unitSphere (n + 1))), ↥(closedUpper n)) := retractionOntoOppositeCap neg_one_eq_one_or_eq_neg_one q hq one_eq_neg_neg_one

def upperCapInclusionPunctured (q : unitSphere (n + 1)) (hq : q ∈ openLower n) :
    C(↥(closedUpper n), ↥({q}ᶜ : Set (unitSphere (n + 1)))) := oppositeCapInclusionPunctured q hq one_eq_neg_neg_one

lemma retractionOntoUpperCap_comp_upperCapInclusionPunctured (q : unitSphere (n + 1)) (hq : q ∈ openLower n) :
    (retractionOntoUpperCap q hq).comp (upperCapInclusionPunctured q hq) = ContinuousMap.id _ :=
  retractionOntoOppositeCap_comp_oppositeCapInclusionPunctured neg_one_eq_one_or_eq_neg_one q hq one_eq_neg_neg_one

def deformationRetractOntoUpperCap (q : unitSphere (n + 1)) (hq : q ∈ openLower n) :
    (ContinuousMap.id ↥({q}ᶜ : Set (unitSphere (n + 1)))).HomotopyRel
      ((upperCapInclusionPunctured q hq).comp (retractionOntoUpperCap q hq)) (Subtype.val ⁻¹' closedUpper n) :=
  deformationRetractOntoOppositeCap neg_one_eq_one_or_eq_neg_one q hq one_eq_neg_neg_one

def upperCapHomotopyEquivPunctured (q : unitSphere (n + 1)) (hq : q ∈ openLower n) :
    ↥(closedUpper n) ≃ₕ ↥({q}ᶜ : Set (unitSphere (n + 1))) := oppositeCapHomotopyEquivPunctured neg_one_eq_one_or_eq_neg_one q hq one_eq_neg_neg_one

@[simp] lemma upperCapHomotopyEquivPunctured_apply_coe (q : unitSphere (n + 1)) (hq : q ∈ openLower n)
    (x : closedUpper n) : (upperCapHomotopyEquivPunctured q hq x : unitSphere (n + 1)) = x.1 := rfl

@[simp] lemma deformationRetractOntoUpperCap_apply_coe (q : unitSphere (n + 1)) (hq : q ∈ openLower n)
    (z : I × ↥({q}ᶜ : Set (unitSphere (n + 1)))) :
    ((deformationRetractOntoUpperCap q hq z : unitSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1 + 1))) =
      puncturedSphereDeformation (-1) q z.1 z.2.1.1 := rfl

lemma deformationRetractOntoUpperCap_apply_of_mem_closedUpper (q : unitSphere (n + 1)) (hq : q ∈ openLower n) (t : I)
    (z : ↥({q}ᶜ : Set (unitSphere (n + 1)))) (hz : (z : unitSphere (n + 1)) ∈ closedUpper n) :
    deformationRetractOntoUpperCap q hq (t, z) = z :=
  deformationRetractOntoOppositeCap_apply_of_mem neg_one_eq_one_or_eq_neg_one hq one_eq_neg_neg_one t z hz

lemma deformationRetractOntoUpperCap_ne (q : unitSphere (n + 1)) (hq : q ∈ openLower n) (p : unitSphere (n + 1))
    (hp : p ∈ openUpper n) (t : I) (z : ↥({q}ᶜ : Set (unitSphere (n + 1))))
    (hz : (z : unitSphere (n + 1)) ≠ p) : (deformationRetractOntoUpperCap q hq (t, z) : unitSphere (n + 1)) ≠ p :=
  deformationRetractOntoOppositeCap_ne neg_one_eq_one_or_eq_neg_one hq one_eq_neg_neg_one p hp t z hz

end

end

end Hemisphere

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
