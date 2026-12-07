import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeBoundaryLocalization
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HemisphereDecomposition
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyEmptyAndHomeomorph
import Mathlib.Topology.Maps.Basic

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Metric Filter
open scoped unitInterval Topology Topology.Homotopy
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

def normRescaleFun (e : V ≃L[ℝ] W) (x : V) : W := (‖x‖ / ‖e x‖) • e x

@[simp] lemma normRescaleFun_zero (e : V ≃L[ℝ] W) : normRescaleFun e 0 = 0 := by
  simp [normRescaleFun]

lemma norm_apply_ne_zero_of_ne_zero (e : V ≃L[ℝ] W) {x : V} (hx : x ≠ 0) : ‖e x‖ ≠ 0 :=
  norm_ne_zero_iff.mpr fun h => hx (by simpa using congrArg e.symm h)

@[simp] lemma norm_normRescaleFun (e : V ≃L[ℝ] W) (x : V) : ‖normRescaleFun e x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [normRescaleFun, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_apply_ne_zero_of_ne_zero e hx)]

lemma continuous_normRescaleFun (e : V ≃L[ℝ] W) : Continuous (normRescaleFun e) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, normRescaleFun_zero]
    exact squeeze_zero_norm (fun x => (norm_normRescaleFun e x).le) tendsto_norm_zero
  · exact ((continuousAt_id.norm).div (e.continuous.continuousAt.norm)
      (norm_apply_ne_zero_of_ne_zero e hx)).smul e.continuous.continuousAt

lemma normRescaleFun_symm_apply (e : V ≃L[ℝ] W) (x : V) :
    normRescaleFun e.symm (normRescaleFun e x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have h2 := norm_apply_ne_zero_of_ne_zero e hx
    rw [normRescaleFun, norm_normRescaleFun, normRescaleFun, map_smul,
      ContinuousLinearEquiv.symm_apply_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), smul_smul]
    have : ‖x‖ / (‖x‖ / ‖e x‖ * ‖x‖) * (‖x‖ / ‖e x‖) = 1 := by field_simp
    rw [this, one_smul]

def normRescale (e : V ≃L[ℝ] W) : V ≃ₜ W where
  toFun := normRescaleFun e
  invFun := normRescaleFun e.symm
  left_inv := normRescaleFun_symm_apply e
  right_inv x := by simpa using normRescaleFun_symm_apply e.symm x
  continuous_toFun := continuous_normRescaleFun e
  continuous_invFun := continuous_normRescaleFun e.symm

@[simp] lemma normRescale_apply (e : V ≃L[ℝ] W) (x : V) : normRescale e x = normRescaleFun e x := rfl

@[simp] lemma norm_normRescale (e : V ≃L[ℝ] W) (x : V) : ‖normRescale e x‖ = ‖x‖ :=
  norm_normRescaleFun e x

def normRescaleClosedBall (e : V ≃L[ℝ] W) : closedBall (0 : V) 1 ≃ₜ closedBall (0 : W) 1 :=
  (normRescale e).subtype fun x => by simp

@[simp] lemma normRescaleClosedBall_apply_coe (e : V ≃L[ℝ] W) (x : closedBall (0 : V) 1) :
    (normRescaleClosedBall e x : W) = normRescaleFun e x := rfl

@[simp] lemma norm_normRescaleClosedBall (e : V ≃L[ℝ] W) (x : closedBall (0 : V) 1) :
    ‖(normRescaleClosedBall e x : W)‖ = ‖(x : V)‖ := norm_normRescaleFun e x

end

section

variable (n : ℕ)

def cubeHomeomorphUnitBall : (I^ Fin n) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (cubeHomeomorphClosedBall n).trans (normRescaleClosedBall (EuclideanSpace.equiv (Fin n) ℝ).symm)

lemma norm_cubeHomeomorphUnitBall (y : I^ Fin n) :
    ‖(cubeHomeomorphUnitBall n y : EuclideanSpace ℝ (Fin n))‖ =
      ‖(cubeHomeomorphClosedBall n y : Fin n → ℝ)‖ :=
  norm_normRescaleFun _ _

lemma norm_cubeHomeomorphUnitBall_le_one (y : I^ Fin n) :
    ‖(cubeHomeomorphUnitBall n y : EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp (cubeHomeomorphUnitBall n y).2

lemma norm_cubeHomeomorphUnitBall_eq_one_iff (y : I^ Fin n) :
    ‖(cubeHomeomorphUnitBall n y : EuclideanSpace ℝ (Fin n))‖ = 1 ↔ y ∈ Cube.boundary (Fin n) := by
  rw [norm_cubeHomeomorphUnitBall, norm_cubeHomeomorphClosedBall_eq_one_iff]

lemma norm_cubeHomeomorphUnitBall_lt_one_iff (y : I^ Fin n) :
    ‖(cubeHomeomorphUnitBall n y : EuclideanSpace ℝ (Fin n))‖ < 1 ↔ y ∉ Cube.boundary (Fin n) := by
  rw [← norm_cubeHomeomorphUnitBall_eq_one_iff, (norm_cubeHomeomorphUnitBall_le_one n y).lt_iff_ne]

@[simp] lemma cubeHomeomorphUnitBall_cubeCenter :
    (cubeHomeomorphUnitBall n (cubeCenter n) : EuclideanSpace ℝ (Fin n)) = 0 := by
  change normRescaleFun _ (cubeHomeomorphClosedBall n (cubeCenter n) : Fin n → ℝ) = 0
  rw [cubeHomeomorphClosedBall_cubeCenter, normRescaleFun_zero]

end

section

variable (m : ℕ)

open Hemisphere in
def ballCollapseToSphere (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1 + 1)) :=
  snoc ((2 * √(1 - ‖x‖ ^ 2)) • x) (2 * ‖x‖ ^ 2 - 1)

lemma continuous_ballCollapseToSphere : Continuous (ballCollapseToSphere m) := by
  unfold ballCollapseToSphere
  exact Hemisphere.Continuous.snoc_comp (by fun_prop) (by fun_prop)

@[simp] lemma ballCollapseToSphere_apply_last (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ballCollapseToSphere m x (Fin.last (m + 1)) = 2 * ‖x‖ ^ 2 - 1 := by
  simp [ballCollapseToSphere]

@[simp] lemma dropLast_ballCollapseToSphere (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Hemisphere.dropLast (ballCollapseToSphere m x) = (2 * √(1 - ‖x‖ ^ 2)) • x := by
  simp [ballCollapseToSphere]

lemma norm_ballCollapseToSphere {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ ≤ 1) : ‖ballCollapseToSphere m x‖ = 1 := by
  apply Hemisphere.norm_eq_one_of_sq_eq_one
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [ballCollapseToSphere, Hemisphere.norm_sq_snoc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt h1]
  ring

lemma snoc_zero_one :
    Hemisphere.snoc (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =
      (unitSphere.northPole (m + 1) : EuclideanSpace ℝ (Fin (m + 1 + 1))) := by
  rw [unitSphere.northPole_coe]
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp [(Fin.castSucc_lt_last j).ne]

lemma ballCollapseToSphere_of_norm_eq_one {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ = 1) :
    ballCollapseToSphere m x = (unitSphere.northPole (m + 1) : EuclideanSpace ℝ (Fin (m + 1 + 1))) := by
  rw [ballCollapseToSphere, hx, ← snoc_zero_one]
  norm_num

lemma ballCollapseToSphere_eq_northPole_iff {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ ≤ 1) :
    ballCollapseToSphere m x = (unitSphere.northPole (m + 1) : EuclideanSpace ℝ (Fin (m + 1 + 1))) ↔ ‖x‖ = 1 := by
  refine ⟨fun h => ?_, ballCollapseToSphere_of_norm_eq_one m⟩
  have := congrArg (fun v => v (Fin.last (m + 1))) h
  simp only [ballCollapseToSphere_apply_last, unitSphere.northPole_coe, PiLp.single_apply, if_true] at this
  nlinarith [norm_nonneg x]

@[simp] lemma ballCollapseToSphere_zero :
    ballCollapseToSphere m 0 = Hemisphere.snoc (0 : EuclideanSpace ℝ (Fin (m + 1))) (-1) := by
  simp [ballCollapseToSphere]

def ballCollapseToSphereInv (v : EuclideanSpace ℝ (Fin (m + 1 + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (√(2 * (1 - v (Fin.last (m + 1)))))⁻¹ • Hemisphere.dropLast v

lemma continuousOn_ballCollapseToSphereInv :
    ContinuousOn (ballCollapseToSphereInv m) {v | v (Fin.last (m + 1)) < 1} := by
  unfold ballCollapseToSphereInv
  refine ContinuousOn.fun_smul ?_ Hemisphere.continuous_dropLast.continuousOn
  refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun v (hv : v _ < 1) => ?_
  exact (Real.sqrt_pos.mpr (by linarith)).ne'

lemma ballCollapseToSphereInv_ballCollapseToSphere {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ < 1) :
    ballCollapseToSphereInv m (ballCollapseToSphere m x) = x := by
  rw [ballCollapseToSphereInv, dropLast_ballCollapseToSphere, ballCollapseToSphere_apply_last, smul_smul]
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 2 * (1 - (2 * ‖x‖ ^ 2 - 1)) = 2 ^ 2 * (1 - ‖x‖ ^ 2) := by ring
  rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr h1).ne'), one_smul]

lemma norm_sq_ballCollapseToSphereInv (v : unitSphere (m + 1)) (hv : v.1 (Fin.last (m + 1)) < 1) :
    ‖ballCollapseToSphereInv m v.1‖ ^ 2 = (1 + v.1 (Fin.last (m + 1))) / 2 := by
  have h1 : 0 < 2 * (1 - v.1 (Fin.last (m + 1))) := by linarith
  rw [ballCollapseToSphereInv, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt h1.le, Hemisphere.norm_dropLast_sq]
  have h2 : (1 : ℝ) - v.1 (Fin.last (m + 1)) ≠ 0 := by linarith
  field_simp
  ring

lemma norm_ballCollapseToSphereInv_lt_one (v : unitSphere (m + 1)) (hv : v.1 (Fin.last (m + 1)) < 1) :
    ‖ballCollapseToSphereInv m v.1‖ < 1 := by
  have := norm_sq_ballCollapseToSphereInv m v hv
  nlinarith [norm_nonneg (ballCollapseToSphereInv m v.1)]

lemma ballCollapseToSphere_ballCollapseToSphereInv (v : unitSphere (m + 1)) (hv : v.1 (Fin.last (m + 1)) < 1) :
    ballCollapseToSphere m (ballCollapseToSphereInv m v.1) = v.1 := by
  have hsq := norm_sq_ballCollapseToSphereInv m v hv
  conv_rhs => rw [← Hemisphere.snoc_dropLast v.1]
  rw [ballCollapseToSphere, hsq]
  congr 1
  · rw [ballCollapseToSphereInv, smul_smul]
    have h1 : 0 < 1 - v.1 (Fin.last (m + 1)) := by linarith
    have : 2 * √(1 - (1 + v.1 (Fin.last (m + 1))) / 2) * (√(2 * (1 - v.1 (Fin.last (m + 1)))))⁻¹ = 1 := by
      rw [show 1 - (1 + v.1 (Fin.last (m + 1))) / 2 = (1 - v.1 (Fin.last (m + 1))) / 2 by ring,
        show 2 * (1 - v.1 (Fin.last (m + 1))) = 2 ^ 2 * ((1 - v.1 (Fin.last (m + 1))) / 2) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), mul_inv,
        ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, mul_assoc]
      rw [show (2 : ℝ) * ((2 : ℝ)⁻¹ * (√((1 - v.1 (Fin.last (m + 1))) / 2))⁻¹) =
        (√((1 - v.1 (Fin.last (m + 1))) / 2))⁻¹ by ring]
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [this, one_smul]
  · ring

lemma last_lt_one_of_ne_northPole {v : unitSphere (m + 1)} (hv : v ≠ unitSphere.northPole (m + 1)) :
    v.1 (Fin.last (m + 1)) < 1 := by
  have hle : v.1 (Fin.last (m + 1)) ≤ 1 := by
    have h := Hemisphere.norm_dropLast_sq v
    nlinarith [norm_nonneg (Hemisphere.dropLast v.1)]
  refine lt_of_le_of_ne hle fun h => hv ?_
  apply Subtype.ext
  have h0 : Hemisphere.dropLast v.1 = 0 := by
    have h' := Hemisphere.norm_dropLast_sq v
    rw [h, one_pow, sub_self] at h'
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h')
  rw [← Hemisphere.snoc_dropLast v.1, h0, h, snoc_zero_one]

end

section

variable (m : ℕ)

def cubeToSphere : C(I^ Fin (m + 1), unitSphere (m + 1)) where
  toFun y := ⟨ballCollapseToSphere m (cubeHomeomorphUnitBall (m + 1) y).1,
    mem_sphere_zero_iff_norm.mpr (norm_ballCollapseToSphere m (norm_cubeHomeomorphUnitBall_le_one _ y))⟩
  continuous_toFun := ((continuous_ballCollapseToSphere m).comp
    (continuous_subtype_val.comp (cubeHomeomorphUnitBall (m + 1)).continuous)).subtype_mk _

lemma cubeToSphere_apply_coe (y : I^ Fin (m + 1)) :
    (cubeToSphere m y : EuclideanSpace ℝ (Fin (m + 1 + 1))) =
      ballCollapseToSphere m (cubeHomeomorphUnitBall (m + 1) y).1 := rfl

lemma cubeToSphere_eq_northPole_iff (y : I^ Fin (m + 1)) :
    cubeToSphere m y = unitSphere.northPole (m + 1) ↔ y ∈ Cube.boundary (Fin (m + 1)) := by
  rw [← Subtype.coe_inj, cubeToSphere_apply_coe,
    ballCollapseToSphere_eq_northPole_iff m (norm_cubeHomeomorphUnitBall_le_one _ y),
    norm_cubeHomeomorphUnitBall_eq_one_iff]

lemma cubeToSphere_apply_of_mem_boundary {y : I^ Fin (m + 1)} (hy : y ∈ Cube.boundary (Fin (m + 1))) :
    cubeToSphere m y = unitSphere.northPole (m + 1) :=
  (cubeToSphere_eq_northPole_iff m y).mpr hy

def cubeToSphereGenLoop : Ω^ (Fin (m + 1)) (unitSphere (m + 1)) (unitSphere.northPole (m + 1)) :=
  ⟨cubeToSphere m, fun _ hy => cubeToSphere_apply_of_mem_boundary m hy⟩

@[simp] lemma coe_cubeToSphereGenLoop :
    ((cubeToSphereGenLoop m : Ω^ (Fin (m + 1)) (unitSphere (m + 1)) _) : C(I^ Fin (m + 1), unitSphere (m + 1))) =
      cubeToSphere m := rfl

lemma ballCollapseToSphereInv_cubeToSphere {y : I^ Fin (m + 1)} (hy : y ∉ Cube.boundary (Fin (m + 1))) :
    ballCollapseToSphereInv m (cubeToSphere m y).1 = (cubeHomeomorphUnitBall (m + 1) y).1 :=
  ballCollapseToSphereInv_ballCollapseToSphere m ((norm_cubeHomeomorphUnitBall_lt_one_iff _ y).mpr hy)

lemma eq_of_cubeToSphere_eq_of_not_mem_boundary {a b : I^ Fin (m + 1)} (h : cubeToSphere m a = cubeToSphere m b)
    (ha : a ∉ Cube.boundary (Fin (m + 1))) : a = b := by
  have hb : b ∉ Cube.boundary (Fin (m + 1)) := fun hb =>
    ha ((cubeToSphere_eq_northPole_iff m a).mp (h.trans (cubeToSphere_apply_of_mem_boundary m hb)))
  have := ballCollapseToSphereInv_cubeToSphere m ha
  rw [h, ballCollapseToSphereInv_cubeToSphere m hb] at this
  exact (cubeHomeomorphUnitBall (m + 1)).injective (Subtype.ext this.symm)

lemma cubeToSphere_eq_iff {a b : I^ Fin (m + 1)} :
    cubeToSphere m a = cubeToSphere m b ↔
      a = b ∨ (a ∈ Cube.boundary (Fin (m + 1)) ∧ b ∈ Cube.boundary (Fin (m + 1))) := by
  constructor
  · intro h
    by_cases ha : a ∈ Cube.boundary (Fin (m + 1))
    · exact Or.inr ⟨ha, (cubeToSphere_eq_northPole_iff m b).mp (h.symm.trans
        (cubeToSphere_apply_of_mem_boundary m ha))⟩
    · exact Or.inl (eq_of_cubeToSphere_eq_of_not_mem_boundary m h ha)
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · rw [cubeToSphere_apply_of_mem_boundary m ha, cubeToSphere_apply_of_mem_boundary m hb]

def cubeToSpherePreimage (v : unitSphere (m + 1)) (hv : v ≠ unitSphere.northPole (m + 1)) : I^ Fin (m + 1) :=
  (cubeHomeomorphUnitBall (m + 1)).symm ⟨ballCollapseToSphereInv m v.1, mem_closedBall_zero_iff.mpr
    (norm_ballCollapseToSphereInv_lt_one m v (last_lt_one_of_ne_northPole m hv)).le⟩

lemma cubeToSphere_cubeToSpherePreimage (v : unitSphere (m + 1)) (hv : v ≠ unitSphere.northPole (m + 1)) :
    cubeToSphere m (cubeToSpherePreimage m v hv) = v := by
  apply Subtype.ext
  rw [cubeToSphere_apply_coe, cubeToSpherePreimage, Homeomorph.apply_symm_apply]
  exact ballCollapseToSphere_ballCollapseToSphereInv m v (last_lt_one_of_ne_northPole m hv)

lemma cubeToSpherePreimage_notMem_boundary (v : unitSphere (m + 1)) (hv : v ≠ unitSphere.northPole (m + 1)) :
    cubeToSpherePreimage m v hv ∉ Cube.boundary (Fin (m + 1)) := by
  rw [← norm_cubeHomeomorphUnitBall_lt_one_iff, cubeToSpherePreimage, Homeomorph.apply_symm_apply]
  exact norm_ballCollapseToSphereInv_lt_one m v (last_lt_one_of_ne_northPole m hv)

lemma cubeToSphere_surjective : Function.Surjective (cubeToSphere m) := by
  intro v
  by_cases hv : v = unitSphere.northPole (m + 1)
  · exact ⟨fun _ => 0, hv ▸ cubeToSphere_apply_of_mem_boundary m ⟨0, Or.inl rfl⟩⟩
  · exact ⟨_, cubeToSphere_cubeToSpherePreimage m v hv⟩

def southPole : unitSphere (m + 1) := cubeToSphere m (cubeCenter (m + 1))

lemma cubeCenter_notMem_boundary : cubeCenter (m + 1) ∉ Cube.boundary (Fin (m + 1)) :=
  fun h => boundary_subset_puncturedCube (m + 1) h rfl

lemma southPole_ne_northPole : southPole m ≠ unitSphere.northPole (m + 1) := fun h =>
  cubeCenter_notMem_boundary m ((cubeToSphere_eq_northPole_iff m _).mp h)

lemma cubeToSphere_ne_southPole_of_ne_cubeCenter {y : I^ Fin (m + 1)} (hy : y ≠ cubeCenter (m + 1)) : cubeToSphere m y ≠ southPole m := by
  intro h
  by_cases hyb : y ∈ Cube.boundary (Fin (m + 1))
  · exact southPole_ne_northPole m (h.symm.trans (cubeToSphere_apply_of_mem_boundary m hyb))
  · exact hy (eq_of_cubeToSphere_eq_of_not_mem_boundary m h hyb)

lemma cubeToSphere_mapsTo_puncturedCube_awayFrom :
    MapsTo (cubeToSphere m) (puncturedCube (m + 1)) (unitSphere.awayFrom (southPole m)) :=
  fun _ hy => cubeToSphere_ne_southPole_of_ne_cubeCenter m hy

def cubeToSphereHomeomorph :
    ↥((Cube.boundary (Fin (m + 1)))ᶜ) ≃ₜ ↥({unitSphere.northPole (m + 1)}ᶜ : Set (unitSphere (m + 1))) where
  toFun y := ⟨cubeToSphere m y.1, fun h => y.2 ((cubeToSphere_eq_northPole_iff m y.1).mp h)⟩
  invFun v := ⟨cubeToSpherePreimage m v.1 v.2, cubeToSpherePreimage_notMem_boundary m v.1 v.2⟩
  left_inv y := by
    have hv : cubeToSphere m y.1 ≠ unitSphere.northPole (m + 1) :=
      fun h => y.2 ((cubeToSphere_eq_northPole_iff m y.1).mp h)
    apply Subtype.ext
    exact eq_of_cubeToSphere_eq_of_not_mem_boundary m (cubeToSphere_cubeToSpherePreimage m (cubeToSphere m y.1) hv)
      (cubeToSpherePreimage_notMem_boundary m (cubeToSphere m y.1) hv)
  right_inv v := Subtype.ext (cubeToSphere_cubeToSpherePreimage m v.1 v.2)
  continuous_toFun := ((cubeToSphere m).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ((cubeHomeomorphUnitBall (m + 1)).symm.continuous.comp
      (Continuous.subtype_mk ?_ _)) _
    exact (continuousOn_ballCollapseToSphereInv m).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      fun v => last_lt_one_of_ne_northPole m v.2

@[simp] lemma cubeToSphereHomeomorph_apply_coe (y : ↥((Cube.boundary (Fin (m + 1)))ᶜ)) :
    (cubeToSphereHomeomorph m y : unitSphere (m + 1)) = cubeToSphere m y.1 := rfl

lemma cubeToSphere_cubeToSphereHomeomorph_symm (v : ↥({unitSphere.northPole (m + 1)}ᶜ : Set (unitSphere (m + 1)))) :
    cubeToSphere m ((cubeToSphereHomeomorph m).symm v).1 = v.1 :=
  congrArg Subtype.val ((cubeToSphereHomeomorph m).apply_symm_apply v)

def cubeToSpherePuncturedHomeomorph :
    ↥(puncturedCube (m + 1) ∩ (Cube.boundary (Fin (m + 1)))ᶜ) ≃ₜ
      ↥(unitSphere.awayFrom (southPole m) ∩ {unitSphere.northPole (m + 1)}ᶜ) where
  toFun y := ⟨cubeToSphere m y.1, cubeToSphere_ne_southPole_of_ne_cubeCenter m y.2.1,
    fun h => y.2.2 ((cubeToSphere_eq_northPole_iff m y.1).mp h)⟩
  invFun v := ⟨((cubeToSphereHomeomorph m).symm ⟨v.1, v.2.2⟩).1, fun h => v.2.1 (by
      have := cubeToSphere_cubeToSphereHomeomorph_symm m ⟨v.1, v.2.2⟩
      rw [h] at this
      exact this.symm), ((cubeToSphereHomeomorph m).symm ⟨v.1, v.2.2⟩).2⟩
  left_inv y := by
    have h := congrArg Subtype.val ((cubeToSphereHomeomorph m).symm_apply_apply ⟨y.1, y.2.2⟩)
    exact Subtype.ext h
  right_inv v := by
    have h := cubeToSphere_cubeToSphereHomeomorph_symm m ⟨v.1, v.2.2⟩
    exact Subtype.ext h
  continuous_toFun := ((cubeToSphere m).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp ((cubeToSphereHomeomorph m).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))).subtype_mk _

@[simp] lemma cubeToSpherePuncturedHomeomorph_apply_coe (y : ↥(puncturedCube (m + 1) ∩ (Cube.boundary (Fin (m + 1)))ᶜ)) :
    (cubeToSpherePuncturedHomeomorph m y : unitSphere (m + 1)) = cubeToSphere m y.1 := rfl

lemma interInclusionRight_comp_cubeToSphereHomeomorph :
    interInclusionRight (X := cubeTopCat (m + 1)) (puncturedCube (m + 1)) (Cube.boundary (Fin (m + 1)))ᶜ ≫
        (TopCat.isoOfHomeo (cubeToSphereHomeomorph m)).hom =
      (TopCat.isoOfHomeo (cubeToSpherePuncturedHomeomorph m)).hom ≫
        interInclusionRight (X := TopCat.of (unitSphere (m + 1))) (unitSphere.awayFrom (southPole m))
          {unitSphere.northPole (m + 1)}ᶜ :=
  rfl

end

section

variable (m : ℕ)

abbrev sphereTopCat : TopCat.{0} := TopCat.of (unitSphere (m + 1))

lemma singleton_northPole_subset_awayFrom_southPole :
    ({unitSphere.northPole (m + 1)} : Set (unitSphere (m + 1))) ⊆ unitSphere.awayFrom (southPole m) := by
  rintro _ rfl
  exact (southPole_ne_northPole m).symm

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isIso_singularHomologyMap_northPole_awayFrom (k : ℕ) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := sphereTopCat m) (singleton_northPole_subset_awayFrom_southPole m)) k) :=
  isIso_singularHomologyMap_of_contractibleSpace C R _ k

def sphereLocalizationIso (k : ℕ) :
    relativeSingularHomologyPoint C R (unitSphere (m + 1)) (unitSphere.northPole (m + 1)) k ≅
      relativeSingularHomology C R (interInclusionRight (X := sphereTopCat m) (unitSphere.awayFrom (southPole m))
        {unitSphere.northPole (m + 1)}ᶜ) k :=
  relativeSingularHomologyLocalizationIso C R (sphereTopCat m) isClosed_singleton (unitSphere.isOpen_awayFrom _)
    (singleton_northPole_subset_awayFrom_southPole m) (isIso_singularHomologyMap_northPole_awayFrom m C R) k

def openCubeSphereRelativeHomologyIso (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := cubeTopCat (m + 1)) (puncturedCube (m + 1)) (Cube.boundary (Fin (m + 1)))ᶜ) k ≅
      relativeSingularHomology C R (interInclusionRight (X := sphereTopCat m) (unitSphere.awayFrom (southPole m))
        {unitSphere.northPole (m + 1)}ᶜ) k :=
  relativeSingularHomologyIsoOfIsIsoPair C R _ _ (TopCat.isoOfHomeo (cubeToSpherePuncturedHomeomorph m)).hom
    (TopCat.isoOfHomeo (cubeToSphereHomeomorph m)).hom (interInclusionRight_comp_cubeToSphereHomeomorph m)
    (interInclusionRight_injective (X := cubeTopCat (m + 1)) _ _) (interInclusionRight_injective (X := sphereTopCat m) _ _) k

abbrev sphereExcisionMap (k : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := sphereTopCat m) (unitSphere.awayFrom (southPole m))
        {unitSphere.northPole (m + 1)}ᶜ) k ⟶
      relativeSingularHomology C R (subspaceInclusion (sphereTopCat m) (unitSphere.awayFrom (southPole m))) k :=
  relativeSingularHomologyMap C R (interInclusionRight (X := sphereTopCat m) (unitSphere.awayFrom (southPole m)) {unitSphere.northPole (m + 1)}ᶜ)
    (subspaceInclusion (sphereTopCat m) (unitSphere.awayFrom (southPole m))) (subspaceInclusionOfSubset Set.inter_subset_left)
    (subspaceInclusion (sphereTopCat m) {unitSphere.northPole (m + 1)}ᶜ) rfl k

lemma isIso_sphereExcisionMap (k : ℕ) : IsIso (sphereExcisionMap m C R k) := by
  rw [sphereExcisionMap, ← excisionIso_hom C R (sphereTopCat m) (unitSphere.awayFrom (southPole m))
    {unitSphere.northPole (m + 1)}ᶜ (unitSphere.isOpen_awayFrom _) isClosed_singleton.isOpen_compl
    (union_compl_eq_univ_of_subset (sphereTopCat m) (singleton_northPole_subset_awayFrom_southPole m)) k]
  infer_instance

abbrev cubeToSpherePuncturedRelativeHomologyMap (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (cubeTopCat (m + 1)) (puncturedCube (m + 1))) k ⟶
      relativeSingularHomology C R (subspaceInclusion (sphereTopCat m) (unitSphere.awayFrom (southPole m))) k :=
  relativeSingularHomologyMapOfMapsTo C R (cubeToSphere m) (cubeToSphere_mapsTo_puncturedCube_awayFrom m) k

lemma openCubeSphereRelativeHomologyIso_hom_sphereExcisionMap (k : ℕ) :
    (openCubeSphereRelativeHomologyIso m C R k).hom ≫ sphereExcisionMap m C R k =
      cubeExcisionMap (m + 1) C R k ≫ cubeToSpherePuncturedRelativeHomologyMap m C R k := by
  rw [openCubeSphereRelativeHomologyIso, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom,
    sphereExcisionMap, cubeExcisionMap, cubeToSpherePuncturedRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp,
    relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

lemma relativeSingularHomologyMapOfSubset_comp_cubeToSphere (k : ℕ) :
    relativeSingularHomologyMapOfSubset C R (cubeTopCat (m + 1)) (boundary_subset_puncturedCube (m + 1)) k ≫
        cubeToSpherePuncturedRelativeHomologyMap m C R k =
      loopRelativeHomologyMap C R (m + 1) (cubeToSphereGenLoop m) k ≫
        relativeSingularHomologyMapOfSubset C R (sphereTopCat m) (singleton_northPole_subset_awayFrom_southPole m) k := by
  rw [relativeSingularHomologyMapOfSubset, relativeSingularHomologyMapOfSubset, cubeToSpherePuncturedRelativeHomologyMap, loopRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo,
    relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

theorem cubeLocalizationIso_hom_comp_openCubeSphereIso_hom (k : ℕ) :
    (cubeRelativeHomologyLocalizationIso (m + 1) C R k).hom ≫ (openCubeSphereRelativeHomologyIso m C R k).hom =
      loopRelativeHomologyMap C R (m + 1) (cubeToSphereGenLoop m) k ≫ (sphereLocalizationIso m C R k).hom := by
  haveI := isIso_sphereExcisionMap m C R k
  rw [← cancel_mono (sphereExcisionMap m C R k), Category.assoc, Category.assoc,
    openCubeSphereRelativeHomologyIso_hom_sphereExcisionMap]
  have h₂ : (sphereLocalizationIso m C R k).hom ≫ sphereExcisionMap m C R k =
      relativeSingularHomologyMapOfSubset C R (sphereTopCat m) (singleton_northPole_subset_awayFrom_southPole m) k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (sphereTopCat m) isClosed_singleton
      (unitSphere.isOpen_awayFrom _) (singleton_northPole_subset_awayFrom_southPole m)
      (isIso_singularHomologyMap_northPole_awayFrom m C R) k
  have h₁ : (cubeRelativeHomologyLocalizationIso (m + 1) C R k).hom ≫ cubeExcisionMap (m + 1) C R k =
      relativeSingularHomologyMapOfSubset C R (cubeTopCat (m + 1)) (boundary_subset_puncturedCube (m + 1)) k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (cubeTopCat (m + 1)) (isClosed_cube_boundary (m + 1))
      (isOpen_puncturedCube (m + 1)) (boundary_subset_puncturedCube (m + 1))
      (isIso_singularHomologyMap_boundary_subset_puncturedCube (m + 1) C R) k
  rw [h₂, reassoc_of% h₁, relativeSingularHomologyMapOfSubset_comp_cubeToSphere]

theorem isIso_loopRelativeHomologyMap_cubeToSphere (k : ℕ) : IsIso (loopRelativeHomologyMap C R (m + 1) (cubeToSphereGenLoop m) k) := by
  have h : loopRelativeHomologyMap C R (m + 1) (cubeToSphereGenLoop m) k =
      (cubeRelativeHomologyLocalizationIso (m + 1) C R k).hom ≫ (openCubeSphereRelativeHomologyIso m C R k).hom ≫
        (sphereLocalizationIso m C R k).inv := by
    rw [← Category.assoc, cubeLocalizationIso_hom_comp_openCubeSphereIso_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

def cubeToSphereRelativeHomologyIso (k : ℕ) :
    relativeSingularHomologyCube C R (m + 1) k ≅ relativeSingularHomologyPoint C R (unitSphere (m + 1)) (unitSphere.northPole (m + 1)) k :=
  haveI := isIso_loopRelativeHomologyMap_cubeToSphere m C R k
  asIso (loopRelativeHomologyMap C R (m + 1) (cubeToSphereGenLoop m) k)

@[simp] lemma cubeToSphereRelativeHomologyIso_hom (k : ℕ) :
    (cubeToSphereRelativeHomologyIso m C R k).hom = loopRelativeHomologyMap C R (m + 1) (cubeToSphereGenLoop m) k := rfl

theorem isIso_loopRelativeHomologyClass_cubeToSphere : IsIso (loopRelativeHomologyClass C R (m + 1) (cubeToSphereGenLoop m)) := by
  haveI := isIso_loopRelativeHomologyMap_cubeToSphere m C R (m + 1)
  rw [loopRelativeHomologyClass_def]
  infer_instance

theorem isIso_loopHomologyClass_cubeToSphere :
    IsIso (iteratedLoopHomologyClass C R (m + 1) (Nat.succ_pos m) (cubeToSphereGenLoop m)) := by
  haveI := isIso_loopRelativeHomologyClass_cubeToSphere m C R
  rw [loopHomologyClass_def]
  infer_instance

theorem isIso_loopHomologyClass_cubeToSphere_of_one_le (h : 1 ≤ m + 1) :
    IsIso (iteratedLoopHomologyClass C R (m + 1) h (cubeToSphereGenLoop m)) :=
  isIso_loopHomologyClass_cubeToSphere m C R

def coefficientsIsoSphereHomology : R ≅ singularHomology C R (sphereTopCat m) (m + 1) :=
  haveI := isIso_loopHomologyClass_cubeToSphere m C R
  asIso (iteratedLoopHomologyClass C R (m + 1) (Nat.succ_pos m) (cubeToSphereGenLoop m))

@[simp] lemma coefficientsIsoSphereHomology_hom :
    (coefficientsIsoSphereHomology m C R).hom = iteratedLoopHomologyClass C R (m + 1) (Nat.succ_pos m) (cubeToSphereGenLoop m) := rfl

end

section

variable (m : ℕ)

theorem isQuotientMap_cubeToSphere : Topology.IsQuotientMap (cubeToSphere m) :=
  ((cubeToSphere m).continuous.isClosedMap).isQuotientMap (cubeToSphere m).continuous (cubeToSphere_surjective m)

variable {X : Type*} [TopologicalSpace X]

theorem factorsThrough_cubeToSphere (f : C(I^ Fin (m + 1), X)) (x₀ : X)
    (hf : ∀ y ∈ Cube.boundary (Fin (m + 1)), f y = x₀) : Function.FactorsThrough f (cubeToSphere m) := by
  intro a b h
  rcases (cubeToSphere_eq_iff m).mp h with rfl | ⟨ha, hb⟩
  · rfl
  · rw [hf a ha, hf b hb]

def sphereLift (f : C(I^ Fin (m + 1), X)) (x₀ : X) (hf : ∀ y ∈ Cube.boundary (Fin (m + 1)), f y = x₀) :
    C(unitSphere (m + 1), X) :=
  (isQuotientMap_cubeToSphere m).lift f (factorsThrough_cubeToSphere m f x₀ hf)

variable (f : C(I^ Fin (m + 1), X)) (x₀ : X) (hf : ∀ y ∈ Cube.boundary (Fin (m + 1)), f y = x₀)

@[simp] theorem sphereLift_comp_cubeToSphere : (sphereLift m f x₀ hf).comp (cubeToSphere m) = f :=
  Topology.IsQuotientMap.lift_comp _ _ _

@[simp] theorem sphereLift_apply_cubeToSphere (y : I^ Fin (m + 1)) : sphereLift m f x₀ hf (cubeToSphere m y) = f y :=
  DFunLike.congr_fun (sphereLift_comp_cubeToSphere m f x₀ hf) y

@[simp] theorem sphereLift_northPole : sphereLift m f x₀ hf (unitSphere.northPole (m + 1)) = x₀ := by
  rw [← cubeToSphere_apply_of_mem_boundary m (y := fun _ => 0) ⟨0, Or.inl rfl⟩, sphereLift_apply_cubeToSphere]
  exact hf _ ⟨0, Or.inl rfl⟩

def sphereLiftGenLoop {x₀ : X} (p : Ω^ (Fin (m + 1)) X x₀) : C(unitSphere (m + 1), X) :=
  sphereLift m p x₀ p.2

@[simp] theorem sphereLiftGenLoop_comp_cubeToSphere {x₀ : X} (p : Ω^ (Fin (m + 1)) X x₀) :
    (sphereLiftGenLoop m p).comp (cubeToSphere m) = p :=
  sphereLift_comp_cubeToSphere m _ _ _

@[simp] theorem sphereLiftGenLoop_apply_cubeToSphere {x₀ : X} (p : Ω^ (Fin (m + 1)) X x₀) (y : I^ Fin (m + 1)) :
    sphereLiftGenLoop m p (cubeToSphere m y) = p y :=
  sphereLift_apply_cubeToSphere m _ _ _ y

@[simp] theorem sphereLiftGenLoop_northPole {x₀ : X} (p : Ω^ (Fin (m + 1)) X x₀) :
    sphereLiftGenLoop m p (unitSphere.northPole (m + 1)) = x₀ :=
  sphereLift_northPole m _ _ _

theorem coe_map_sphereLiftGenLoop {x₀ : X} (p : Ω^ (Fin (m + 1)) X x₀) :
    ((GenLoop.map (sphereLiftGenLoop m p) (cubeToSphereGenLoop m) :
        Ω^ (Fin (m + 1)) X (sphereLiftGenLoop m p (unitSphere.northPole (m + 1)))) : C(I^ Fin (m + 1), X)) =
      p :=
  sphereLiftGenLoop_comp_cubeToSphere m p

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
