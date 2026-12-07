import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.DiskSphereHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyEmptyAndHomeomorph
import Mathlib.Topology.Homotopy.HomotopyGroup

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped unitInterval Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

instance instContractibleSpaceUnitInterval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩

instance instContractibleSpaceCube (N : Type*) : ContractibleSpace (I^N) :=
  (ContinuousMap.HomotopyEquiv.piCongrRight fun _ : N =>
      (ContractibleSpace.hequiv_unit I).some).contractibleSpace

section

variable (n : ℕ)

abbrev supNormUnitSphere : Type := Metric.sphere (0 : Fin n → ℝ) 1

lemma mem_boundary_iff (y : I^ Fin n) :
    y ∈ Cube.boundary (Fin n) ↔ ∃ i, (y i : ℝ) = 0 ∨ (y i : ℝ) = 1 := by
  simp only [Cube.boundary, mem_setOf_eq]
  refine exists_congr fun i => ?_
  rw [Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one]

lemma abs_two_mul_sub_one_le (t : I) : |2 * (t : ℝ) - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]

lemma abs_two_mul_sub_one_eq_one_iff (t : I) : |2 * (t : ℝ) - 1| = 1 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rw [abs_eq zero_le_one]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; rw [h]; ring
    · left; rw [h]; ring

lemma norm_two_mul_sub_one_eq_one_iff (y : I^ Fin n) :
    ‖fun i => 2 * (y i : ℝ) - 1‖ = 1 ↔ y ∈ Cube.boundary (Fin n) := by
  rw [mem_boundary_iff]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hlt : ∀ i, ‖(fun i => 2 * (y i : ℝ) - 1) i‖ < 1 := fun i => by
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (abs_two_mul_sub_one_le (y i))
        (fun h' => by rcases (abs_two_mul_sub_one_eq_one_iff (y i)).mp h' with h' | h' <;>
          [exact (hne i).1 h'; exact (hne i).2 h'])
    have := (pi_norm_lt_iff zero_lt_one).mpr hlt
    rw [h] at this
    exact lt_irrefl _ this
  · rintro ⟨i, hi⟩
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
        rw [Real.norm_eq_abs]; exact abs_two_mul_sub_one_le (y j)
    · have := norm_le_pi_norm (fun i => 2 * (y i : ℝ) - 1) i
      rw [Real.norm_eq_abs, (abs_two_mul_sub_one_eq_one_iff (y i)).mpr hi] at this
      exact this

def cubeBoundaryHomeomorphSupNormSphere : ↥(Cube.boundary (Fin n)) ≃ₜ supNormUnitSphere n where
  toFun y := ⟨fun i => 2 * (y.1 i : ℝ) - 1,
    mem_sphere_zero_iff_norm.mpr ((norm_two_mul_sub_one_eq_one_iff n y.1).mpr y.2)⟩
  invFun x := ⟨fun i => ⟨((x.1 i) + 1) / 2, by
      have h : |x.1 i| ≤ 1 := by
        have := norm_le_pi_norm x.1 i
        rw [Real.norm_eq_abs, norm_eq_of_mem_sphere x] at this
        exact this
      rw [abs_le] at h
      constructor <;> [skip; skip] <;> (first | (apply div_nonneg <;> linarith) | (rw [div_le_one] <;> linarith))⟩,
    by
      rw [← norm_two_mul_sub_one_eq_one_iff]
      convert norm_eq_of_mem_sphere x using 2
      · rfl
      funext i
      simp only
      ring⟩
  left_inv y := by
    apply Subtype.ext; funext i; apply Subtype.ext
    simp only
    ring
  right_inv x := by
    apply Subtype.ext; funext i
    simp only
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_const.mul ((continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_subtype_val)))).sub continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.subtype_mk ?_ _) _
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _

def supNormSphereHomeomorphUnitSphere :
    supNormUnitSphere n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun x := ⟨‖(EuclideanSpace.equiv (Fin n) ℝ).symm x.1‖⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm x.1, by
    have hx : (EuclideanSpace.equiv (Fin n) ℝ).symm x.1 ≠ 0 := by
      intro h
      have : x.1 = 0 := by simpa using congrArg (EuclideanSpace.equiv (Fin n) ℝ) h
      exact ne_zero_of_mem_unit_sphere x this
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  invFun v := ⟨‖EuclideanSpace.equiv (Fin n) ℝ v.1‖⁻¹ • EuclideanSpace.equiv (Fin n) ℝ v.1, by
    have hv : EuclideanSpace.equiv (Fin n) ℝ v.1 ≠ 0 := by
      intro h
      have : v.1 = 0 := by simpa using congrArg (EuclideanSpace.equiv (Fin n) ℝ).symm h
      exact ne_zero_of_mem_unit_sphere v this
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  left_inv x := by
    apply Subtype.ext
    have hx : (EuclideanSpace.equiv (Fin n) ℝ).symm x.1 ≠ 0 := by
      intro h
      have : x.1 = 0 := by simpa using congrArg (EuclideanSpace.equiv (Fin n) ℝ) h
      exact ne_zero_of_mem_unit_sphere x this
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, norm_smul, norm_inv, norm_norm,
      norm_eq_of_mem_sphere x, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  right_inv v := by
    apply Subtype.ext
    have hv : EuclideanSpace.equiv (Fin n) ℝ v.1 ≠ 0 := by
      intro h
      have : v.1 = 0 := by simpa using congrArg (EuclideanSpace.equiv (Fin n) ℝ).symm h
      exact ne_zero_of_mem_unit_sphere v this
    simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul, norm_inv, norm_norm,
      norm_eq_of_mem_sphere v, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.fun_smul ?_ ?_) _
    · refine ((continuous_norm.comp ?_).inv₀ fun x => ?_)
      · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp continuous_subtype_val
      · intro h
        have : x.1 = 0 := by
          simpa using congrArg (EuclideanSpace.equiv (Fin n) ℝ) (norm_eq_zero.mp h)
        exact ne_zero_of_mem_unit_sphere x this
    · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.fun_smul ?_ ?_) _
    · refine ((continuous_norm.comp ?_).inv₀ fun v => ?_)
      · exact (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_subtype_val
      · intro h
        have : v.1 = 0 := by
          simpa using congrArg (EuclideanSpace.equiv (Fin n) ℝ).symm (norm_eq_zero.mp h)
        exact ne_zero_of_mem_unit_sphere v this
    · exact (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_subtype_val

def cubeBoundaryHomeomorphUnitSphere (m : ℕ) : ↥(Cube.boundary (Fin (m + 1))) ≃ₜ unitSphere m :=
  (cubeBoundaryHomeomorphSupNormSphere (m + 1)).trans (supNormSphereHomeomorphUnitSphere (m + 1))

def zerothHomotopyCubeBoundaryOneEquivBool : ZerothHomotopy ↥(Cube.boundary (Fin 1)) ≃ Bool :=
  (zerothHomotopyEquivOfHomotopyEquiv (cubeBoundaryHomeomorphUnitSphere 0).toHomotopyEquiv).trans
    (zerothHomotopyEquivOfTotallyDisconnectedSpace.trans unitSphere.zeroEquivBool)

lemma boundary_fin_zero : Cube.boundary (Fin 0) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

abbrev cubeTopCat (n : ℕ) : TopCat.{0} := TopCat.of (I^ Fin n)

abbrev cubeBoundaryInclusion (n : ℕ) : TopCat.of ↥(Cube.boundary (Fin n)) ⟶ cubeTopCat n :=
  subspaceInclusion (cubeTopCat n) (Cube.boundary (Fin n))

abbrev relativeSingularHomologyCube (n k : ℕ) : C := relativeSingularHomology C R (cubeBoundaryInclusion n) k

def singularHomologyZeroCubeIso (n : ℕ) : singularHomology C R (cubeTopCat n) 0 ≅ R := singularHomologyZeroIsoOfContractibleSpace C R _

def singularHomologyCubeBoundaryIso (m k : ℕ) :
    singularHomology C R (TopCat.of ↥(Cube.boundary (Fin (m + 1)))) k ≅ singularHomology C R (TopCat.of (unitSphere m)) k :=
  singularHomologyIsoOfHomeomorph C R (cubeBoundaryHomeomorphUnitSphere m) k

def relativeSingularHomologyCubeIsoSphere (m k : ℕ) : relativeSingularHomologyCube C R (m + 1) (k + 2) ≅ singularHomology C R (TopCat.of (unitSphere m)) (k + 1) :=
  pairRelativeHomologyIsoOfContractible C R (I^ Fin (m + 1)) (Cube.boundary (Fin (m + 1))) k ≪≫ singularHomologyCubeBoundaryIso C R m (k + 1)

def relativeSingularHomologyCubeZeroIso (k : ℕ) : relativeSingularHomologyCube C R 0 k ≅ singularHomology C R (cubeTopCat 0) k :=
  (singularHomologyIsoRelativeOfEqEmpty C R (cubeTopCat 0) (Cube.boundary (Fin 0)) boundary_fin_zero k).symm

def relativeSingularHomologyCubeSelfIso (n : ℕ) : relativeSingularHomologyCube C R n n ≅ R :=
  match n with
  | 0 => relativeSingularHomologyCubeZeroIso C R 0 ≪≫ singularHomologyZeroCubeIso C R 0
  | 0 + 1 =>
    relativeSingularHomologyOneIsoOfTwoComponents C R (I^ Fin (0 + 1)) (Cube.boundary (Fin (0 + 1))) zerothHomotopyCubeBoundaryOneEquivBool
  | m + 2 => relativeSingularHomologyCubeIsoSphere C R (m + 1) m ≪≫ singularHomologySphereSelfIso C R (m + 1) (Nat.succ_ne_zero _)

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
