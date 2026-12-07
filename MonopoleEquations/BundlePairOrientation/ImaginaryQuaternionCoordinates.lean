import Mathlib
open scoped Quaternion
noncomputable section
namespace MonopoleEquations.UnitSectionBadParameters

def imaginaryQuaternionBasis : Fin 3 → ℍ := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
def ofImCoords (v : Fin 3 → ℝ) : ℍ := ⟨0, v 0, v 1, v 2⟩

theorem sum_smul_imaginaryQuaternionBasis (v : Fin 3 → ℝ) : ∑ j, v j • imaginaryQuaternionBasis j = ofImCoords v := by
  ext <;> simp only [imaginaryQuaternionBasis, ofImCoords, Fin.sum_univ_three, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul] <;> simp

def imCoordsLinearMap : ℍ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun q := ![q.imI, q.imJ, q.imK]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp
def imCoordsCLM : ℍ →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap imCoordsLinearMap

theorem imCoordsCLM_ofImCoords (v : Fin 3 → ℝ) : imCoordsCLM (ofImCoords v) = v := by
  ext i; fin_cases i <;> simp [imCoordsCLM, imCoordsLinearMap, ofImCoords]

def reLinearMap : ℍ →ₗ[ℝ] ℝ where
  toFun q := q.re
  map_add' p q := by simp
  map_smul' c q := by simp
def reCLM : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap reLinearMap
def imLinearMap : ℍ →ₗ[ℝ] ℍ where
  toFun q := q.im
  map_add' p q := by simp
  map_smul' c q := by simp
def imCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap imLinearMap

@[simp] theorem reCLM_apply (q : ℍ) : reCLM q = q.re := rfl
theorem imCLM_apply (q : ℍ) : imCLM q = q.im := rfl
@[simp] theorem imCLM_re (q : ℍ) : (imCLM q).re = 0 := by simp [imCLM_apply]
@[simp] theorem imCLM_imI (q : ℍ) : (imCLM q).imI = q.imI := by simp [imCLM_apply]
@[simp] theorem imCLM_imJ (q : ℍ) : (imCLM q).imJ = q.imJ := by simp [imCLM_apply]
@[simp] theorem imCLM_imK (q : ℍ) : (imCLM q).imK = q.imK := by simp [imCLM_apply]

theorem re_mul_mul_star (p q : ℍ) : (p * q * star p).re = Quaternion.normSq p * q.re := by
  simp [Quaternion.normSq_def']; ring

theorem star_mul_self_of_norm_eq_one {p : ℍ} (h : ‖p‖ = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]; simp

theorem re_mul_mul_star_eq_zero_of_norm_eq_one {p q : ℍ} (hp : ‖p‖ = 1) (hq : q.re = 0) : (p * q * star p).re = 0 := by
  rw [re_mul_mul_star, hq, mul_zero]

theorem eq_coe_of_mul_mul_star_eq_coe {p q : ℍ} {c : ℝ} (hp : ‖p‖ = 1) (h : p * q * star p = c) : q = c := by
  calc q = star p * (p * q * star p) * p := by
        simp only [← mul_assoc, star_mul_self_of_norm_eq_one hp, one_mul]
        rw [mul_assoc, star_mul_self_of_norm_eq_one hp, mul_one]
    _ = c := by
        rw [h, ← Quaternion.coe_commutes, mul_assoc, star_mul_self_of_norm_eq_one hp, mul_one]

theorem conj_mul_one_add_conj_eq_conj_mul {p g η : ℍ} (hp : ‖p‖ = 1) :
    p * g * star p * (1 + p * η * star p) = p * (g * (1 + η)) * star p := by
  have : p * g * star p * (p * η * star p) = p * (g * η) * star p := by
    calc p * g * star p * (p * η * star p) = p * g * (star p * p) * η * star p := by
          simp only [mul_assoc]
      _ = _ := by rw [star_mul_self_of_norm_eq_one hp, mul_one]; simp only [mul_assoc]
  rw [mul_add, mul_one, this]; noncomm_ring

theorem re_ne_zero_and_eq_of_mul_one_add_eq_coe {g η : ℍ} {c : ℝ} (hg : ‖g‖ = 1) (hη : η.re = 0) (h : g * (1 + η) = c) :
    g.re ≠ 0 ∧ η = -(g.re)⁻¹ • imCLM g := by
  have h1 : 1 + η = star g * (c : ℍ) := by
    rw [← h, ← mul_assoc, star_mul_self_of_norm_eq_one hg, one_mul]
  have hre := congrArg (fun q : ℍ => q.re) h1
  have hI := congrArg (fun q : ℍ => q.imI) h1
  have hJ := congrArg (fun q : ℍ => q.imJ) h1
  have hK := congrArg (fun q : ℍ => q.imK) h1
  simp [hη] at hre hI hJ hK
  have hg0 : g.re ≠ 0 := by
    intro h0; rw [h0] at hre; simp at hre
  have hc : c = g.re⁻¹ := by
    field_simp; linarith
  subst hc
  refine ⟨hg0, ?_⟩
  ext <;> simp [hη, hI, hJ, hK] <;> ring
