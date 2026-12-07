import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace UnitQuaternionPairLift
open QuaternionStarNorm

abbrev quaternionIsometryEquiv : ℍ ≃ₗᵢ[ℝ] RealFourSpace := Quaternion.linearIsometryEquivTuple

theorem leftRightMulCLM_quaternionIsometryEquiv (p q x : ℍ) : leftRightMulCLM p q (quaternionIsometryEquiv x) = quaternionIsometryEquiv (p * x * star q) := by
  ext m
  fin_cases m <;>
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem leftRightMulCLM_apply (p q : ℍ) (v : RealFourSpace) : leftRightMulCLM p q v = quaternionIsometryEquiv (p * quaternionIsometryEquiv.symm v * star q) := by
  conv_lhs => rw [← quaternionIsometryEquiv.apply_symm_apply v]
  exact leftRightMulCLM_quaternionIsometryEquiv p q _

theorem leftRightMulCLM_smul_smul (c : ℝ) (hc : c * c = 1) (p q : ℍ) : leftRightMulCLM (c • p) (c • q) = leftRightMulCLM p q := by
  ext1 v
  rw [leftRightMulCLM_apply, leftRightMulCLM_apply, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, hc, one_smul]

def starCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c x => Quaternion.star_smul c x }

def quaternionAverage (j : Fin 4) (O : RealFourSpace →L[ℝ] RealFourSpace) : ℍ :=
  (1 / 4 : ℝ) • ∑ n, quaternionIsometryEquiv.symm (O (quaternionIsometryEquiv (quaternionBasis n))) * (quaternionBasis j * star (quaternionBasis n))

theorem sum_quaternionBasis_mul_mul_star (y : ℍ) : ∑ n, quaternionBasis n * y * star (quaternionBasis n) = (((4 : ℝ) * y.re : ℝ) : ℍ) := by
  ext <;> simp [Fin.sum_univ_four, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem re_star_mul_quaternionBasis (q : ℍ) (j : Fin 4) : (star q * quaternionBasis j).re = quaternionCoords q j := by
  fin_cases j <;> simp [quaternionBasis, quaternionCoords, Quaternion.re_mul]

theorem quaternionAverage_leftRightMulCLM (p q : ℍ) (j : Fin 4) : quaternionAverage j (leftRightMulCLM p q) = quaternionCoords q j • p := by
  have h : ∀ n, quaternionIsometryEquiv.symm (leftRightMulCLM p q (quaternionIsometryEquiv (quaternionBasis n))) * (quaternionBasis j * star (quaternionBasis n)) =
      p * (quaternionBasis n * (star q * quaternionBasis j) * star (quaternionBasis n)) := fun n => by
    rw [leftRightMulCLM_quaternionIsometryEquiv, LinearIsometryEquiv.symm_apply_apply]; simp only [mul_assoc]
  unfold quaternionAverage
  simp only [h]
  rw [← Finset.mul_sum, sum_quaternionBasis_mul_mul_star, re_star_mul_quaternionBasis, Quaternion.mul_coe_eq_smul, smul_smul]
  congr 1; ring

theorem contDiff_quaternionAverage (j : Fin 4) : ContDiff ℝ ∞ (quaternionAverage j) := by
  unfold quaternionAverage
  have h : ContDiff ℝ ∞ (fun O : RealFourSpace →L[ℝ] RealFourSpace => ∑ n, quaternionIsometryEquiv.symm (O (quaternionIsometryEquiv (quaternionBasis n))) * (quaternionBasis j * star (quaternionBasis n))) :=
    ContDiff.sum fun n _ =>
      (quaternionIsometryEquiv.symm.contDiff.comp (contDiff_id.clm_apply contDiff_const)).mul contDiff_const
  exact h.const_smul (1 / 4 : ℝ)

def localSectionDomain (j : Fin 4) : Set (RealFourSpace →L[ℝ] RealFourSpace) := {O | quaternionAverage j O ≠ 0}
def leftFactorSection (j : Fin 4) (O : RealFourSpace →L[ℝ] RealFourSpace) : ℍ := ‖quaternionAverage j O‖⁻¹ • quaternionAverage j O
def rightFactorSection (j : Fin 4) (O : RealFourSpace →L[ℝ] RealFourSpace) : ℍ := star (star (leftFactorSection j O) * quaternionIsometryEquiv.symm (O (quaternionIsometryEquiv 1)))

theorem isOpen_localSectionDomain (j : Fin 4) : IsOpen (localSectionDomain j) :=
  isOpen_ne_fun (contDiff_quaternionAverage j).continuous continuous_const

theorem contDiffOn_leftFactorSection (j : Fin 4) : ContDiffOn ℝ ∞ (leftFactorSection j) (localSectionDomain j) := by
  have hM := (contDiff_quaternionAverage j).contDiffOn (s := localSectionDomain j)
  exact ((hM.norm ℝ fun O hO => hO).inv fun O hO => norm_ne_zero_iff.2 hO).smul hM

theorem contDiffOn_rightFactorSection (j : Fin 4) : ContDiffOn ℝ ∞ (rightFactorSection j) (localSectionDomain j) := by
  have h1 : ContDiff ℝ ∞ (fun O : RealFourSpace →L[ℝ] RealFourSpace => quaternionIsometryEquiv.symm (O (quaternionIsometryEquiv 1))) :=
    quaternionIsometryEquiv.symm.contDiff.comp (contDiff_id.clm_apply contDiff_const)
  have hs : ContDiff ℝ ∞ (star : ℍ → ℍ) := starCLM.contDiff
  exact hs.comp_contDiffOn ((hs.comp_contDiffOn (contDiffOn_leftFactorSection j)).mul h1.contDiffOn)

theorem exists_sign_factorSections_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (_hq : ‖q‖ = 1) {j : Fin 4} (h : leftRightMulCLM p q ∈ localSectionDomain j) :
    ∃ ε : ℝ, ε * ε = 1 ∧ leftFactorSection j (leftRightMulCLM p q) = ε • p ∧ rightFactorSection j (leftRightMulCLM p q) = ε • q := by
  have hM := quaternionAverage_leftRightMulCLM p q j
  have hc : quaternionCoords q j ≠ 0 := by
    intro h0; apply h; simp only [hM, h0, zero_smul]
  have hn : ‖quaternionAverage j (leftRightMulCLM p q)‖ = |quaternionCoords q j| := by rw [hM, norm_smul, hp, mul_one, Real.norm_eq_abs]
  have h1 : leftFactorSection j (leftRightMulCLM p q) = (|quaternionCoords q j|⁻¹ * quaternionCoords q j) • p := by
    unfold leftFactorSection; rw [hn, hM, smul_smul]
  refine ⟨|quaternionCoords q j|⁻¹ * quaternionCoords q j, ?_, h1, ?_⟩
  · rw [show |quaternionCoords q j|⁻¹ * quaternionCoords q j * (|quaternionCoords q j|⁻¹ * quaternionCoords q j) = (quaternionCoords q j * quaternionCoords q j) /
      (|quaternionCoords q j| * |quaternionCoords q j|) by field_simp, abs_mul_abs_self, div_self (mul_self_ne_zero.2 hc)]
  · unfold rightFactorSection
    rw [h1, leftRightMulCLM_quaternionIsometryEquiv, LinearIsometryEquiv.symm_apply_apply, mul_one, Quaternion.star_smul,
      smul_mul_assoc, ← mul_assoc, (quaternion_star_mul_self_eq_one_iff_norm p).2 hp, one_mul, Quaternion.star_smul, star_star]

theorem exists_leftRightMulCLM_mem_localSectionDomain {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ∃ j, leftRightMulCLM p q ∈ localSectionDomain j := by
  by_contra hne
  push Not at hne
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have h0 : ∀ j, quaternionCoords q j = 0 := fun j => by
    have := hne j
    simp only [localSectionDomain, Set.mem_ofPred_eq, not_not, quaternionAverage_leftRightMulCLM] at this
    exact (smul_eq_zero.1 this).resolve_right hp0
  have hq0 : q = 0 := by rw [eq_sum_quaternionCoords_smul_quaternionBasis q]; simp [h0]
  rw [hq0, norm_zero] at hq; exact zero_ne_one hq

end UnitQuaternionPairLift
end MonopoleEquations
