import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFamily

abbrev quaternionEquivRealFourSpace : ℍ ≃ₗᵢ[ℝ] RealFourSpace := Quaternion.linearIsometryEquivTuple

theorem leftRightMulCLM_quaternionEquiv (p q x : ℍ) : leftRightMulCLM p q (quaternionEquivRealFourSpace x) = quaternionEquivRealFourSpace (p * x * star q) := by
  ext m
  fin_cases m <;>
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem leftRightMulCLM_apply (p q : ℍ) (v : RealFourSpace) : leftRightMulCLM p q v = quaternionEquivRealFourSpace (p * quaternionEquivRealFourSpace.symm v * star q) := by
  conv_lhs => rw [← quaternionEquivRealFourSpace.apply_symm_apply v]
  exact leftRightMulCLM_quaternionEquiv p q _

theorem norm_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : RealFourSpace) : ‖leftRightMulCLM p q v‖ = ‖v‖ := by
  rw [leftRightMulCLM_apply, LinearIsometryEquiv.norm_map, norm_mul, norm_mul, norm_star, hp, hq,
    LinearIsometryEquiv.norm_map, one_mul, mul_one]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem sum_norm_sum_smul_sq_of_orthogonal (R : Fin 3 → Fin 3 → ℝ) (hR : ∀ b c, ∑ a, R a b * R a c = if b = c then 1 else 0)
    (x : Fin 3 → W) : ∑ a, ‖∑ b, R a b • x b‖ ^ 2 = ∑ b, ‖x b‖ ^ 2 := by
  have h1 : ∀ a, ‖∑ b, R a b • x b‖ ^ 2 = ∑ b, ∑ c, R a b * R a c * ⟪x b, x c⟫ := by
    intro a
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ c, ∑ a, R a b * R a c * ⟪x b, x c⟫ = (if b = c then 1 else 0) * ⟪x b, x c⟫ := by
    intro c; rw [← hR b c, Finset.sum_mul]
  simp_rw [h2]
  simp [real_inner_self_eq_norm_sq]

theorem sum_conjImMatrix_mul_eq_ite {q : ℍ} (hq : ‖q‖ = 1) (b c : Fin 3) :
    ∑ a, conjImMatrix q a b * conjImMatrix q a c = if b = c then 1 else 0 := by
  have hN : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self q
    rw [hq, Quaternion.normSq_def'] at h; linarith
  fin_cases b <;> fin_cases c <;>
  simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;>
  first
  | ring1
  | linear_combination (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 + 1) * hN

theorem selfDualTensorMap_one_apply (q : ℍ) (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q (1 : W →L[ℝ] W) w a = ∑ b, conjImMatrix q a b • w b := by
  simp [selfDualTensorMap]

theorem norm_selfDualTensorMap_one {q : ℍ} (hq : ‖q‖ = 1) (w : SelfDualTensor W) : ‖selfDualTensorMap q (1 : W →L[ℝ] W) w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp_rw [selfDualTensorMap_one_apply]
  exact sum_norm_sum_smul_sq_of_orthogonal (conjImMatrix q) (sum_conjImMatrix_mul_eq_ite hq) w

theorem iteratedCovariantDeriv_zero (e : Frame) (Γ : Connection W) : ∀ I : List (Fin 4), iteratedCovariantDerivAlong e Γ I (0 : RealFourSpace → W) = 0
  | [] => rfl
  | i :: I => by
    funext x
    simp [iteratedCovariantDerivAlong, iteratedCovariantDeriv_zero e Γ I, covariantDerivAlong, Frame.directionalDeriv]

theorem covariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (k : ℕ) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ k (0 : RealFourSpace → W) x = 0 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDeriv_zero]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fieldStrengthNormSq_eq (D : LocalConfiguration r s V) (x : RealFourSpace) : D.fieldStrengthNormSq x = ‖fieldStrength D.frame D.potential x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [LocalConfiguration.fieldStrengthNormSq, LocalConfiguration.fieldStrengthComponent, PiLp.norm_sq_eq_of_L2]

end BlowUpFamily
end MonopoleEquations
