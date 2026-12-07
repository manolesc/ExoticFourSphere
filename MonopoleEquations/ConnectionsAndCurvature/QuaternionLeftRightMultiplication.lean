import MonopoleEquations.ConnectionsAndCurvature.QuaternionSelfDualForms
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormAlgebra
open QuaternionicConnectionTensor

theorem leftRightMulCLM_single (p q : ℍ) (i k : Fin 4) :
    leftRightMulCLM p q (EuclideanSpace.single i 1) k = leftRightMulMatrix p q k i := by
  simp [leftRightMulCLM]

theorem sum_leftRightMulMatrix_smul_quaternionBasis (g h : ℍ) (i : Fin 4) : ∑ k, leftRightMulMatrix g h k i • quaternionBasis k = g * quaternionBasis i * star h :=
  (eq_sum_quaternionCoords_smul_quaternionBasis _).symm

theorem star_real_smul (r : ℝ) (x : ℍ) : star (r • x) = r • star x := by ext <;> simp

theorem imCoords_star_mul_mul (p X : ℍ) (a : Fin 3) :
    imCoords (star p * X * p) a = ∑ c, imCoords X c * conjImMatrix p c a := by
  fin_cases a <;>
    simp [imCoords, conjImMatrix, imaginaryUnits, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem sum_sum_smul_eq_mul_star_of_eq (u v : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℍ) (hf : ∀ k l, f k l = quaternionBasis k * star (quaternionBasis l)) :
    ∑ k, ∑ l, (u k * v l) • f k l = (∑ k, u k • quaternionBasis k) * star (∑ l, v l • quaternionBasis l) := by
  simp only [hf, star_sum, star_real_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]

theorem sum_sum_smul_star_mul_eq (u v : Fin 4 → ℝ) :
    ∑ k, ∑ l, (u k * v l) • (star (quaternionBasis k) * quaternionBasis l) = star (∑ k, u k • quaternionBasis k) * (∑ l, v l • quaternionBasis l) := by
  simp only [star_sum, star_real_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]

theorem sum_leftRightMulMatrix_imCoords_mul_star (p q : ℍ) (hq : ‖q‖ = 1) (i j : Fin 4) (a : Fin 3) :
    ∑ k, ∑ l, leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j * imCoords (quaternionBasis k * star (quaternionBasis l)) a =
      ∑ c, imCoords (quaternionBasis i * star (quaternionBasis j)) c * conjImMatrix p c a := by
  have hq' : q * star q = 1 := (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm q).2 hq
  have h1 : ∑ k, ∑ l, (leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j) • (quaternionBasis k * star (quaternionBasis l)) =
      star p * (quaternionBasis i * star (quaternionBasis j)) * p := by
    rw [sum_sum_smul_eq_mul_star_of_eq _ _ _ (fun _ _ => rfl), sum_leftRightMulMatrix_smul_quaternionBasis, sum_leftRightMulMatrix_smul_quaternionBasis]
    simp only [star_star, star_mul]
    simp only [mul_assoc]; rw [← mul_assoc q (star q), hq', one_mul]
  rw [← imCoords_star_mul_mul, ← h1]
  simp only [imCoords_eq_inner, inner_sum, real_inner_smul_right]

theorem sum_leftRightMulMatrix_imCoords_star_mul (p q : ℍ) (hp : ‖p‖ = 1) (i j : Fin 4) (a : Fin 3) :
    ∑ k, ∑ l, leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j * imCoords (star (quaternionBasis k) * quaternionBasis l) a =
      ∑ c, imCoords (star (quaternionBasis i) * quaternionBasis j) c * conjImMatrix q c a := by
  have hp' : p * star p = 1 := (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm p).2 hp
  have h1 : ∑ k, ∑ l, (leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j) • (star (quaternionBasis k) * quaternionBasis l) =
      star q * (star (quaternionBasis i) * quaternionBasis j) * q := by
    rw [sum_sum_smul_star_mul_eq, sum_leftRightMulMatrix_smul_quaternionBasis, sum_leftRightMulMatrix_smul_quaternionBasis]
    simp only [star_star, star_mul]
    simp only [mul_assoc]; rw [← mul_assoc p (star p), hp', one_mul]
  rw [← imCoords_star_mul_mul, ← h1]
  simp only [imCoords_eq_inner, inner_sum, real_inner_smul_right]

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem selfDualTensorMap_apply (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap]

theorem sum_sum_sum_smul_eq_sum_smul {V : Type} [AddCommGroup V] [Module ℝ V] (c : Fin 4 → Fin 4 → Fin 3 → ℝ)
    (v : Fin 3 → V) : ∑ k, ∑ l, ∑ a, c k l a • v a = ∑ a, (∑ k, ∑ l, c k l a) • v a := by
  calc _ = ∑ k, ∑ a, ∑ l, c k l a • v a := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ a, ∑ k, ∑ l, c k l a • v a := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_smul]

theorem cotangentTensorMap_selfDualInclusion (p q : ℍ) (κ : W →L[ℝ] W') (hq : ‖q‖ = 1) (w : SelfDualTensor W) :
    pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) (selfDualToTwoTensor W w) =
      selfDualToTwoTensor W' (selfDualTensorMap p κ w) := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [cotangentTensorMap_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    selfDualInclusion_apply, selfDualTensorMap_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, leftRightMulCLM_single]
  refine (sum_sum_sum_smul_eq_sum_smul (fun k l a => leftRightMulMatrix (star p) (star q) k i * (leftRightMulMatrix (star p) (star q) l j *
    (-imCoords (quaternionBasis k * star (quaternionBasis l)) a / 2))) (fun a => κ (w a))).trans ?_
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  calc _ = (-1 / 2 : ℝ) * ∑ k, ∑ l, leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j *
        imCoords (quaternionBasis k * star (quaternionBasis l)) a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    _ = (-1 / 2 : ℝ) * ∑ c, imCoords (quaternionBasis i * star (quaternionBasis j)) c * conjImMatrix p c a := by rw [sum_leftRightMulMatrix_imCoords_mul_star p q hq]
    _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; ring

theorem cotangentTensorMap_antiSelfDualInclusion (p q : ℍ) (κ : W →L[ℝ] W') (hp : ‖p‖ = 1) (w : SelfDualTensor W) :
    pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) (antiSelfDualInclusion W w) =
      antiSelfDualInclusion W' (selfDualTensorMap q κ w) := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [cotangentTensorMap_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    antiSelfDualInclusion_apply, selfDualTensorMap_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, leftRightMulCLM_single]
  refine (sum_sum_sum_smul_eq_sum_smul (fun k l a => leftRightMulMatrix (star p) (star q) k i * (leftRightMulMatrix (star p) (star q) l j *
    (imCoords (star (quaternionBasis k) * quaternionBasis l) a / 2))) (fun a => κ (w a))).trans ?_
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  calc _ = (1 / 2 : ℝ) * ∑ k, ∑ l, leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j *
        imCoords (star (quaternionBasis k) * quaternionBasis l) a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    _ = (1 / 2 : ℝ) * ∑ c, imCoords (star (quaternionBasis i) * quaternionBasis j) c * conjImMatrix q c a := by rw [sum_leftRightMulMatrix_imCoords_star_mul p q hp]
    _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; ring
end SelfDualFormAlgebra
end MonopoleEquations
