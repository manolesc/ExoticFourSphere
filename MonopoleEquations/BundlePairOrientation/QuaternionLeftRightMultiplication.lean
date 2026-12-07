import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace QuaternionMultiplicationSign

def mulRight (q : ℍ) : ℍ →L[ℝ] ℍ := (ContinuousLinearMap.mul ℝ ℍ).flip q
@[simp] theorem mulRight_apply (q y : ℍ) : mulRight q y = y * q := rfl

theorem mulLeft_apply (q y : ℍ) : ContinuousLinearMap.mul ℝ ℍ q y = q * y := rfl

theorem mulLeft_mul (p q : ℍ) : ContinuousLinearMap.mul ℝ ℍ (p * q) =
    ContinuousLinearMap.mul ℝ ℍ p * ContinuousLinearMap.mul ℝ ℍ q := by
  ext1 y; simp [mul_assoc]

theorem mulLeft_one : ContinuousLinearMap.mul ℝ ℍ 1 = 1 := by ext1 y; simp

theorem mulLeft_neg_one : ContinuousLinearMap.mul ℝ ℍ (-1) = -1 := by ext1 y; simp

theorem mulRight_mul (p q : ℍ) : mulRight (p * q) = mulRight q * mulRight p := by
  ext1 y; simp [mul_assoc]

theorem mulRight_neg_one : mulRight (-1) = -1 := by ext1 y; simp

theorem mulLeft_mul_mulRight_comm (p q : ℍ) : ContinuousLinearMap.mul ℝ ℍ p * mulRight q = mulRight q * ContinuousLinearMap.mul ℝ ℍ p := by
  ext1 y; simp [mul_assoc]

theorem mulRight_smul (c : ℝ) (w : ℍ) : mulRight (c • w) = c • (mulRight (1 + w) - 1) := by
  ext1 y; simp [mul_add]

theorem mul_star_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p * star p = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem star_mul_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem inv_norm_smul_mul_self_eq_neg_one {w : ℍ} (hre : w.re = 0) (hw : w ≠ 0) :
    (‖w‖⁻¹ • w) * (‖w‖⁻¹ • w) = -1 := by
  have h1 : star w = -w := Quaternion.star_eq_neg.2 hre
  have h2 : w * w = -((Quaternion.normSq w : ℝ) : ℍ) := by
    rw [← Quaternion.self_mul_star, h1]; simp
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [smul_mul_smul_comm, h2, Quaternion.normSq_eq_norm_mul_self]
  have h3 : (‖w‖⁻¹ * ‖w‖⁻¹) * (‖w‖ * ‖w‖) = 1 := by field_simp
  ext <;> simp [h3]

theorem mulLeft_isInvertible_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : (ContinuousLinearMap.mul ℝ ℍ q).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.mul ℝ ℍ q)
    (ContinuousLinearMap.mul ℝ ℍ (star q))
    (fun y => by simp [← mul_assoc, star_mul_eq_one_of_norm_eq_one hq])
    (fun y => by simp [← mul_assoc, mul_star_eq_one_of_norm_eq_one hq]), rfl⟩

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

structure IsUnitalAlgebraHom (Λ : (ℍ →L[ℝ] ℍ) → (F →L[ℝ] F)) : Prop where
  map_add_smul : ∀ (c : ℝ) (L L' : ℍ →L[ℝ] ℍ), Λ (L + c • L') = Λ L + c • Λ L'
  map_one : Λ 1 = 1
  map_comp : ∀ L L' : ℍ →L[ℝ] ℍ, Λ (L ∘L L') = Λ L ∘L Λ L'

variable {Λ : (ℍ →L[ℝ] ℍ) → (F →L[ℝ] F)} (hΛ : IsUnitalAlgebraHom Λ)
include hΛ

theorem IsUnitalAlgebraHom.signMap_zero : Λ 0 = 0 := by
  simpa using hΛ.map_add_smul 1 0 0

theorem IsUnitalAlgebraHom.signMap_smul (c : ℝ) (L : ℍ →L[ℝ] ℍ) : Λ (c • L) = c • Λ L := by
  have := hΛ.map_add_smul c 0 L
  rw [zero_add, hΛ.signMap_zero, zero_add] at this; exact this

theorem IsUnitalAlgebraHom.signMap_add (L L' : ℍ →L[ℝ] ℍ) : Λ (L + L') = Λ L + Λ L' := by
  simpa using hΛ.map_add_smul 1 L L'

theorem IsUnitalAlgebraHom.signMap_sub (L L' : ℍ →L[ℝ] ℍ) : Λ (L - L') = Λ L - Λ L' := by
  have := hΛ.map_add_smul (-1) L L'
  simpa [sub_eq_add_neg] using this

theorem IsUnitalAlgebraHom.signMap_mul (L L' : ℍ →L[ℝ] ℍ) : Λ (L * L') = Λ L * Λ L' := hΛ.map_comp L L'

theorem IsUnitalAlgebraHom.map_neg_one : Λ (-1) = -1 := by
  have := hΛ.signMap_smul (-1) 1
  simpa [hΛ.map_one] using this

def IsUnitalAlgebraHom.toContinuousLinearMap : (ℍ →L[ℝ] ℍ) →L[ℝ] (F →L[ℝ] F) :=
  LinearMap.toContinuousLinearMap
    { toFun := Λ, map_add' := hΛ.signMap_add, map_smul' := hΛ.signMap_smul }

theorem IsUnitalAlgebraHom.toContinuousLinearMap_apply (L : ℍ →L[ℝ] ℍ) : hΛ.toContinuousLinearMap L = Λ L := rfl

theorem IsUnitalAlgebraHom.map_mulRight_inv_norm_smul (w : ℍ) :
    Λ (mulRight (‖w‖⁻¹ • w)) = ‖w‖⁻¹ • (Λ (mulRight (1 + w)) - 1) := by
  rw [mulRight_smul, hΛ.signMap_smul, hΛ.signMap_sub, hΛ.map_one]

theorem IsUnitalAlgebraHom.map_mulRight_inv_norm_smul_mul_self {w : ℍ} (hre : w.re = 0) (hw : w ≠ 0) :
    Λ (mulRight (‖w‖⁻¹ • w)) * Λ (mulRight (‖w‖⁻¹ • w)) = -1 := by
  rw [← hΛ.signMap_mul, ← mulRight_mul, inv_norm_smul_mul_self_eq_neg_one hre hw, mulRight_neg_one, hΛ.map_neg_one]

theorem IsUnitalAlgebraHom.map_mulLeft_mul_map_mulRight_comm (p q : ℍ) :
    Λ (ContinuousLinearMap.mul ℝ ℍ p) * Λ (mulRight q) = Λ (mulRight q) * Λ (ContinuousLinearMap.mul ℝ ℍ p) := by
  rw [← hΛ.signMap_mul, ← hΛ.signMap_mul, mulLeft_mul_mulRight_comm]
end

end QuaternionMultiplicationSign
end MonopoleEquations
