import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAndRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ}

@[simp] theorem imaginaryQuaternion_re (x : Fin 3 → ℝ) : (imaginaryQuaternion x).re = 0 := rfl
@[simp] theorem imaginaryQuaternion_imI (x : Fin 3 → ℝ) : (imaginaryQuaternion x).imI = x 0 := rfl
@[simp] theorem imaginaryQuaternion_imJ (x : Fin 3 → ℝ) : (imaginaryQuaternion x).imJ = x 1 := rfl
@[simp] theorem imaginaryQuaternion_imK (x : Fin 3 → ℝ) : (imaginaryQuaternion x).imK = x 2 := rfl
theorem quaternion_inner_eq_coords (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]; simp [Quaternion.re_mul]
theorem quaternion_norm_sq_eq_coords (a : ℍ) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, sq]
theorem imaginaryQuaternion_eq_sum (x : Fin 3 → ℝ) : imaginaryQuaternion x = ∑ k, x k • imaginaryUnits k := by
  ext <;> simp [imaginaryQuaternion, imaginaryUnits, Fin.sum_univ_three]
theorem star_imaginaryUnits (k : Fin 3) : star (imaginaryUnits k) = -imaginaryUnits k := by
  fin_cases k <;> ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_mul_self (k : Fin 3) : imaginaryUnits k * imaginaryUnits k = -1 := by
  fin_cases k <;> ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

namespace QuaternionStarNorm
theorem norm_eq_one_of_sum_sq_eq_one {a : ℍ} (h : a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1) : ‖a‖ = 1 := by
  rw [← quaternion_norm_sq_eq_coords] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
end QuaternionStarNorm
open QuaternionStarNorm

theorem norm_imaginaryUnits (k : Fin 3) : ‖imaginaryUnits k‖ = 1 := by
  apply norm_eq_one_of_sum_sq_eq_one; fin_cases k <;> simp [imaginaryUnits]
theorem norm_quaternionBasis (m : Fin 4) : ‖quaternionBasis m‖ = 1 := by
  apply norm_eq_one_of_sum_sq_eq_one; fin_cases m <;> simp [quaternionBasis]
theorem eq_sum_quaternionCoords_smul_quaternionBasis (p : ℍ) : p = ∑ m, quaternionCoords p m • quaternionBasis m := by
  ext <;> simp [quaternionCoords, quaternionBasis, Fin.sum_univ_four]
theorem imaginaryQuaternion_imCoords {p : ℍ} (hp : star p = -p) : imaginaryQuaternion (imCoords p) = p := by
  have h := congrArg (fun q : ℍ => q.re) hp
  simp at h
  ext <;> simp [imaginaryQuaternion, imCoords]
  linarith

namespace QuaternionStarNorm
theorem imCoords_sum_smul_imaginaryUnits (c : Fin 3 → ℝ) : imCoords (∑ k, c k • imaginaryUnits k) = c := by
  rw [← imaginaryQuaternion_eq_sum]; funext k; fin_cases k <;> simp [imCoords]
theorem quaternionCoords_sum_smul_quaternionBasis (c : Fin 4 → ℝ) : quaternionCoords (∑ m, c m • quaternionBasis m) = c := by
  funext k; fin_cases k <;> simp [quaternionCoords, quaternionBasis, Fin.sum_univ_four]
end QuaternionStarNorm

theorem mul_imaginaryUnits_mul_star (p : ℍ) (l : Fin 3) : p * imaginaryUnits l * star p = ∑ k, conjImMatrix p k l • imaginaryUnits k := by
  unfold conjImMatrix
  rw [← imaginaryQuaternion_eq_sum, imaginaryQuaternion_imCoords]
  simp [star_mul, star_imaginaryUnits, mul_assoc]
theorem conjImMatrix_one (k l : Fin 3) : conjImMatrix 1 k l = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits]
theorem conjImMatrix_mul (g h : ℍ) (k l : Fin 3) : conjImMatrix (g * h) k l = ∑ m, conjImMatrix g k m * conjImMatrix h m l := by
  have e : g * h * imaginaryUnits l * star (g * h) = ∑ k, (∑ m, conjImMatrix g k m * conjImMatrix h m l) • imaginaryUnits k := by
    rw [star_mul, show g * h * imaginaryUnits l * (star h * star g) = g * (h * imaginaryUnits l * star h) * star g by
      simp only [mul_assoc], mul_imaginaryUnits_mul_star h l, Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_smul_comm, smul_mul_assoc, mul_imaginaryUnits_mul_star g, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]; simp_rw [mul_comm]
  show imCoords (g * h * imaginaryUnits l * star (g * h)) k = _
  rw [e, imCoords_sum_smul_imaginaryUnits]
theorem conjImMatrix_star_apply_swap (g : ℍ) (k l : Fin 3) : conjImMatrix (star g) k l = conjImMatrix g l k := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem leftRightMulMatrix_one (m n : Fin 4) : leftRightMulMatrix 1 1 m n = if m = n then 1 else 0 := by
  fin_cases m <;> fin_cases n <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis]
theorem leftRightMulMatrix_mul (g h g' h' : ℍ) (m n : Fin 4) :
    leftRightMulMatrix (g * g') (h * h') m n = ∑ p, leftRightMulMatrix g h m p * leftRightMulMatrix g' h' p n := by
  have e : g * g' * quaternionBasis n * star (h * h') = ∑ m, (∑ p, leftRightMulMatrix g h m p * leftRightMulMatrix g' h' p n) • quaternionBasis m := by
    rw [star_mul, show g * g' * quaternionBasis n * (star h' * star h) = g * (g' * quaternionBasis n * star h') * star h by
      simp only [mul_assoc]]
    conv_lhs => rw [eq_sum_quaternionCoords_smul_quaternionBasis (g' * quaternionBasis n * star h')]
    rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_smul_comm, smul_mul_assoc]
    conv_lhs => arg 2; ext p; rw [eq_sum_quaternionCoords_smul_quaternionBasis (g * quaternionBasis p * star h)]
    simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]; simp_rw [mul_comm, leftRightMulMatrix]
  show quaternionCoords (g * g' * quaternionBasis n * star (h * h')) m = _
  rw [e, quaternionCoords_sum_smul_quaternionBasis]
theorem leftRightMulMatrix_star (g h : ℍ) (m n : Fin 4) : leftRightMulMatrix (star g) (star h) m n = leftRightMulMatrix g h n m := by
  fin_cases m <;> fin_cases n <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
theorem complexMulMatrix_one (a b : Fin 2) : complexMulMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]
theorem complexMulMatrix_mul (z w : ℂ) (a b : Fin 2) : complexMulMatrix (z * w) a b = ∑ c, complexMulMatrix z a c * complexMulMatrix w c b := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix, Fin.sum_univ_two] <;> ring
theorem complexMulMatrix_star (z : ℂ) (a b : Fin 2) : complexMulMatrix (star z) a b = complexMulMatrix z b a := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]

namespace QuaternionStarNorm
theorem quaternion_star_mul_self_eq_one_iff_norm (q : ℍ) : star q * q = 1 ↔ ‖q‖ = 1 := by
  rw [Quaternion.star_mul_self, ← Quaternion.coe_one, Quaternion.coe_inj,
    Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h; nlinarith [norm_nonneg q]
  · intro h; rw [h, mul_one]
theorem quaternion_mul_star_self_eq_one_iff_norm (q : ℍ) : q * star q = 1 ↔ ‖q‖ = 1 := by
  rw [Quaternion.self_mul_star, ← quaternion_star_mul_self_eq_one_iff_norm, Quaternion.star_mul_self]
theorem complex_star_mul_self_eq_one_iff_norm (z : ℂ) : star z * z = 1 ↔ ‖z‖ = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj,
    Complex.normSq_eq_norm_sq]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; rw [h]; norm_num
theorem complex_mul_star_self_eq_one_iff_norm (z : ℂ) : z * star z = 1 ↔ ‖z‖ = 1 := by
  rw [mul_comm, complex_star_mul_self_eq_one_iff_norm]
def starContinuousLinearMap : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c g => Prod.ext (funext fun a => by ext <;> simp)
      (funext fun b => by apply Complex.ext <;> simp) }
theorem starContinuousLinearMap_apply (g : GaugeAmbientAlgebra r s) : starContinuousLinearMap g = star g := rfl
end QuaternionStarNorm

theorem mem_unitary_iff (g : GaugeAmbientAlgebra r s) :
    g ∈ unitary (GaugeAmbientAlgebra r s) ↔ (∀ a, ‖g.1 a‖ = 1) ∧ ∀ b, ‖g.2 b‖ = 1 := by
  rw [Unitary.mem_iff]
  simp only [Prod.ext_iff, funext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star,
    Pi.mul_apply, Pi.star_apply, Prod.fst_one, Prod.snd_one, Pi.one_apply, quaternion_star_mul_self_eq_one_iff_norm,
    quaternion_mul_star_self_eq_one_iff_norm, complex_star_mul_self_eq_one_iff_norm]
  simp only [complex_mul_star_self_eq_one_iff_norm]
  tauto
theorem isCompact_coe_unitary : IsCompact (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun g hg => ?_⟩
  rw [SetLike.mem_coe, mem_unitary_iff] at hg
  rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun a => (hg.1 a).le, fun b => (hg.2 b).le⟩
theorem exp_toGaugeAlgebra_mem_unitary (ξ : InfinitesimalGaugeAlgebra r s) : NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) ∈ unitary (GaugeAmbientAlgebra r s) := by
  let +nondep : NormedAlgebra ℚ (GaugeAmbientAlgebra r s) := .restrictScalars ℚ ℝ (GaugeAmbientAlgebra r s)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra]
  · apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem star_fderiv_mul_star_eq_neg_of_unitary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : E → GaugeAmbientAlgebra r s}
    {k' : E →L[ℝ] GaugeAmbientAlgebra r s} {x : E} (hk : HasFDerivAt k k' x)
    (hu : ∀ᶠ y in 𝓝 x, k y ∈ unitary (GaugeAmbientAlgebra r s)) (v : E) :
    star (k' v * star (k x)) = -(k' v * star (k x)) ∧ star (star (k x) * k' v) = -(star (k x) * k' v) := by
  have hS : HasFDerivAt (fun y => star (k y)) ((starContinuousLinearMap : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s) ∘L k') x :=
    (starContinuousLinearMap : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).hasFDerivAt.comp x hk
  have h1 := hk.mul' hS
  have h2 := hS.mul' hk
  have c1 : HasFDerivAt (k * fun y => star (k y)) (0 : E →L[ℝ] GaugeAmbientAlgebra r s) x :=
    (hasFDerivAt_const (1 : GaugeAmbientAlgebra r s) x).congr_of_eventuallyEq
      (hu.mono fun y hy => (Unitary.mem_iff.1 hy).2)
  have c2 : HasFDerivAt ((fun y => star (k y)) * k) (0 : E →L[ℝ] GaugeAmbientAlgebra r s) x :=
    (hasFDerivAt_const (1 : GaugeAmbientAlgebra r s) x).congr_of_eventuallyEq
      (hu.mono fun y hy => (Unitary.mem_iff.1 hy).1)
  have e1 := congrArg (fun L : E →L[ℝ] GaugeAmbientAlgebra r s => L v) (h1.unique c1)
  have e2 := congrArg (fun L : E →L[ℝ] GaugeAmbientAlgebra r s => L v) (h2.unique c2)
  simp [starContinuousLinearMap_apply] at e1 e2
  constructor
  · rw [star_mul, star_star]; exact eq_neg_of_add_eq_zero_left e1
  · rw [star_mul, star_star]; exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e2)

end MonopoleEquations
