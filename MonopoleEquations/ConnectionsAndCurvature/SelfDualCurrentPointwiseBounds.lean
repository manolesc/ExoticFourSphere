import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCurrents
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SelfDualCurrentIdentity

def selfDualBasisMatrix : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]],
    ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]]

theorem selfDualFormCoeff_eq_selfDualBasisMatrix (a : Fin 3) (i j : Fin 4) : selfDualFormCoeff a i j = selfDualBasisMatrix a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [selfDualFormCoeff, selfDualBasisMatrix, quaternionBasis, imCoords, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem imCoords_quaternionBasis_mul_star (a : Fin 3) (i j : Fin 4) : imCoords (quaternionBasis i * star (quaternionBasis j)) a = -selfDualFormCoeff a i j := by
  simp [selfDualFormCoeff]

theorem re_quaternionBasis_mul_star (i j : Fin 4) : (quaternionBasis i * star (quaternionBasis j)).re = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [quaternionBasis, Quaternion.re_mul]

theorem selfDualFormCoeff_swap (a : Fin 3) (i j : Fin 4) : selfDualFormCoeff a j i = -selfDualFormCoeff a i j := by
  rw [selfDualFormCoeff_eq_selfDualBasisMatrix, selfDualFormCoeff_eq_selfDualBasisMatrix]; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [selfDualBasisMatrix]

theorem quaternion_eq_re_add_sum_imCoords (p : ℍ) : p = p.re • (1 : ℍ) + ∑ a, imCoords p a • imaginaryUnits a := by
  ext <;> simp [imCoords, imaginaryUnits, Fin.sum_univ_three]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem quaternionMul_eq_re_smul_add_sum_imCoords (h : P.IsQuaternionicUnitary) (p : ℍ) (v : V) :
    P.quaternionMul p v = p.re • v + ∑ a, imCoords p a • P.quaternionMul (imaginaryUnits a) v := by
  conv_lhs => rw [quaternion_eq_re_add_sum_imCoords p]
  simp [map_add, map_sum, map_smul, h.quaternionMul_one]

theorem quaternionMul_apply_quaternionMul (h : P.IsQuaternionicUnitary) (a b : ℍ) (w : V) : P.quaternionMul a (P.quaternionMul b w) = P.quaternionMul (a * b) w := by
  rw [h.quaternionMul_mul]; rfl

theorem inner_symbol_apply_symbol_apply (h : P.IsQuaternionicUnitary) (i j : Fin 4) (v w : V) :
    ⟪P.symbol i v, P.symbol j w⟫ = (if i = j then ⟪v, w⟫ else 0) - ∑ a, selfDualFormCoeff a i j * ⟪v, P.quaternionMul (imaginaryUnits a) w⟫ := by
  simp only [QuaternionicRepresentation.symbol]
  rw [h.inner_quaternionMul_left, star_star, quaternionMul_apply_quaternionMul h, quaternionMul_eq_re_smul_add_sum_imCoords h, inner_add_right,
    inner_smul_right, inner_sum, re_quaternionBasis_mul_star]
  simp only [inner_smul_right, imCoords_quaternionBasis_mul_star]
  split_ifs <;> simp [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem sum_sq_selfDualFormCoeff_mulVec (a : Fin 3) (c : Fin 4 → ℝ) : ∑ i, (∑ j, selfDualFormCoeff a i j * c j) ^ 2 = ∑ j, c j ^ 2 := by
  simp only [selfDualFormCoeff_eq_selfDualBasisMatrix]
  fin_cases a <;> simp [selfDualBasisMatrix, Fin.sum_univ_four] <;> ring

theorem norm_sq_realFourSpace (x : RealFourSpace) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

theorem sum_inner_imaginaryUnit_sq_le (h : P.IsQuaternionicUnitary) (a : Fin 3) (B : CotangentTensor V) (v : V) :
    ∑ j, ⟪P.quaternionMul (imaginaryUnits a) (B j), v⟫ ^ 2 ≤ ‖B‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := abs_real_inner_le_norm (P.quaternionMul (imaginaryUnits a) (B j)) v
  rw [h.norm_quaternionMul, norm_imaginaryUnits, one_mul] at h1
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem norm_principalSymbol_sq_eq (h : P.IsQuaternionicUnitary) (B : CotangentTensor V) : ‖principalSymbol P.symbol B‖ ^ 2 = ‖B‖ ^ 2 - ∑ a, P.selfDualQuadraticForm a B := by
  rw [← real_inner_self_eq_norm_sq, principalSymbol_apply, sum_inner]
  simp_rw [inner_sum, inner_symbol_apply_symbol_apply h]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [QuaternionicRepresentation.selfDualQuadraticForm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    real_inner_self_eq_norm_sq]
  congr 1
  calc _ = ∑ i, ∑ a, ∑ j, selfDualFormCoeff a i j * ⟪P.quaternionMul (imaginaryUnits a) (B j), B i⟫ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_comm]
     _ = _ := Finset.sum_comm

theorem norm_sq_sub_selfDualQuadraticForm_zero (h : P.IsQuaternionicUnitary) (B : CotangentTensor V) : ‖B‖ ^ 2 - P.selfDualQuadraticForm 0 B = P.antiholomorphicPartNormSq B := by
  simp only [QuaternionicRepresentation.selfDualQuadraticForm, QuaternionicRepresentation.antiholomorphicPartNormSq, selfDualFormCoeff_eq_selfDualBasisMatrix]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, norm_sub_sq_real, norm_sub_sq_real, h.norm_quaternionMul, h.norm_quaternionMul, norm_imaginaryUnits]
  simp [selfDualBasisMatrix, Fin.sum_univ_four]
  have s1 := h.inner_quaternionMul_imaginaryUnits_eq_neg 0 (B 0) (B 1)
  have s2 := h.inner_quaternionMul_imaginaryUnits_eq_neg 0 (B 2) (B 3)
  rw [real_inner_comm (B 0), real_inner_comm (B 2)]
  linear_combination s1 + s2

theorem norm_selfDualCurrent_le (h : P.IsQuaternionicUnitary) (a : Fin 3) (B : CotangentTensor V) (v : V) : ‖P.selfDualCurrent a B v‖ ≤ ‖B‖ * ‖v‖ := by
  have h1 : ‖P.selfDualCurrent a B v‖ ^ 2 ≤ (‖B‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_realFourSpace, mul_pow]
    simp only [QuaternionicRepresentation.selfDualCurrent, PiLp.toLp_apply]
    rw [sum_sq_selfDualFormCoeff_mulVec]
    exact sum_inner_imaginaryUnit_sq_le h a B v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

theorem sum_selfDualCurrent_apply (h : P.IsQuaternionicUnitary) (B : CotangentTensor V) (v : V) (i : Fin 4) :
    ∑ a, P.selfDualCurrent a B v i = ⟪B i, v⟫ - ⟪principalSymbol P.symbol B, P.symbol i v⟫ := by
  simp only [QuaternionicRepresentation.selfDualCurrent, PiLp.toLp_apply, principalSymbol_apply, sum_inner, inner_symbol_apply_symbol_apply h, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, h.inner_quaternionMul_imaginaryUnits_eq_neg,
    (fun a j => selfDualFormCoeff_swap a i j : ∀ a j, selfDualFormCoeff a j i = -selfDualFormCoeff a i j)]
  rw [Finset.sum_comm]
  simp

theorem abs_currentDivergenceError_le (h : P.IsQuaternionicUnitary) (a : Fin 3) (κ : CotangentTensor ℍ) (B : CotangentTensor V) (v : V) :
    |P.currentDivergenceError a κ B v| ≤ 8 * ‖κ‖ * ‖B‖ * ‖v‖ := by
  set C : Fin 4 → Fin 3 → ℝ := fun i b => imCoords (κ i * imaginaryUnits a - imaginaryUnits a * κ i) b
  set c : Fin 4 → ℝ := fun j => ⟪P.quaternionMul (imaginaryUnits a) (B j), v⟫
  set D : Fin 4 → Fin 3 → ℝ := fun i b => ∑ j, selfDualFormCoeff b i j * c j
  have he : P.currentDivergenceError a κ B v = ∑ p ∈ Finset.univ ×ˢ Finset.univ, C p.1 p.2 * D p.1 p.2 := by
    rw [Finset.sum_product]; rfl
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ) (fun p : Fin 4 × Fin 3 => C p.1 p.2)
    (fun p => D p.1 p.2)
  rw [← he] at hCS
  simp only [Finset.sum_product] at hCS
  have hC : ∑ i, ∑ b, C i b ^ 2 ≤ 4 * ‖κ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ∑ b, C i b ^ 2 ≤ ‖κ i * imaginaryUnits a - imaginaryUnits a * κ i‖ ^ 2 := by
      simp only [C, imCoords, Fin.sum_univ_three, quaternion_norm_sq_eq_coords]
      simp
      nlinarith [sq_nonneg (κ i * imaginaryUnits a - imaginaryUnits a * κ i).re]
    have h2 : ‖κ i * imaginaryUnits a - imaginaryUnits a * κ i‖ ≤ 2 * ‖κ i‖ := by
      calc _ ≤ ‖κ i * imaginaryUnits a‖ + ‖imaginaryUnits a * κ i‖ := norm_sub_le _ _
        _ = 2 * ‖κ i‖ := by rw [norm_mul, norm_mul, norm_imaginaryUnits]; ring
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  have hD : ∑ i, ∑ b, D i b ^ 2 = 3 * ∑ j, c j ^ 2 := by
    rw [Finset.sum_comm]
    simp only [D, sum_sq_selfDualFormCoeff_mulVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hc := sum_inner_imaginaryUnit_sq_le h a B v
  have key : (P.currentDivergenceError a κ B v) ^ 2 ≤ (8 * ‖κ‖ * ‖B‖ * ‖v‖) ^ 2 := by
    have hk := sq_nonneg ‖κ‖
    have hb := mul_nonneg (sq_nonneg ‖B‖) (sq_nonneg ‖v‖)
    calc _ ≤ (4 * ‖κ‖ ^ 2) * (3 * (‖B‖ ^ 2 * ‖v‖ ^ 2)) := by
          refine hCS.trans (mul_le_mul hC ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
          rw [hD]; linarith
      _ ≤ _ := by nlinarith
  exact abs_le_of_sq_le_sq key (by positivity)

theorem sum_norm_le_two_mul_norm (κ : CotangentTensor ℍ) : ∑ i, ‖κ i‖ ≤ 2 * ‖κ‖ := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ)) (fun i => ‖κ i‖)
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [← PiLp.norm_sq_eq_of_L2] at h1
  have h2 : (∑ i, ‖κ i‖) ^ 2 ≤ (2 * ‖κ‖) ^ 2 := by rw [mul_pow]; norm_num at h1 ⊢; linarith
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity) two_ne_zero).1 h2

theorem norm_sum_symbol_quaternionMul_le (h : P.IsQuaternionicUnitary) (κ : CotangentTensor ℍ) (v : V) : ‖∑ i, P.symbol i (P.quaternionMul (κ i) v)‖ ≤ 2 * ‖κ‖ * ‖v‖ := by
  calc _ ≤ ∑ i, ‖P.symbol i (P.quaternionMul (κ i) v)‖ := norm_sum_le _ _
    _ = (∑ i, ‖κ i‖) * ‖v‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [QuaternionicRepresentation.symbol]
        rw [h.norm_quaternionMul, h.norm_quaternionMul, norm_star, norm_quaternionBasis, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_norm_le_two_mul_norm κ) (norm_nonneg _)

theorem complexStructure_apply (v : RealFourSpace) : complexStructure v = WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2] := by
  ext m
  fin_cases m <;> simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem covariantDeriv_zero_apply (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) (k : Fin 4) : covariantDeriv e (0 : Connection ℝ) f x k = e.directionalDeriv k f x := by
  simp [covariantDerivAlong]

theorem firstOrderOperator_twistedConnection (h : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (Ψ : RealFourSpace → V) (x : RealFourSpace) (θ : RealFourSpace → RealFourSpace) :
    covariantFirstOrderOperator e (P.twistedConnection e A θ) P.symbol Ψ x =
      P.chiralOperator e A Ψ x + ∑ i, P.symbol i (P.quaternionMul (θ x i • imaginaryUnits 0 - e.connectionFormJKPart x i) (Ψ x)) := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.twistedConnection, QuaternionicRepresentation.positiveSpinorConnection, Frame.connectionFormJKPart, PiLp.toLp_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sub, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, Frame.connectionFormICoeff, PiLp.toLp_apply, add_smul]
  abel

theorem sum_symbol_quaternionMul_scaledComplexGradient (h : P.IsQuaternionicUnitary) (e : Frame) (Ψ : RealFourSpace → V) (x : RealFourSpace) (c : ℝ) (f : RealFourSpace → ℝ) :
    ∑ i, P.symbol i (P.quaternionMul (e.scaledComplexGradient c f x i • imaginaryUnits 0) (Ψ x)) = (-c) • ∑ k, e.directionalDeriv k f x • P.symbol k (Ψ x) := by
  have L : ∑ i, P.symbol i (P.quaternionMul (e.scaledComplexGradient c f x i • imaginaryUnits 0) (Ψ x)) =
      P.quaternionMul (∑ i, star (quaternionBasis i) * (e.scaledComplexGradient c f x i • imaginaryUnits 0)) (Ψ x) := by
    rw [map_sum, ContinuousLinearMap.sum_apply]; simp only [QuaternionicRepresentation.symbol, quaternionMul_apply_quaternionMul h]
  have R : (-c) • ∑ k, e.directionalDeriv k f x • P.symbol k (Ψ x) = P.quaternionMul ((-c) • ∑ k, e.directionalDeriv k f x • star (quaternionBasis k)) (Ψ x) := by
    simp only [map_smul, map_sum, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, QuaternionicRepresentation.symbol]
  rw [L, R]
  refine congrArg (fun p => P.quaternionMul p (Ψ x)) ?_
  simp only [Frame.scaledComplexGradient, complexStructure_apply, PiLp.smul_apply, covariantDeriv_zero_apply]
  ext <;> simp [Fin.sum_univ_four, quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

end MonopoleEquations.SelfDualCurrentIdentity
