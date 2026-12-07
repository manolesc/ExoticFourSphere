import MonopoleEquations.ConnectionsAndCurvature.UnitQuaternionConjugationMatrices
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SelfDualCurrentCovariance
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem inner_quaternionMul_imaginaryUnits_map_of_unitary (h : P.IsQuaternionicUnitary) (p : ℍ) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (a : Fin 3)
    (b c : V) :
    ⟪P.quaternionMul (imaginaryUnits a) ((P.quaternionMul p * P.groupAction g) b), (P.quaternionMul p * P.groupAction g) c⟫ = ∑ d, conjImMatrix p a d * ⟪P.quaternionMul (imaginaryUnits d) b, c⟫ := by
  simp only [ContinuousLinearMap.mul_apply]
  rw [QuaternionicActionDerivative.inner_quaternionMul_eq_inner_star h p]
  have e1 : star p * imaginaryUnits a * p = ∑ d, conjImMatrix p a d • imaginaryUnits d := by
    have := mul_imaginaryUnits_mul_star (star p) a; rw [star_star] at this; rw [this]; simp [conjImMatrix_star_apply_swap]
  have e2 : P.quaternionMul (star p) (P.quaternionMul (imaginaryUnits a) (P.quaternionMul p (P.groupAction g b))) = P.quaternionMul (star p * imaginaryUnits a * p) (P.groupAction g b) := by
    rw [h.quaternionMul_mul, h.quaternionMul_mul]; rfl
  have e3 : ∀ (z : ℍ) (y : V), P.quaternionMul z (P.groupAction g y) = P.groupAction g (P.quaternionMul z y) := fun z y =>
    (congrArg (fun L => L y) (h.groupAction_commute_quaternionMul g z)).symm
  rw [e2, e3, h.inner_groupAction_groupAction hg, e1, QuaternionicActionDerivative.quaternionMul_sum_imaginaryUnits_apply]
  simp [sum_inner, real_inner_smul_left]

theorem cotangentTensorMap_leftRightMulCLM_star_apply (p q : ℍ) (U : V →L[ℝ] V) (B' : CotangentTensor V) (j : Fin 4) :
    pullbackTensorMap (leftRightMulCLM (star p) (star q)) U B' j = ∑ l, leftRightMulMatrix p q j l • U (B' l) := by
  simp [cotangentTensorMap_apply, leftRightMulCLM_star_single_apply]

theorem inner_quaternionMul_cotangentTensorMap_of_unitary (h : P.IsQuaternionicUnitary) (p q : ℍ) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (a : Fin 3)
    (B' : CotangentTensor V) (v : V) (j : Fin 4) :
    ⟪P.quaternionMul (imaginaryUnits a) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (P.quaternionMul p * P.groupAction g) B' j), (P.quaternionMul p * P.groupAction g) v⟫ =
      ∑ l, leftRightMulMatrix p q j l * ∑ f, conjImMatrix p a f * ⟪P.quaternionMul (imaginaryUnits f) (B' l), v⟫ := by
  rw [cotangentTensorMap_leftRightMulCLM_star_apply]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, inner_quaternionMul_imaginaryUnits_map_of_unitary h p hg]

theorem sum_selfDualFormCoeff_mul_inner_cotangentTensorMap (h : P.IsQuaternionicUnitary) {p : ℍ} (hp : ‖p‖ = 1) (q : ℍ) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (a b : Fin 3) (B' : CotangentTensor V) (v : V) (i : Fin 4) :
    ∑ j, selfDualFormCoeff b i j * ⟪P.quaternionMul (imaginaryUnits a) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (P.quaternionMul p * P.groupAction g) B' j),
      (P.quaternionMul p * P.groupAction g) v⟫ =
      ∑ m, ∑ c, leftRightMulMatrix p q i m * conjImMatrix p b c *
        (∑ f, conjImMatrix p a f * ∑ l, selfDualFormCoeff c m l * ⟪P.quaternionMul (imaginaryUnits f) (B' l), v⟫) := by
  simp_rw [inner_quaternionMul_cotangentTensorMap_of_unitary h p q hg]
  rw [sum_vector_matrix_mul_swap (fun j => selfDualFormCoeff b i j) (leftRightMulMatrix p q) (fun l => ∑ f, conjImMatrix p a f * ⟪P.quaternionMul (imaginaryUnits f) (B' l), v⟫)]
  simp_rw [sum_selfDualFormCoeff_mul_leftRightMulMatrix_of_norm_left q hp b i]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring

theorem selfDualCurrent_cotangentTensorMap_of_unitary (h : P.IsQuaternionicUnitary) {p : ℍ} (hp : ‖p‖ = 1) (q : ℍ) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (a : Fin 3) (B' : CotangentTensor V) (v : V) (i : Fin 4) :
    P.selfDualCurrent a (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (P.quaternionMul p * P.groupAction g) B') ((P.quaternionMul p * P.groupAction g) v) i =
      ∑ d, ∑ f, conjImMatrix p a d * conjImMatrix p a f *
        (∑ m, leftRightMulMatrix p q i m * ∑ l, selfDualFormCoeff d m l * ⟪P.quaternionMul (imaginaryUnits f) (B' l), v⟫) := by
  simp only [QuaternionicRepresentation.selfDualCurrent, WithLp.ofLp_toLp]
  rw [sum_selfDualFormCoeff_mul_inner_cotangentTensorMap h hp q hg]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring

theorem selfDualQuadraticForm_cotangentTensorMap_of_unitary (h : P.IsQuaternionicUnitary) {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (a : Fin 3) (B' : CotangentTensor V) :
    P.selfDualQuadraticForm a (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (P.quaternionMul p * P.groupAction g) B') =
      ∑ d, ∑ f, conjImMatrix p a d * conjImMatrix p a f * ∑ m, ∑ l, selfDualFormCoeff d m l * ⟪P.quaternionMul (imaginaryUnits f) (B' l), B' m⟫ := by
  have key : ∀ i j, ⟪P.quaternionMul (imaginaryUnits a) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (P.quaternionMul p * P.groupAction g) B' j),
      pullbackTensorMap (leftRightMulCLM (star p) (star q)) (P.quaternionMul p * P.groupAction g) B' i⟫ =
      ∑ l, ∑ m, leftRightMulMatrix p q j l * leftRightMulMatrix p q i m *
        (∑ f, conjImMatrix p a f * ⟪P.quaternionMul (imaginaryUnits f) (B' l), B' m⟫) := fun i j => by
    rw [cotangentTensorMap_leftRightMulCLM_star_apply p q _ B' i]
    simp only [inner_sum, real_inner_smul_right, inner_quaternionMul_cotangentTensorMap_of_unitary h p q hg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  show ∑ i, ∑ j, selfDualFormCoeff a i j * _ = _
  simp_rw [key]
  rw [sum_bilinear_matrix_mul_swap (selfDualFormCoeff a) (leftRightMulMatrix p q) (fun l m => ∑ f, conjImMatrix p a f * ⟪P.quaternionMul (imaginaryUnits f) (B' l), B' m⟫)]
  simp_rw [sum_sum_selfDualFormCoeff_leftRightMulMatrix_of_norm_right p hq a]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring

theorem imCoords_sum_smul (c : Fin 4 → ℝ) (z : Fin 4 → ℍ) (b : Fin 3) :
    imCoords (∑ j, c j • z j) b = ∑ j, c j * imCoords (z j) b := by
  simp only [QuaternionicConnectionTensor.imCoords_eq_inner, inner_sum, real_inner_smul_right]

theorem imCoords_commutator_cotangentTensorMap_conj {p : ℍ} (hp : ‖p‖ = 1) (q : ℍ) (κ' : CotangentTensor ℍ) (a b : Fin 3) (i : Fin 4) :
    imCoords (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (ContinuousLinearMap.mulLeftRight ℝ ℍ p (star p)) κ' i *
        imaginaryUnits a - imaginaryUnits a *
        pullbackTensorMap (leftRightMulCLM (star p) (star q)) (ContinuousLinearMap.mulLeftRight ℝ ℍ p (star p)) κ' i) b =
      ∑ e, conjImMatrix p b e * ∑ j, leftRightMulMatrix p q i j *
        ∑ d, conjImMatrix p a d * imCoords (κ' j * imaginaryUnits d - imaginaryUnits d * κ' j) e := by
  rw [cotangentTensorMap_leftRightMulCLM_star_apply]
  simp only [ContinuousLinearMap.mulLeftRight_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, imCoords_sum_smul]
  simp_rw [imCoords_commutator_conj_of_norm_eq_one hp]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring

theorem currentDivergenceError_cotangentTensorMap_of_unitary (h : P.IsQuaternionicUnitary) {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (a : Fin 3) (κ' : CotangentTensor ℍ) (B' : CotangentTensor V) (v : V) :
    P.currentDivergenceError a (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (ContinuousLinearMap.mulLeftRight ℝ ℍ p (star p)) κ')
        (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (P.quaternionMul p * P.groupAction g) B') ((P.quaternionMul p * P.groupAction g) v) =
      ∑ d, ∑ f, conjImMatrix p a d * conjImMatrix p a f * ∑ j, ∑ e, imCoords (κ' j * imaginaryUnits d - imaginaryUnits d * κ' j) e *
        ∑ l, selfDualFormCoeff e j l * ⟪P.quaternionMul (imaginaryUnits f) (B' l), v⟫ := by
  unfold QuaternionicRepresentation.currentDivergenceError
  simp_rw [imCoords_commutator_cotangentTensorMap_conj hp q κ' a, sum_selfDualFormCoeff_mul_inner_cotangentTensorMap h hp q hg a]
  have hY : ∀ (i : Fin 4) (b : Fin 3), ∑ m, ∑ c, leftRightMulMatrix p q i m * conjImMatrix p b c *
      (∑ f, conjImMatrix p a f * ∑ l, selfDualFormCoeff c m l * ⟪P.quaternionMul (imaginaryUnits f) (B' l), v⟫) =
      ∑ c, conjImMatrix p b c * ∑ m, leftRightMulMatrix p q i m *
        (∑ f, conjImMatrix p a f * ∑ l, selfDualFormCoeff c m l * ⟪P.quaternionMul (imaginaryUnits f) (B' l), v⟫) := fun i b => by
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring
  simp_rw [hY]
  simp_rw [sum_mul_transform_eq_of_orthonormal_fin_three (conjImMatrix p) (QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp)]
  rw [Finset.sum_comm]
  simp_rw [sum_mul_transform_eq_of_orthonormal_fin_four (leftRightMulMatrix p q) (sum_leftRightMulMatrix_mul_eq_ite hp hq)]
  exact sum_mul_sum_mul_sum_rearrange (conjImMatrix p a) (fun j d e => imCoords (κ' j * imaginaryUnits d - imaginaryUnits d * κ' j) e)
    (fun j e f => ∑ l, selfDualFormCoeff e j l * ⟪P.quaternionMul (imaginaryUnits f) (B' l), v⟫)

theorem selfDualTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (p : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap p κ w a = ∑ b, conjImMatrix p a b • κ (w b) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply]

theorem inner_selfDualTensorMap_adjointAction_momentMap (h : P.IsQuaternionicUnitary) (p : ℍ) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (F : SelfDualTensor (InfinitesimalGaugeAlgebra r s))
    (v : V) (a : Fin 3) :
    ⟪selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction g) F a, P.momentMap ((P.quaternionMul p * P.groupAction g) v) a⟫ =
      ∑ d, ∑ f, conjImMatrix p a d * conjImMatrix p a f * ⟪F d, P.momentMap v f⟫ := by
  simp only [QuaternionicRepresentation.momentMap, ContinuousLinearMap.mul_apply, h.polarizedMomentMap_quaternionMul, h.polarizedMomentMap_groupAction hg, selfDualTensorMap_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary hg]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => by ring

end MonopoleEquations.SelfDualCurrentCovariance
