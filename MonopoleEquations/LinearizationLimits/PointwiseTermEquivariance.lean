import MonopoleEquations.LinearizationLimits.DeformationDomainTransition
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace DeformationDomainOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sum_rotate_smul_rotate_of_orthogonal {W : Type} [AddCommGroup W] [Module ℝ W] (O : Fin 3 → Fin 3 → ℝ)
    (hO : ∀ j l, ∑ i, O i j * O i l = if j = l then 1 else 0) (w : Fin 3 → ℝ) (z : Fin 3 → W) :
    ∑ i, (∑ j, O i j * w j) • (∑ l, O i l • z l) = ∑ j, w j • z j := by
  have key : ∀ l, ∑ i, (∑ j, O i j * w j) * O i l = w l := by
    intro l
    calc ∑ i, (∑ j, O i j * w j) * O i l = ∑ j, (∑ i, O i j * O i l) * w j := by
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = w l := by simp [hO]
  calc ∑ i, (∑ j, O i j * w j) • (∑ l, O i l • z l)
        = ∑ i, ∑ l, ((∑ j, O i j * w j) * O i l) • z l := by simp only [Finset.smul_sum, smul_smul]
    _ = ∑ l, (∑ i, (∑ j, O i j * w j) * O i l) • z l := by
          rw [Finset.sum_comm]; simp only [Finset.sum_smul]
    _ = ∑ l, w l • z l := by simp only [key]

theorem star_mul_self_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem selfDualTensorMap_one_apply (p : ℍ) (w : SelfDualTensor ℝ) (i : Fin 3) :
    selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) w i = ∑ j, conjImMatrix p i j * w j := by
  simp [selfDualTensorMap_apply]

section
variable (P : QuaternionicRepresentation r s V)
def imaginaryQuaternionMulSpinor (w : SelfDualTensor ℝ) (u : DeformationDomainFiber r s V) : DeformationDomainFiber r s V := orthogonalSumMk (P.quaternionMul (imaginaryQuaternion fun i => w i) u.fst) 0
def contractSelfDualToScalar (w : SelfDualTensor ℝ) (u : DeformationDomainFiber r s V) : DeformationDomainFiber r s V := orthogonalSumMk 0 (orthogonalSumMk (∑ i, w i • u.snd.snd i) 0)
def smulScalarToSelfDual (w : SelfDualTensor ℝ) (u : DeformationDomainFiber r s V) : DeformationDomainFiber r s V :=
  orthogonalSumMk 0 (orthogonalSumMk 0 (WithLp.toLp 2 fun i => w i • u.snd.fst))
def couplingScaleScalar (c : GaugeFactor r s → ℝ) (u : DeformationDomainFiber r s V) : DeformationDomainFiber r s V := orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale c u.snd.fst) 0)
def matterProjection (π : V →L[ℝ] V) (u : DeformationDomainFiber r s V) : DeformationDomainFiber r s V := orthogonalSumMk (π u.fst) 0
def momentMapPairing (u v : DeformationDomainFiber r s V) : DeformationDomainFiber r s V := orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 u.fst v.fst))
def infinitesimalActionPairing (u v : DeformationDomainFiber r s V) : DeformationDomainFiber r s V := orthogonalSumMk (P.infinitesimalAction u.snd.fst v.fst) 0
def circleFactorGeneratorElement (b : Fin s) : DeformationDomainFiber r s V := orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr b)) 0)
end

variable {P : QuaternionicRepresentation r s V} {k : SpinGaugeMonoid r s}

theorem imaginaryQuaternionMulSpinor_deformationDomainTransition (hP : P.IsQuaternionicUnitary) (hk1 : ‖k.1‖ = 1) (w : SelfDualTensor ℝ) (u : DeformationDomainFiber r s V) :
    imaginaryQuaternionMulSpinor P (selfDualTensorMap k.1 1 w) (deformationDomainTransition P k u) = deformationDomainTransition P k (imaginaryQuaternionMulSpinor P w u) := by
  apply orthogonalSum_ext
  · have e1 : (fun i => selfDualTensorMap k.1 (1 : ℝ →L[ℝ] ℝ) w i) = fun i => ∑ j, conjImMatrix k.1 i j * w j :=
      funext fun i => selfDualTensorMap_one_apply _ _ _
    simp only [imaginaryQuaternionMulSpinor, deformationDomainTransition, orthogonalSumMk_fst, e1, imaginaryQuaternion_conjImMatrix_mul, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply]
    rw [← ContinuousLinearMap.mul_apply (P.quaternionMul _) (P.quaternionMul k.1), ← hP.quaternionMul_mul, mul_assoc, star_mul_self_of_norm_eq_one hk1,
      mul_one, hP.quaternionMul_mul, ContinuousLinearMap.mul_apply]
    congr 1
    have := congrArg (fun L => L u.fst) (hP.groupAction_commute_quaternionMul k.2.2 (imaginaryQuaternion fun i => w i))
    simpa using this.symm
  · simp [imaginaryQuaternionMulSpinor, deformationDomainTransition, orthogonalSumMk_zero]

theorem contractSelfDualToScalar_deformationDomainTransition (hK : ConjImMatrixKernelSign) (hk1 : ‖k.1‖ = 1) (w : SelfDualTensor ℝ) (u : DeformationDomainFiber r s V) :
    contractSelfDualToScalar (selfDualTensorMap k.1 1 w) (deformationDomainTransition P k u) = deformationDomainTransition P k (contractSelfDualToScalar w u) := by
  apply orthogonalSum_ext
  · simp [contractSelfDualToScalar, deformationDomainTransition]
  · apply orthogonalSum_ext
    · simp only [contractSelfDualToScalar, deformationDomainTransition, orthogonalSumMk_snd, orthogonalSumMk_fst, selfDualTensorMap_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
      rw [map_sum]; simp only [map_smul]
      exact sum_rotate_smul_rotate_of_orthogonal _ (sum_conjImMatrix_mul_conjImMatrix hK hk1) _ _
    · simp [contractSelfDualToScalar, deformationDomainTransition]

theorem smulScalarToSelfDual_deformationDomainTransition (w : SelfDualTensor ℝ) (u : DeformationDomainFiber r s V) :
    smulScalarToSelfDual (selfDualTensorMap k.1 1 w) (deformationDomainTransition P k u) = deformationDomainTransition P k (smulScalarToSelfDual w u) := by
  apply orthogonalSum_ext
  · simp [smulScalarToSelfDual, deformationDomainTransition]
  · apply orthogonalSum_ext
    · simp [smulScalarToSelfDual, deformationDomainTransition]
    · ext i
      simp [smulScalarToSelfDual, deformationDomainTransition, selfDualTensorMap_apply, Finset.sum_smul, smul_smul, map_smul]

theorem couplingScaleScalar_deformationDomainTransition (c : GaugeFactor r s → ℝ) (u : DeformationDomainFiber r s V) : couplingScaleScalar c (deformationDomainTransition P k u) = deformationDomainTransition P k (couplingScaleScalar c u) := by
  apply orthogonalSum_ext
  · simp [couplingScaleScalar, deformationDomainTransition]
  · apply orthogonalSum_ext
    · simp [couplingScaleScalar, deformationDomainTransition, couplingScale_adjointAction]
    · simp [couplingScaleScalar, deformationDomainTransition]

theorem matterProjection_deformationDomainTransition {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (u : DeformationDomainFiber r s V) :
    matterProjection π (deformationDomainTransition P k u) = deformationDomainTransition P k (matterProjection π u) := by
  apply orthogonalSum_ext
  · simp only [matterProjection, deformationDomainTransition, orthogonalSumMk_fst, QuaternionicRepresentation.positiveAction]
    rw [← ContinuousLinearMap.mul_apply π, ← mul_assoc, hπ.2.2.1, mul_assoc, hπ.2.2.2, ← mul_assoc]
    rfl
  · simp [matterProjection, deformationDomainTransition, orthogonalSumMk_zero]

theorem smul_deformationDomainTransition (c : ℝ) (u : DeformationDomainFiber r s V) : c • deformationDomainTransition P k u = deformationDomainTransition P k (c • u) := by
  apply orthogonalSum_ext
  · simp [deformationDomainTransition]
  · apply orthogonalSum_ext <;> simp [deformationDomainTransition]

theorem momentMapPairing_deformationDomainTransition (hT : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (u v : DeformationDomainFiber r s V) :
    momentMapPairing P (deformationDomainTransition P k u) (deformationDomainTransition P k v) = deformationDomainTransition P k (momentMapPairing P u v) := by
  apply orthogonalSum_ext
  · simp [momentMapPairing, deformationDomainTransition]
  · apply orthogonalSum_ext
    · simp [momentMapPairing, deformationDomainTransition]
    · simp only [momentMapPairing, deformationDomainTransition, orthogonalSumMk_snd, orthogonalSumMk_fst]
      exact (hT.norm_action_of_mem_unitary hP hk).2.2.2.2.2.2.2 1 u.fst v.fst

theorem infinitesimalActionPairing_deformationDomainTransition (hL : RepresentationBracketIdentities) (hP : P.IsQuaternionicUnitary) (hk2 : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s)) (u v : DeformationDomainFiber r s V) :
    infinitesimalActionPairing P (deformationDomainTransition P k u) (deformationDomainTransition P k v) = deformationDomainTransition P k (infinitesimalActionPairing P u v) := by
  apply orthogonalSum_ext
  · simp only [infinitesimalActionPairing, deformationDomainTransition, orthogonalSumMk_fst, orthogonalSumMk_snd, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply]
    have h1 := congrArg (fun L => L (P.groupAction k.2.2 v.fst)) ((hL r s V P hP).infinitesimalAction_commute_quaternionMul (InfinitesimalGaugeAlgebra.adjointAction k.2.2 u.snd.fst) k.1)
    have h2 := congrArg (fun L => L v.fst) (groupAction_mul_infinitesimalAction hP hk2 u.snd.fst)
    simp only [ContinuousLinearMap.mul_apply] at h1 h2
    rw [h1, ← h2]
  · simp [infinitesimalActionPairing, deformationDomainTransition, orthogonalSumMk_zero]

theorem deformationDomainTransition_circleFactorGeneratorElement (hk2 : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s)) (b : Fin s) : deformationDomainTransition P k (circleFactorGeneratorElement b) = circleFactorGeneratorElement b := by
  apply orthogonalSum_ext
  · simp [circleFactorGeneratorElement, deformationDomainTransition]
  · apply orthogonalSum_ext
    · simp [circleFactorGeneratorElement, deformationDomainTransition, adjointAction_basisVector_inr_of_mem_unitary hk2]
    · simp [circleFactorGeneratorElement, deformationDomainTransition]

end DeformationDomainOperators
end MonopoleEquations
