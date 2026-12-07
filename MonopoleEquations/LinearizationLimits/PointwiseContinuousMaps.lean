import MonopoleEquations.LinearizationLimits.PointwiseTermEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace DeformationDomainOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
def continuousBilinearMapOfMap (f : A → B → C) (h1 : ∀ a a' b, f (a + a') b = f a b + f a' b)
    (h2 : ∀ (c : ℝ) a b, f (c • a) b = c • f a b) (h3 : ∀ a b b', f a (b + b') = f a b + f a b')
    (h4 : ∀ (c : ℝ) a b, f a (c • b) = c • f a b) : A →L[ℝ] B →L[ℝ] C :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (B →ₗ[ℝ] C) ≃ₗ[ℝ] (B →L[ℝ] C)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ f h1 h2 h3 h4)
theorem bilinearMap_apply (f : A → B → C) (h1 h2 h3 h4) (a : A) (b : B) : continuousBilinearMapOfMap f h1 h2 h3 h4 a b = f a b := rfl
def continuousLinearMapOfMap (f : B → C) (h3 : ∀ b b', f (b + b') = f b + f b') (h4 : ∀ (c : ℝ) b, f (c • b) = c • f b) :
    B →L[ℝ] C := LinearMap.toContinuousLinearMap ⟨⟨f, h3⟩, h4⟩
theorem linearMap_apply (f : B → C) (h3 h4) (b : B) : continuousLinearMapOfMap f h3 h4 b = f b := rfl
end

theorem imaginaryQuaternion_pointwise_add (a b : Fin 3 → ℝ) : (imaginaryQuaternion fun i => a i + b i) = imaginaryQuaternion a + imaginaryQuaternion b := imaginaryQuaternion_map_add a b
theorem imaginaryQuaternion_pointwise_smul (c : ℝ) (a : Fin 3 → ℝ) : (imaginaryQuaternion fun i => c * a i) = c • imaginaryQuaternion a := imaginaryQuaternion_map_smul c a

variable (P : QuaternionicRepresentation r s V)
def selfDualQuaternionMultiplication : SelfDualTensor ℝ →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := continuousBilinearMapOfMap (imaginaryQuaternionMulSpinor P)
  (fun a a' b => by apply orthogonalSum_ext <;> simp [imaginaryQuaternionMulSpinor, imaginaryQuaternion_pointwise_add, orthogonalSumMk_zero])
  (fun c a b => by apply orthogonalSum_ext <;> simp [imaginaryQuaternionMulSpinor, imaginaryQuaternion_pointwise_smul, orthogonalSumMk_zero])
  (fun a b b' => by apply orthogonalSum_ext <;> simp [imaginaryQuaternionMulSpinor, orthogonalSumMk_zero])
  (fun c a b => by apply orthogonalSum_ext <;> simp [imaginaryQuaternionMulSpinor, orthogonalSumMk_zero])
def selfDualScalarAction : SelfDualTensor ℝ →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := continuousBilinearMapOfMap (contractSelfDualToScalar (V := V))
  (fun a a' b => by
    apply orthogonalSum_ext
    · simp [contractSelfDualToScalar]
    · apply orthogonalSum_ext <;> simp [contractSelfDualToScalar, add_smul, Finset.sum_add_distrib, orthogonalSumMk_zero])
  (fun c a b => by
    apply orthogonalSum_ext
    · simp [contractSelfDualToScalar]
    · apply orthogonalSum_ext <;> simp [contractSelfDualToScalar, smul_smul, Finset.smul_sum, orthogonalSumMk_zero])
  (fun a b b' => by
    apply orthogonalSum_ext
    · simp [contractSelfDualToScalar]
    · apply orthogonalSum_ext <;> simp [contractSelfDualToScalar, smul_add, Finset.sum_add_distrib, orthogonalSumMk_zero])
  (fun c a b => by
    apply orthogonalSum_ext
    · simp [contractSelfDualToScalar]
    · apply orthogonalSum_ext <;> simp [contractSelfDualToScalar, smul_smul, Finset.smul_sum, mul_comm, orthogonalSumMk_zero])
def selfDualGaugeComponentAction : SelfDualTensor ℝ →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := continuousBilinearMapOfMap (smulScalarToSelfDual (V := V))
  (fun a a' b => by
    apply orthogonalSum_ext
    · simp [smulScalarToSelfDual]
    · apply orthogonalSum_ext
      · simp [smulScalarToSelfDual]
      · ext i; simp [smulScalarToSelfDual, add_smul])
  (fun c a b => by
    apply orthogonalSum_ext
    · simp [smulScalarToSelfDual]
    · apply orthogonalSum_ext
      · simp [smulScalarToSelfDual]
      · ext i; simp [smulScalarToSelfDual, smul_smul])
  (fun a b b' => by
    apply orthogonalSum_ext
    · simp [smulScalarToSelfDual]
    · apply orthogonalSum_ext
      · simp [smulScalarToSelfDual]
      · ext i; simp [smulScalarToSelfDual, smul_add])
  (fun c a b => by
    apply orthogonalSum_ext
    · simp [smulScalarToSelfDual]
    · apply orthogonalSum_ext
      · simp [smulScalarToSelfDual]
      · ext i; simp [smulScalarToSelfDual, smul_smul, mul_comm])
def couplingScalingMap (c : GaugeFactor r s → ℝ) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := continuousLinearMapOfMap (couplingScaleScalar c)
  (fun a b => by
    apply orthogonalSum_ext
    · simp [couplingScaleScalar]
    · apply orthogonalSum_ext <;> simp [couplingScaleScalar, orthogonalSumMk_zero])
  (fun c' a => by
    apply orthogonalSum_ext
    · simp [couplingScaleScalar]
    · apply orthogonalSum_ext <;> simp [couplingScaleScalar, orthogonalSumMk_zero])
def blockMapCLM (π : V →L[ℝ] V) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := continuousLinearMapOfMap (matterProjection π)
  (fun a b => by apply orthogonalSum_ext <;> simp [matterProjection, orthogonalSumMk_zero])
  (fun c a => by apply orthogonalSum_ext <;> simp [matterProjection, orthogonalSumMk_zero])
def momentMapQuadraticCLM : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := continuousBilinearMapOfMap (momentMapPairing P)
  (fun a a' b => by
    apply orthogonalSum_ext
    · simp [momentMapPairing]
    · apply orthogonalSum_ext
      · simp [momentMapPairing]
      · ext i; simp [momentMapPairing, QuaternionicRepresentation.scaledMomentMap])
  (fun c a b => by
    apply orthogonalSum_ext
    · simp [momentMapPairing]
    · apply orthogonalSum_ext
      · simp [momentMapPairing]
      · ext i; simp [momentMapPairing, QuaternionicRepresentation.scaledMomentMap])
  (fun a b b' => by
    apply orthogonalSum_ext
    · simp [momentMapPairing]
    · apply orthogonalSum_ext
      · simp [momentMapPairing]
      · ext i; simp [momentMapPairing, QuaternionicRepresentation.scaledMomentMap])
  (fun c a b => by
    apply orthogonalSum_ext
    · simp [momentMapPairing]
    · apply orthogonalSum_ext
      · simp [momentMapPairing]
      · ext i; simp [momentMapPairing, QuaternionicRepresentation.scaledMomentMap])
def actionQuadraticCLM : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := continuousBilinearMapOfMap (infinitesimalActionPairing P)
  (fun a a' b => by apply orthogonalSum_ext <;> simp [infinitesimalActionPairing, orthogonalSumMk_zero])
  (fun c a b => by apply orthogonalSum_ext <;> simp [infinitesimalActionPairing, orthogonalSumMk_zero])
  (fun a b b' => by apply orthogonalSum_ext <;> simp [infinitesimalActionPairing, orthogonalSumMk_zero])
  (fun c a b => by apply orthogonalSum_ext <;> simp [infinitesimalActionPairing, orthogonalSumMk_zero])

end DeformationDomainOperators
end MonopoleEquations
