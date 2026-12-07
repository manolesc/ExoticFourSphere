import MonopoleEquations.BubblingCompactness.ConnectionSpinPartDecomposition
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ConnectionSpinGaugeSplitting
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem infinitesimalActionDomain_bracket (h : P.IsQuaternionicUnitary) (ξ η : InfinitesimalGaugeAlgebra r s) :
    P.infinitesimalActionDomain (InfinitesimalGaugeAlgebra.bracket ξ η) = P.infinitesimalActionDomain ξ * P.infinitesimalActionDomain η - P.infinitesimalActionDomain η * P.infinitesimalActionDomain ξ := by
  refine ContinuousLinearMap.ext fun u => orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · simp [QuaternionicRepresentation.infinitesimalActionDomain, h.infinitesimalAction_bracket]
  · simp [QuaternionicRepresentation.infinitesimalActionDomain, InfinitesimalGaugeAlgebra.bracket_bracket]
  · refine piLp_ext fun a => ?_
    simp [QuaternionicRepresentation.infinitesimalActionDomain, InfinitesimalGaugeAlgebra.bracket_bracket, selfDualTensorMap_one_apply]

theorem infinitesimalActionTarget_bracket (h : P.IsQuaternionicUnitary) (ξ η : InfinitesimalGaugeAlgebra r s) :
    P.infinitesimalActionTarget (InfinitesimalGaugeAlgebra.bracket ξ η) = P.infinitesimalActionTarget ξ * P.infinitesimalActionTarget η - P.infinitesimalActionTarget η * P.infinitesimalActionTarget ξ := by
  refine ContinuousLinearMap.ext fun u => orthogonalSum_ext ?_ ?_
  · simp [QuaternionicRepresentation.infinitesimalActionTarget, h.infinitesimalAction_bracket]
  · refine piLp_ext fun a => ?_
    simp [QuaternionicRepresentation.infinitesimalActionTarget, InfinitesimalGaugeAlgebra.bracket_bracket, cotangentTensorMap_one_apply]

theorem inner_orthogonalSum_eq_add {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (u w : OrthogonalSum W W') :
    ⟪u, w⟫ = ⟪orthogonalSumFst W W' u, orthogonalSumFst W W' w⟫ + ⟪orthogonalSumSnd W W' u, orthogonalSumSnd W W' w⟫ := WithLp.prod_inner_apply u w

theorem inner_piLp_eq_sum {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type} [Fintype ι]
    (u w : PiLp 2 (fun _ : ι => W)) : ⟪u, w⟫ = ∑ i, ⟪u i, w i⟫ := PiLp.inner_apply u w

theorem inner_infinitesimalActionDomain_left (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (u w : DeformationDomainFiber r s V) :
    ⟪P.infinitesimalActionDomain ξ u, w⟫ = -⟪u, P.infinitesimalActionDomain ξ w⟫ := by
  rw [inner_orthogonalSum_eq_add, inner_orthogonalSum_eq_add, inner_orthogonalSum_eq_add u, inner_orthogonalSum_eq_add (orthogonalSumSnd _ _ u),
    inner_piLp_eq_sum (W := InfinitesimalGaugeAlgebra r s) (ι := Fin 3), inner_piLp_eq_sum (W := InfinitesimalGaugeAlgebra r s) (ι := Fin 3)]
  have e1 : ∀ v, orthogonalSumFst _ _ (P.infinitesimalActionDomain ξ v) = P.infinitesimalAction ξ (orthogonalSumFst _ _ v) := fun _ => rfl
  have e2 : ∀ v, orthogonalSumFst _ _ (orthogonalSumSnd _ _ (P.infinitesimalActionDomain ξ v)) = InfinitesimalGaugeAlgebra.bracket ξ (orthogonalSumFst _ _ (orthogonalSumSnd _ _ v)) := fun _ => rfl
  have e3 : ∀ v a, orthogonalSumSnd _ _ (orthogonalSumSnd _ _ (P.infinitesimalActionDomain ξ v)) a = InfinitesimalGaugeAlgebra.bracket ξ (orthogonalSumSnd _ _ (orthogonalSumSnd _ _ v) a) :=
    fun v a => selfDualTensorMap_one_apply _ _ a
  simp only [e1, e2, e3, h.inner_infinitesimalAction_eq_neg, InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, Finset.sum_neg_distrib]
  ring

theorem inner_infinitesimalActionTarget_left (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (u w : DeformationTargetFiber r s V) :
    ⟪P.infinitesimalActionTarget ξ u, w⟫ = -⟪u, P.infinitesimalActionTarget ξ w⟫ := by
  rw [inner_orthogonalSum_eq_add, inner_orthogonalSum_eq_add, inner_piLp_eq_sum (W := InfinitesimalGaugeAlgebra r s) (ι := Fin 4), inner_piLp_eq_sum (W := InfinitesimalGaugeAlgebra r s) (ι := Fin 4)]
  have e1 : ∀ v, orthogonalSumFst _ _ (P.infinitesimalActionTarget ξ v) = P.infinitesimalAction ξ (orthogonalSumFst _ _ v) := fun _ => rfl
  have e3 : ∀ v j, orthogonalSumSnd _ _ (P.infinitesimalActionTarget ξ v) j = InfinitesimalGaugeAlgebra.bracket ξ (orthogonalSumSnd _ _ v j) :=
    fun v j => cotangentTensorMap_one_apply _ _ j
  simp only [e1, e3, h.inner_infinitesimalAction_eq_neg, InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, Finset.sum_neg_distrib]
  ring

theorem infinitesimalActionTarget_deformationSymbol_comm (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (j : Fin 4) (v : DeformationDomainFiber r s V) :
    P.infinitesimalActionTarget ξ (P.deformationSymbol j v) = P.deformationSymbol j (P.infinitesimalActionDomain ξ v) := by
  refine orthogonalSum_ext ?_ ?_
  · simp [QuaternionicRepresentation.infinitesimalActionTarget, QuaternionicRepresentation.infinitesimalActionDomain, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.symbol, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h]
  · refine piLp_ext fun k => ?_
    by_cases hjk : j = k
    · subst hjk; simp [QuaternionicRepresentation.infinitesimalActionTarget, QuaternionicRepresentation.infinitesimalActionDomain, QuaternionicRepresentation.deformationSymbol, codiffSelfDualSymbolAdjoint, cotangentTensorMap_one_apply, selfDualTensorMap_one_apply, map_sum, map_smul]
    · simp [QuaternionicRepresentation.infinitesimalActionTarget, QuaternionicRepresentation.infinitesimalActionDomain, QuaternionicRepresentation.deformationSymbol, codiffSelfDualSymbolAdjoint, cotangentTensorMap_one_apply, selfDualTensorMap_one_apply, map_sum, map_smul, hjk]

theorem infinitesimalActionDomain_adjointDeformationSymbol_comm (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (j : Fin 4) (v : DeformationTargetFiber r s V) :
    P.infinitesimalActionDomain ξ (P.adjointDeformationSymbol j v) = P.adjointDeformationSymbol j (P.infinitesimalActionTarget ξ v) := by
  refine orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · simp [QuaternionicRepresentation.infinitesimalActionTarget, QuaternionicRepresentation.infinitesimalActionDomain, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.adjointSymbol, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h]
  · simp [QuaternionicRepresentation.infinitesimalActionTarget, QuaternionicRepresentation.infinitesimalActionDomain, QuaternionicRepresentation.adjointDeformationSymbol, codiffSelfDualSymbol, cotangentTensorMap_one_apply]
  · refine piLp_ext fun a => ?_
    simp [QuaternionicRepresentation.infinitesimalActionTarget, QuaternionicRepresentation.infinitesimalActionDomain, QuaternionicRepresentation.adjointDeformationSymbol, codiffSelfDualSymbol, cotangentTensorMap_one_apply, selfDualTensorMap_one_apply, map_sum, map_smul]

theorem infinitesimalActionDomain_domainSpinPart_comm (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (p : ℍ) (v : DeformationDomainFiber r s V) :
    P.infinitesimalActionDomain ξ (domainSpinPart P p v) = domainSpinPart P p (P.infinitesimalActionDomain ξ v) := by
  refine orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · simp [QuaternionicRepresentation.infinitesimalActionDomain, domainSpinPart, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h]
  · simp [QuaternionicRepresentation.infinitesimalActionDomain, domainSpinPart]
  · refine piLp_ext fun a => ?_
    simp [QuaternionicRepresentation.infinitesimalActionDomain, domainSpinPart, selfDualSpinPart_apply, selfDualTensorMap_one_apply, map_sum, map_smul]

theorem infinitesimalActionTarget_targetSpinCoeff_comm (h : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) (c : Fin 4 × Fin 4) (v : DeformationTargetFiber r s V) :
    P.infinitesimalActionTarget ξ (targetSpinCoeff P c v) = targetSpinCoeff P c (P.infinitesimalActionTarget ξ v) := by
  refine orthogonalSum_ext ?_ ?_
  · simp [QuaternionicRepresentation.infinitesimalActionTarget, targetSpinCoeff, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h]
  · refine piLp_ext fun k => ?_
    by_cases hk : k = c.1 <;> simp [QuaternionicRepresentation.infinitesimalActionTarget, targetSpinCoeff, cotangentConnectionCoeff_apply, cotangentTensorMap_one_apply, hk]

end MonopoleEquations.ConnectionSpinGaugeSplitting
