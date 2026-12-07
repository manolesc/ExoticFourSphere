import MonopoleEquations.LinearizationLimits.DeformationOperatorConnectionAdditivity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorAlgebra
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fiberConnection_hasParallelAnticommutingSymbol_isMetricOn (hG : GaugeConnectionIdentities) (hD : CodiffSelfDualIdentities) (hW : FirstOrderOperatorIdentities) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    HasParallelAnticommutingSymbol e U (P.domainFiberConnection e A) (P.targetFiberConnection e A) P.deformationSymbol P.adjointDeformationSymbol ∧
      (P.domainFiberConnection e A).IsMetricOn U ∧ (P.targetFiberConnection e A).IsMetricOn U := by
  have hMad := (hG.adjointConnection_isMetricOn_and_curvature he hA).1
  have hMT := hMad.cotangentTensor he
  have hMS := hMad.orthogonalSum (hMad.selfDualTensor he)
  have h0 := hD.selfDual_hasParallelAnticommutingSymbol e U (adjointConnection A)
  have h1 := hW.hasParallelAnticommutingSymbol_symm hMT hMS h0
  have h2 := hasParallelAnticommutingSymbol_neg h1
  have h3 := hW.hasParallelAnticommutingSymbol_orthogonalSum (hG.hasParallelAnticommutingSymbol e U A hP) h2
  exact ⟨h3, (hG.connections_isMetricOn hP he hA).2.1.orthogonalSum hMS, (hG.connections_isMetricOn hP he hA).2.2.orthogonalSum hMT⟩

theorem inner_deformationSymbol_eq (hG : GaugeConnectionIdentities) (hD : CodiffSelfDualIdentities) (hW : FirstOrderOperatorIdentities) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    (i : Fin 4) (v : DeformationDomainFiber r s V) (w : DeformationTargetFiber r s V) : ⟪P.deformationSymbol i v, w⟫ = ⟪v, P.adjointDeformationSymbol i w⟫ :=
  (fiberConnection_hasParallelAnticommutingSymbol_isMetricOn hG hD hW P hP (A := 0) (Frame.isSmoothOn_flat isOpen_empty) contDiffOn_empty).1.inner_apply_eq_inner_adjoint i v w

section
variable {W₁ W₂ W₁' W₂' : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']
  [NormedAddCommGroup W₂'] [InnerProductSpace ℝ W₂']

theorem orthogonalSumProd_add {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f f' : A →L[ℝ] W₁)
    (g g' : A →L[ℝ] W₂) : orthogonalSumProd (f + f') (g + g') = orthogonalSumProd f g + orthogonalSumProd f' g' := by
  ext a : 1; apply WithLp.ofLp_injective; rfl
theorem orthogonalSumProd_smul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : ℝ) (f : A →L[ℝ] W₁)
    (g : A →L[ℝ] W₂) : orthogonalSumProd (c • f) (c • g) = c • orthogonalSumProd f g := by
  ext a : 1; apply WithLp.ofLp_injective; rfl
theorem selfDualTensorMap_one_add (κ κ' : W₁ →L[ℝ] W₂) : selfDualTensorMap 1 (κ + κ') = selfDualTensorMap 1 κ + selfDualTensorMap 1 κ' := by
  ext y a; simp [selfDualTensorMap_one_apply_apply]
theorem selfDualTensorMap_one_smul (c : ℝ) (κ : W₁ →L[ℝ] W₂) : selfDualTensorMap 1 (c • κ) = c • selfDualTensorMap 1 κ := by
  ext y a; simp [selfDualTensorMap_one_apply_apply]
theorem cotangentTensorMap_one_add (κ κ' : W₁ →L[ℝ] W₂) : pullbackTensorMap 1 (κ + κ') = pullbackTensorMap 1 κ + pullbackTensorMap 1 κ' := by
  ext y a
  rw [ContinuousLinearMap.add_apply, PiLp.add_apply, cotangentTensorMap_one_apply, cotangentTensorMap_one_apply, cotangentTensorMap_one_apply]
  rfl
theorem cotangentTensorMap_one_smul (c : ℝ) (κ : W₁ →L[ℝ] W₂) : pullbackTensorMap 1 (c • κ) = c • pullbackTensorMap 1 κ := by
  ext y a
  rw [ContinuousLinearMap.smul_apply, PiLp.smul_apply, cotangentTensorMap_one_apply, cotangentTensorMap_one_apply]
  rfl
end

theorem infinitesimalActionDomain_add (P : QuaternionicRepresentation r s V) (ξ η : InfinitesimalGaugeAlgebra r s) : P.infinitesimalActionDomain (ξ + η) = P.infinitesimalActionDomain ξ + P.infinitesimalActionDomain η := by
  simp only [QuaternionicRepresentation.infinitesimalActionDomain, map_add, ContinuousLinearMap.add_comp, selfDualTensorMap_one_add, orthogonalSumProd_add]
theorem infinitesimalActionDomain_smul (P : QuaternionicRepresentation r s V) (c : ℝ) (ξ : InfinitesimalGaugeAlgebra r s) : P.infinitesimalActionDomain (c • ξ) = c • P.infinitesimalActionDomain ξ := by
  simp only [QuaternionicRepresentation.infinitesimalActionDomain, map_smul, ContinuousLinearMap.smul_comp, selfDualTensorMap_one_smul, orthogonalSumProd_smul]
theorem infinitesimalActionTarget_add (P : QuaternionicRepresentation r s V) (ξ η : InfinitesimalGaugeAlgebra r s) : P.infinitesimalActionTarget (ξ + η) = P.infinitesimalActionTarget ξ + P.infinitesimalActionTarget η := by
  simp only [QuaternionicRepresentation.infinitesimalActionTarget, map_add, ContinuousLinearMap.add_comp, cotangentTensorMap_one_add, orthogonalSumProd_add]
theorem infinitesimalActionTarget_smul (P : QuaternionicRepresentation r s V) (c : ℝ) (ξ : InfinitesimalGaugeAlgebra r s) : P.infinitesimalActionTarget (c • ξ) = c • P.infinitesimalActionTarget ξ := by
  simp only [QuaternionicRepresentation.infinitesimalActionTarget, map_smul, ContinuousLinearMap.smul_comp, cotangentTensorMap_one_smul, orthogonalSumProd_smul]

def infinitesimalActionDomainLinearMap (P : QuaternionicRepresentation r s V) : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) where
  toFun := P.infinitesimalActionDomain
  map_add' := infinitesimalActionDomain_add P
  map_smul' c ξ := by rw [RingHom.id_apply]; exact infinitesimalActionDomain_smul P c ξ
def infinitesimalActionTargetLinearMap (P : QuaternionicRepresentation r s V) : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] (DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V) where
  toFun := P.infinitesimalActionTarget
  map_add' := infinitesimalActionTarget_add P
  map_smul' c ξ := by rw [RingHom.id_apply]; exact infinitesimalActionTarget_smul P c ξ

theorem eq_sum_smul_basisVector (ξ : InfinitesimalGaugeAlgebra r s) : ξ = ∑ α, ξ α • InfinitesimalGaugeAlgebra.basisVector α := by
  ext β; simp [InfinitesimalGaugeAlgebra.basisVector, PiLp.single_apply, Pi.single_apply, -Fintype.sum_sum_type]

def gaugeAlgebraContinuousLinearMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] F) : InfinitesimalGaugeAlgebra r s →L[ℝ] F :=
  ∑ α : GaugeAlgebraBasisIndex r s, (EuclideanSpace.proj α : InfinitesimalGaugeAlgebra r s →L[ℝ] ℝ).smulRight (f (InfinitesimalGaugeAlgebra.basisVector α))

theorem gaugeAlgebraContinuousLinearMap_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] F)
    (ξ : InfinitesimalGaugeAlgebra r s) : gaugeAlgebraContinuousLinearMap f ξ = f ξ := by
  conv_rhs => rw [eq_sum_smul_basisVector ξ]
  rw [map_sum]
  simp [gaugeAlgebraContinuousLinearMap, map_smul]

theorem exists_continuousLinearMap_action_perturbation (P : QuaternionicRepresentation r s V) :
    ∃ (Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) (Lm : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V)
      (Cp : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V) (Cm : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V),
      (∀ ξ, Lp ξ = P.infinitesimalActionDomain ξ ∧ Lm ξ = P.infinitesimalActionTarget ξ) ∧ ∀ α, Cp α = P.deformationOperatorPerturbation α ∧ Cm α = P.adjointOperatorPerturbation α := by
  have hp : ∀ ξ, gaugeAlgebraContinuousLinearMap (infinitesimalActionDomainLinearMap P) ξ = P.infinitesimalActionDomain ξ := fun ξ => gaugeAlgebraContinuousLinearMap_apply _ ξ
  have hm : ∀ ξ, gaugeAlgebraContinuousLinearMap (infinitesimalActionTargetLinearMap P) ξ = P.infinitesimalActionTarget ξ := fun ξ => gaugeAlgebraContinuousLinearMap_apply _ ξ
  refine ⟨gaugeAlgebraContinuousLinearMap (infinitesimalActionDomainLinearMap P), gaugeAlgebraContinuousLinearMap (infinitesimalActionTargetLinearMap P),
    ∑ i, ContinuousLinearMap.compL ℝ _ _ _ (P.deformationSymbol i) ∘L gaugeAlgebraContinuousLinearMap (infinitesimalActionDomainLinearMap P) ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i,
    -∑ i, ContinuousLinearMap.compL ℝ _ _ _ (P.adjointDeformationSymbol i) ∘L gaugeAlgebraContinuousLinearMap (infinitesimalActionTargetLinearMap P) ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i,
    fun ξ => ⟨hp ξ, hm ξ⟩, fun α => ⟨?_, ?_⟩⟩
  · simp [QuaternionicRepresentation.deformationOperatorPerturbation, hp]
  · simp [QuaternionicRepresentation.adjointOperatorPerturbation, hm]

theorem inner_selfDualTensorMap_bracket_eq_neg (ξ : InfinitesimalGaugeAlgebra r s) (hs : ∀ a b : InfinitesimalGaugeAlgebra r s, ⟪InfinitesimalGaugeAlgebra.bracket ξ a, b⟫ = -⟪a, InfinitesimalGaugeAlgebra.bracket ξ b⟫)
    (y z : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ⟪selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket ξ) y, z⟫ = -⟪y, selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket ξ) z⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [selfDualTensorMap_one_apply_apply, selfDualTensorMap_one_apply_apply, hs]

theorem inner_sumSelfDualTensorMap_bracket_eq_neg (ξ : InfinitesimalGaugeAlgebra r s) (hs : ∀ a b : InfinitesimalGaugeAlgebra r s, ⟪InfinitesimalGaugeAlgebra.bracket ξ a, b⟫ = -⟪a, InfinitesimalGaugeAlgebra.bracket ξ b⟫)
    (b c : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) : ⟪sumSelfDualTensorMap (InfinitesimalGaugeAlgebra.bracket ξ) b, c⟫ = -⟪b, sumSelfDualTensorMap (InfinitesimalGaugeAlgebra.bracket ξ) c⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪InfinitesimalGaugeAlgebra.bracket ξ b.ofLp.1, c.ofLp.1⟫ + ⟪selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket ξ) b.ofLp.2, c.ofLp.2⟫ =
    -(⟪b.ofLp.1, InfinitesimalGaugeAlgebra.bracket ξ c.ofLp.1⟫ + ⟪b.ofLp.2, selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket ξ) c.ofLp.2⟫)
  rw [hs, inner_selfDualTensorMap_bracket_eq_neg ξ hs, neg_add]

theorem inner_infinitesimalActionDomain_eq_neg (P : QuaternionicRepresentation r s V) (hL : P.BracketIdentities) (ξ : InfinitesimalGaugeAlgebra r s) (u v : DeformationDomainFiber r s V) :
    ⟪P.infinitesimalActionDomain ξ u, v⟫ = -⟪u, P.infinitesimalActionDomain ξ v⟫ := by
  have h2 := inner_sumSelfDualTensorMap_bracket_eq_neg ξ (fun a b => hL.inner_bracket_eq_neg_inner_bracket ξ a b) u.snd v.snd
  simp only [sumSelfDualTensorMap] at h2
  simp [QuaternionicRepresentation.infinitesimalActionDomain, orthogonalSumProd, WithLp.prod_inner_apply, hL.inner_infinitesimalAction_eq_neg] at h2 ⊢
  rw [h2]; abel

theorem infinitesimalActionDomain_adjointDeformationSymbol (P : QuaternionicRepresentation r s V) (hL : P.BracketIdentities) (ξ : InfinitesimalGaugeAlgebra r s) (i : Fin 4) (χ : DeformationTargetFiber r s V) :
    P.infinitesimalActionDomain ξ (P.adjointDeformationSymbol i χ) = P.adjointDeformationSymbol i (P.infinitesimalActionTarget ξ χ) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · have := congrArg (fun T => T χ.fst) (hL.infinitesimalAction_commute_quaternionMul ξ (quaternionBasis i))
    simpa [QuaternionicRepresentation.infinitesimalActionDomain, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.infinitesimalActionTarget, QuaternionicRepresentation.adjointSymbol] using this
  · have := codiffSelfDualSymbol_cotangentTensorMap (InfinitesimalGaugeAlgebra.bracket ξ) i χ.snd
    simp only [sumSelfDualTensorMap] at this
    simp [QuaternionicRepresentation.infinitesimalActionDomain, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.infinitesimalActionTarget, orthogonalSumProd, this]
    rfl

theorem inner_deformationOperatorPerturbation_eq (hG : GaugeConnectionIdentities) (hD : CodiffSelfDualIdentities) (hW : FirstOrderOperatorIdentities) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    (hL : P.BracketIdentities) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (u : DeformationDomainFiber r s V) (χ : DeformationTargetFiber r s V) :
    ⟪P.deformationOperatorPerturbation α u, χ⟫ = ⟪u, P.adjointOperatorPerturbation α χ⟫ := by
  rw [QuaternionicRepresentation.deformationOperatorPerturbation, QuaternionicRepresentation.adjointOperatorPerturbation, ContinuousLinearMap.sum_apply, sum_inner, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sum_apply, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [inner_deformationSymbol_eq hG hD hW P hP, inner_infinitesimalActionDomain_eq_neg P hL, infinitesimalActionDomain_adjointDeformationSymbol P hL]

end DeformationOperatorAlgebra
end MonopoleEquations
