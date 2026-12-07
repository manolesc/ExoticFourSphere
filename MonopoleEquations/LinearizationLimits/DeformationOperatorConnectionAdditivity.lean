import MonopoleEquations.LinearizationLimits.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorAlgebra
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem deformationOperator_eq_firstOrderOperator (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace)
    (hu : DifferentiableAt ℝ u x) : P.unperturbedDeformationOperator e A u x = covariantFirstOrderOperator e (P.domainFiberConnection e A) P.deformationSymbol u x := by
  have h1 : ∀ i, e.directionalDeriv i (fun y => (u y).fst) x = (e.directionalDeriv i u x).fst := fun i => Frame.directionalDeriv_continuousLinearMap (orthogonalSumFst _ _) hu i
  have h2 : ∀ i, e.directionalDeriv i (fun y => (u y).snd) x = (e.directionalDeriv i u x).snd := fun i => Frame.directionalDeriv_continuousLinearMap (orthogonalSumSnd _ _) hu i
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.domainFiberConnection, QuaternionicRepresentation.deformationSymbol, Connection.orthogonalSum, h1, Prod.fst_sum]
  · simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.codiffSelfDualAdjoint, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.domainFiberConnection, QuaternionicRepresentation.deformationSymbol, Connection.orthogonalSum, h2, Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel

theorem adjointChiralCodiffOperator_eq_neg_firstOrderOperator (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace)
    (hu : DifferentiableAt ℝ u x) : P.adjointChiralCodiffOperator e A u x = -covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol u x := by
  have h1 : ∀ i, e.directionalDeriv i (fun y => (u y).fst) x = (e.directionalDeriv i u x).fst := fun i => Frame.directionalDeriv_continuousLinearMap (orthogonalSumFst _ _) hu i
  have h2 : ∀ i, e.directionalDeriv i (fun y => (u y).snd) x = (e.directionalDeriv i u x).snd := fun i => Frame.directionalDeriv_continuousLinearMap (orthogonalSumSnd _ _) hu i
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.targetFiberConnection, QuaternionicRepresentation.adjointDeformationSymbol, Connection.orthogonalSum, h1, Prod.fst_sum]
  · simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.targetFiberConnection, QuaternionicRepresentation.adjointDeformationSymbol, Connection.orthogonalSum, h2, Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel

theorem adjointConnection_add (A α : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    adjointConnection (A + α) x i = adjointConnection A x i + InfinitesimalGaugeAlgebra.bracket (α x i) := by
  simp [adjointConnection, map_add]

theorem adjointConnection_orthogonalSum_selfDualTensor_add (e : Frame) (A α : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) (b : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) :
    ((adjointConnection (A + α)).orthogonalSum ((adjointConnection (A + α)).selfDualTensor e)) x i b =
      ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)) x i b + sumSelfDualTensorMap (InfinitesimalGaugeAlgebra.bracket (α x i)) b := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [Connection.orthogonalSum, adjointConnection_add, sumSelfDualTensorMap, orthogonalSumProd]
  · ext a
    simp [Connection.orthogonalSum, adjointConnection_add, sumSelfDualTensorMap, orthogonalSumProd, QuaternionicConnectionTensor.imaginaryTensor_apply, Connection.selfDualTensor, selfDualTensorMap_one_apply]
    abel

theorem adjointConnection_cotangentTensor_add (e : Frame) (A α : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    (adjointConnection (A + α)).cotangentTensor e x i w = (adjointConnection A).cotangentTensor e x i w + pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (α x i)) w := by
  ext j
  simp [Connection.cotangentTensor_apply, adjointConnection_add]
  abel

theorem domainFiberConnection_add (P : QuaternionicRepresentation r s V) (e : Frame) (A α : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    P.domainFiberConnection e (A + α) x i = P.domainFiberConnection e A x i + P.infinitesimalActionDomain (α x i) := by
  ext w : 1
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [QuaternionicRepresentation.domainFiberConnection, Connection.orthogonalSum, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.infinitesimalActionDomain, orthogonalSumProd, map_add, add_assoc]
  · apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · simp [QuaternionicRepresentation.domainFiberConnection, Connection.orthogonalSum, QuaternionicRepresentation.infinitesimalActionDomain, orthogonalSumProd, adjointConnection_add]
    · ext a
      simp [QuaternionicRepresentation.domainFiberConnection, Connection.orthogonalSum, QuaternionicRepresentation.infinitesimalActionDomain, orthogonalSumProd, adjointConnection_add, QuaternionicConnectionTensor.imaginaryTensor_apply, Connection.selfDualTensor,
        selfDualTensorMap_one_apply]
      abel

theorem targetFiberConnection_add (P : QuaternionicRepresentation r s V) (e : Frame) (A α : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    P.targetFiberConnection e (A + α) x i = P.targetFiberConnection e A x i + P.infinitesimalActionTarget (α x i) := by
  ext w : 1
  have := adjointConnection_cotangentTensor_add e A α x i w.snd
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [QuaternionicRepresentation.targetFiberConnection, Connection.orthogonalSum, QuaternionicRepresentation.negativeSpinorConnection, QuaternionicRepresentation.infinitesimalActionTarget, orthogonalSumProd, map_add, add_assoc]
  · simpa [QuaternionicRepresentation.targetFiberConnection, QuaternionicRepresentation.infinitesimalActionTarget, Connection.orthogonalSum, orthogonalSumProd] using this

theorem deformationOperatorPerturbation_fst (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationDomainFiber r s V) :
    (P.deformationOperatorPerturbation α w).fst = ∑ i, P.symbol i (P.infinitesimalAction (α i) w.fst) := by
  simp [QuaternionicRepresentation.deformationOperatorPerturbation, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.infinitesimalActionDomain, fst_sum]

theorem deformationOperatorPerturbation_snd (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationDomainFiber r s V) :
    (P.deformationOperatorPerturbation α w).snd = -∑ i, codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s) i (sumSelfDualTensorMap (InfinitesimalGaugeAlgebra.bracket (α i)) w.snd) := by
  simp [QuaternionicRepresentation.deformationOperatorPerturbation, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.infinitesimalActionDomain, snd_sum, sumSelfDualTensorMap, Finset.sum_neg_distrib]

theorem adjointOperatorPerturbation_fst (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationTargetFiber r s V) :
    (P.adjointOperatorPerturbation α w).fst = -∑ i, P.adjointSymbol i (P.infinitesimalAction (α i) w.fst) := by
  simp [QuaternionicRepresentation.adjointOperatorPerturbation, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.infinitesimalActionTarget, fst_sum]

theorem adjointOperatorPerturbation_snd (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationTargetFiber r s V) :
    (P.adjointOperatorPerturbation α w).snd = ∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (α i)) w.snd) := by
  simp [QuaternionicRepresentation.adjointOperatorPerturbation, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.infinitesimalActionTarget, snd_sum, Finset.sum_neg_distrib]

theorem deformationOperator_add (P : QuaternionicRepresentation r s V) (e : Frame) (A α : GaugePotential r s) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace) :
    P.unperturbedDeformationOperator e (A + α) u x = P.unperturbedDeformationOperator e A u x + P.deformationOperatorPerturbation (α x) (u x) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, map_add, Finset.sum_add_distrib, deformationOperatorPerturbation_fst]
    abel
  · simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.codiffSelfDualAdjoint, covariantFirstOrderOperator, covariantDerivAlong, adjointConnection_orthogonalSum_selfDualTensor_add, map_add, Finset.sum_add_distrib, deformationOperatorPerturbation_snd]
    abel

theorem adjointChiralCodiffOperator_add (P : QuaternionicRepresentation r s V) (e : Frame) (A α : GaugePotential r s) (u : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator e (A + α) u x = P.adjointChiralCodiffOperator e A u x + P.adjointOperatorPerturbation (α x) (u x) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, map_add, Finset.sum_add_distrib, adjointOperatorPerturbation_fst]
    abel
  · simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, adjointConnection_cotangentTensor_add, map_add, Finset.sum_add_distrib, adjointOperatorPerturbation_snd]
    abel

end DeformationOperatorAlgebra
end MonopoleEquations
