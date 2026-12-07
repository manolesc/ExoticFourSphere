import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorFirstOrderForm
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorSymbol

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (y : SelfDualTensor W) :
    selfDualTensorMap 1 κ y = WithLp.toLp 2 fun a => κ (y a) := by
  ext a
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply, conjImMatrix_one, ite_smul]

theorem deformationOperatorPerturbation_fst (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationDomainFiber r s V) :
    (P.deformationOperatorPerturbation α w).fst = ∑ i, P.symbol i (P.infinitesimalAction (α i) w.fst) := by
  simp [QuaternionicRepresentation.deformationOperatorPerturbation, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.infinitesimalActionDomain, OperatorCoefficientsAlongPath.orthogonalSum_fst_sum]

theorem deformationOperatorPerturbation_snd (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationDomainFiber r s V) :
    (P.deformationOperatorPerturbation α w).snd = -∑ i, codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s) i (orthogonalSumMk (InfinitesimalGaugeAlgebra.bracket (α i) w.snd.fst) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (α i)) w.snd.snd)) := by
  simp [QuaternionicRepresentation.deformationOperatorPerturbation, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.infinitesimalActionDomain, OperatorCoefficientsAlongPath.orthogonalSum_snd_sum, orthogonalSumMk, orthogonalSumProd]

theorem adjointSelfDualConnection_add (e : Frame) (A α : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) (b : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) :
    adjointSelfDualConnection e (fun y => A y + α y) x i b = adjointSelfDualConnection e A x i b + orthogonalSumMk (InfinitesimalGaugeAlgebra.bracket (α x i) b.fst) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (α x i)) b.snd) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [adjointSelfDualConnection, Connection.orthogonalSum, adjointConnection, orthogonalSumMk, orthogonalSumProd]
  · ext a
    simp [adjointSelfDualConnection, Connection.orthogonalSum, adjointConnection, orthogonalSumMk, orthogonalSumProd, QuaternionicConnectionTensor.imaginaryTensor_apply, Connection.selfDualTensor, selfDualTensorMap_one_apply]
    abel

theorem codiffSelfDualAdjoint_eq_neg (e : Frame) (A : GaugePotential r s) (b : RealFourSpace → OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) :
    QuaternionicRepresentation.codiffSelfDualAdjoint e A b = -covariantFirstOrderOperator e (adjointSelfDualConnection e A) (codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s)) b := rfl

theorem deformationOperator_add_potential (P : QuaternionicRepresentation r s V) (e : Frame) (A α : GaugePotential r s) (w : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace) :
    P.unperturbedDeformationOperator e (fun y => A y + α y) w x = P.unperturbedDeformationOperator e A w x + P.deformationOperatorPerturbation (α x) (w x) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · have := deformationOperatorPerturbation_fst P (α x) (w x)
    rw [WithLp.ofLp_add, Prod.fst_add]
    change WithLp.fst _ = WithLp.fst _ + WithLp.fst _
    rw [this]
    simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, Finset.sum_add_distrib]
    abel
  · have := deformationOperatorPerturbation_snd P (α x) (w x)
    rw [WithLp.ofLp_add, Prod.snd_add]
    change WithLp.snd _ = WithLp.snd _ + WithLp.snd _
    rw [this]
    show QuaternionicRepresentation.codiffSelfDualAdjoint e (fun y => A y + α y) (fun y => (w y).snd) x =
      QuaternionicRepresentation.codiffSelfDualAdjoint e A (fun y => (w y).snd) x + _
    rw [codiffSelfDualAdjoint_eq_neg, codiffSelfDualAdjoint_eq_neg]
    simp only [Pi.neg_apply, covariantFirstOrderOperator, covariantDerivAlong, adjointSelfDualConnection_add, map_add, Finset.sum_add_distrib]
    abel

theorem adjointOperatorPerturbation_fst (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationTargetFiber r s V) :
    (P.adjointOperatorPerturbation α w).fst = -∑ i, P.adjointSymbol i (P.infinitesimalAction (α i) w.fst) := by
  simp [QuaternionicRepresentation.adjointOperatorPerturbation, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.infinitesimalActionTarget, OperatorCoefficientsAlongPath.orthogonalSum_fst_sum]

theorem adjointOperatorPerturbation_snd (P : QuaternionicRepresentation r s V) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationTargetFiber r s V) :
    (P.adjointOperatorPerturbation α w).snd = ∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (α i)) w.snd) := by
  simp [QuaternionicRepresentation.adjointOperatorPerturbation, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.infinitesimalActionTarget, OperatorCoefficientsAlongPath.orthogonalSum_snd_sum]

theorem cotangentTensor_adjointConnection_add (e : Frame) (A α : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) (b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    (adjointConnection fun y => A y + α y).cotangentTensor e x i b = (adjointConnection A).cotangentTensor e x i b + pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (α x i)) b := by
  ext j
  simp [Connection.cotangentTensor, adjointConnection, cotangentTensorMap_one_apply]
  abel

theorem adjointChiralCodiffOperator_add_potential (P : QuaternionicRepresentation r s V) (e : Frame) (A α : GaugePotential r s) (w : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator e (fun y => A y + α y) w x = P.adjointChiralCodiffOperator e A w x + P.adjointOperatorPerturbation (α x) (w x) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · have := adjointOperatorPerturbation_fst P (α x) (w x)
    rw [WithLp.ofLp_add, Prod.fst_add]
    change WithLp.fst _ = WithLp.fst _ + WithLp.fst _
    rw [this]
    simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, Finset.sum_add_distrib]
    abel
  · have := adjointOperatorPerturbation_snd P (α x) (w x)
    rw [WithLp.ofLp_add, Prod.snd_add]
    change WithLp.snd _ = WithLp.snd _ + WithLp.snd _
    rw [this]
    show codiffSelfDualOperator e (adjointConnection fun y => A y + α y) (fun y => (w y).snd) x =
      codiffSelfDualOperator e (adjointConnection A) (fun y => (w y).snd) x + _
    simp only [codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, cotangentTensor_adjointConnection_add, map_add, Finset.sum_add_distrib]
    abel

theorem orthogonalSum_ext {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {a b : OrthogonalSum W W'} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)
theorem orthogonalSum_fst_add {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (a b : OrthogonalSum W W') : (a + b).fst = a.fst + b.fst := rfl
theorem orthogonalSum_snd_add {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (a b : OrthogonalSum W W') : (a + b).snd = a.snd + b.snd := rfl
theorem orthogonalSum_fst_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (c : ℝ) (a : OrthogonalSum W W') : (c • a).fst = c • a.fst := rfl
theorem orthogonalSum_snd_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (c : ℝ) (a : OrthogonalSum W W') : (c • a).snd = c • a.snd := rfl
theorem orthogonalSumMk_add {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (a a' : W) (b b' : W') : orthogonalSumMk (a + a') (b + b') = orthogonalSumMk a b + orthogonalSumMk a' b' := rfl
theorem orthogonalSumMk_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (c : ℝ) (a : W) (b : W') : orthogonalSumMk (c • a) (c • b) = c • orthogonalSumMk a b := rfl

theorem deformationOperatorPerturbation_add_left (P : QuaternionicRepresentation r s V) (α α' : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationDomainFiber r s V) :
    P.deformationOperatorPerturbation (α + α') w = P.deformationOperatorPerturbation α w + P.deformationOperatorPerturbation α' w := by
  refine orthogonalSum_ext ?_ ?_
  · rw [orthogonalSum_fst_add, deformationOperatorPerturbation_fst, deformationOperatorPerturbation_fst, deformationOperatorPerturbation_fst]
    simp [map_add, Finset.sum_add_distrib]
  · rw [orthogonalSum_snd_add, deformationOperatorPerturbation_snd, deformationOperatorPerturbation_snd, deformationOperatorPerturbation_snd, ← neg_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, ← orthogonalSumMk_add]
    simp [selfDualTensorMap_one_apply, map_add]
    rfl

theorem deformationOperatorPerturbation_smul_left (P : QuaternionicRepresentation r s V) (c : ℝ) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationDomainFiber r s V) :
    P.deformationOperatorPerturbation (c • α) w = c • P.deformationOperatorPerturbation α w := by
  refine orthogonalSum_ext ?_ ?_
  · rw [orthogonalSum_fst_smul, deformationOperatorPerturbation_fst, deformationOperatorPerturbation_fst]
    simp [map_smul, Finset.smul_sum]
  · rw [orthogonalSum_snd_smul, deformationOperatorPerturbation_snd, deformationOperatorPerturbation_snd, smul_neg, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, ← orthogonalSumMk_smul]
    simp [selfDualTensorMap_one_apply, map_smul]
    rfl

theorem adjointOperatorPerturbation_add_left (P : QuaternionicRepresentation r s V) (α α' : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationTargetFiber r s V) :
    P.adjointOperatorPerturbation (α + α') w = P.adjointOperatorPerturbation α w + P.adjointOperatorPerturbation α' w := by
  refine orthogonalSum_ext ?_ ?_
  · rw [orthogonalSum_fst_add, adjointOperatorPerturbation_fst, adjointOperatorPerturbation_fst, adjointOperatorPerturbation_fst]
    simp [map_add, Finset.sum_add_distrib]
    abel
  · rw [orthogonalSum_snd_add, adjointOperatorPerturbation_snd, adjointOperatorPerturbation_snd, adjointOperatorPerturbation_snd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add]; congr 1
    refine PiLp.ext fun j => ?_
    simp only [PiLp.add_apply, cotangentTensorMap_one_apply, map_add, ContinuousLinearMap.add_apply]

theorem adjointOperatorPerturbation_smul_left (P : QuaternionicRepresentation r s V) (c : ℝ) (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : DeformationTargetFiber r s V) :
    P.adjointOperatorPerturbation (c • α) w = c • P.adjointOperatorPerturbation α w := by
  refine orthogonalSum_ext ?_ ?_
  · rw [orthogonalSum_fst_smul, adjointOperatorPerturbation_fst, adjointOperatorPerturbation_fst]
    simp [map_smul, Finset.smul_sum]
  · rw [orthogonalSum_snd_smul, adjointOperatorPerturbation_snd, adjointOperatorPerturbation_snd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul]; congr 1
    refine PiLp.ext fun j => ?_
    simp only [PiLp.smul_apply, cotangentTensorMap_one_apply, map_smul, ContinuousLinearMap.smul_apply]

end DeformationOperatorSymbol
end MonopoleEquations
