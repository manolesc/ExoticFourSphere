import MonopoleEquations.LinearizationLimits.LinearizedOperators
import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorSymbol

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def adjointSelfDualConnection (e : Frame) (A : GaugePotential r s) : Connection (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) :=
  (adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)

def positiveOperatorSymbol (P : QuaternionicRepresentation r s V) (e : Frame) (x : RealFourSpace) : (RealFourSpace →L[ℝ] DeformationDomainFiber r s V) →L[ℝ] DeformationTargetFiber r s V :=
  orthogonalSumProd (∑ i, (P.symbol i ∘L orthogonalSumFst _ _) ∘L ContinuousLinearMap.apply ℝ (DeformationDomainFiber r s V) (e.basisVector i x))
    (∑ i, (-(codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumSnd _ _)) ∘L ContinuousLinearMap.apply ℝ (DeformationDomainFiber r s V) (e.basisVector i x))

def positiveOperatorConnectionTerm (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V :=
  orthogonalSumProd (∑ i, P.symbol i ∘L P.positiveSpinorConnection e A x i ∘L orthogonalSumFst _ _)
    (∑ i, -(codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s) i ∘L adjointSelfDualConnection e A x i ∘L orthogonalSumSnd _ _))

def negativeOperatorSymbol (P : QuaternionicRepresentation r s V) (e : Frame) (x : RealFourSpace) : (RealFourSpace →L[ℝ] DeformationTargetFiber r s V) →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (∑ i, (-(P.adjointSymbol i ∘L orthogonalSumFst _ _)) ∘L ContinuousLinearMap.apply ℝ (DeformationTargetFiber r s V) (e.basisVector i x))
    (∑ i, (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumSnd _ _) ∘L ContinuousLinearMap.apply ℝ (DeformationTargetFiber r s V) (e.basisVector i x))

def negativeOperatorConnectionTerm (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (∑ i, -(P.adjointSymbol i ∘L P.negativeSpinorConnection e A x i ∘L orthogonalSumFst _ _))
    (∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L (adjointConnection A).cotangentTensor e x i ∘L orthogonalSumSnd _ _)

theorem deformationOperator_eq_firstOrderOp (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace)
    (hw : DifferentiableAt ℝ w x) : P.unperturbedDeformationOperator e A w x = firstOrderOp (positiveOperatorSymbol P e) (positiveOperatorConnectionTerm P e A) w x := by
  have h1 : ∀ i, fderiv ℝ (fun y => (w y).fst) x (e.basisVector i x) = (fderiv ℝ w x (e.basisVector i x)).fst :=
    fun i => by have := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumFst _ _) hw i; exact this
  have h2 : ∀ i, fderiv ℝ (fun y => (w y).snd) x (e.basisVector i x) = (fderiv ℝ w x (e.basisVector i x)).snd :=
    fun i => by have := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumSnd _ _) hw i; exact this
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · (simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, firstOrderOp, positiveOperatorSymbol, positiveOperatorConnectionTerm, Frame.directionalDeriv, h1, Finset.sum_add_distrib,
      OperatorCoefficientsAlongPath.orthogonalSum_fst_sum, OperatorCoefficientsAlongPath.orthogonalSum_snd_sum]) <;> abel
  · (simp [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumMk, QuaternionicRepresentation.codiffSelfDualAdjoint, covariantFirstOrderOperator, covariantDerivAlong, firstOrderOp, positiveOperatorSymbol, positiveOperatorConnectionTerm, adjointSelfDualConnection, Frame.directionalDeriv, h2, Finset.sum_add_distrib,
      OperatorCoefficientsAlongPath.orthogonalSum_fst_sum, OperatorCoefficientsAlongPath.orthogonalSum_snd_sum]) <;> abel

theorem adjointChiralCodiffOperator_eq_firstOrderOp (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace)
    (hw : DifferentiableAt ℝ w x) : P.adjointChiralCodiffOperator e A w x = firstOrderOp (negativeOperatorSymbol P e) (negativeOperatorConnectionTerm P e A) w x := by
  have h1 : ∀ i, fderiv ℝ (fun y => (w y).fst) x (e.basisVector i x) = (fderiv ℝ w x (e.basisVector i x)).fst :=
    fun i => by have := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumFst _ _) hw i; exact this
  have h2 : ∀ i, fderiv ℝ (fun y => (w y).snd) x (e.basisVector i x) = (fderiv ℝ w x (e.basisVector i x)).snd :=
    fun i => by have := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumSnd _ _) hw i; exact this
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · (simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, firstOrderOp, negativeOperatorSymbol, negativeOperatorConnectionTerm, Frame.directionalDeriv, h1, Finset.sum_add_distrib,
      OperatorCoefficientsAlongPath.orthogonalSum_fst_sum, OperatorCoefficientsAlongPath.orthogonalSum_snd_sum]) <;> abel
  · (simp [QuaternionicRepresentation.adjointChiralCodiffOperator, orthogonalSumMk, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, firstOrderOp, negativeOperatorSymbol, negativeOperatorConnectionTerm, Frame.directionalDeriv, h2, Finset.sum_add_distrib,
      OperatorCoefficientsAlongPath.orthogonalSum_fst_sum, OperatorCoefficientsAlongPath.orthogonalSum_snd_sum]) <;> abel

end DeformationOperatorSymbol
end MonopoleEquations
