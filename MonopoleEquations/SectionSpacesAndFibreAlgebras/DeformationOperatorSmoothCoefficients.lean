import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorFirstOrderForm
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorSymbol

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
open OperatorCoefficientsAlongPath

variable {U : Set RealFourSpace} {e : ℝ → Frame} (hU : IsOpen U)
  (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
  (hinv : ∀ t, ∀ x ∈ U, (e t x).IsInvertible) {Ap : ℝ → GaugePotential r s}
  (hA : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Ap z.1 z.2) (univ ×ˢ U))
include he

theorem contDiffOn_positiveOperatorSymbol (P : QuaternionicRepresentation r s V) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => positiveOperatorSymbol P (e z.1) z.2) (univ ×ˢ U) := by
  unfold positiveOperatorSymbol
  exact contDiffOn_orthogonalSumProd (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_apply (contDiffOn_frameVec he i)))
    (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_apply (contDiffOn_frameVec he i)))

theorem contDiffOn_negativeOperatorSymbol (P : QuaternionicRepresentation r s V) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => negativeOperatorSymbol P (e z.1) z.2) (univ ×ˢ U) := by
  unfold negativeOperatorSymbol
  exact contDiffOn_orthogonalSumProd (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_apply (contDiffOn_frameVec he i)))
    (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_apply (contDiffOn_frameVec he i)))

include hU hinv hA in
theorem contDiffOn_adjointSelfDualConnection (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => adjointSelfDualConnection (e z.1) (Ap z.1) z.2 i) (univ ×ˢ U) := by
  have hsp := contDiffOn_selfDualConnectionForm hU he hinv i
  have hq : ∀ a b, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
      imCoords ((e z.1).selfDualConnectionForm z.2 i * imaginaryUnits b - imaginaryUnits b * (e z.1).selfDualConnectionForm z.2 i) a) (univ ×ˢ U) := by
    intro a b
    simp only [QuaternionicConnectionTensor.imCoords_eq_inner]
    exact contDiffOn_const.inner ℝ ((hsp.mul contDiffOn_const).sub (contDiffOn_const.mul hsp))
  unfold adjointSelfDualConnection Connection.orthogonalSum Connection.selfDualTensor Connection.imaginaryTensor
  refine contDiffOn_orthogonalSumProd ((contDiffOn_adjointConnection he hA i).clm_comp contDiffOn_const) ?_
  refine ContDiffOn.clm_comp ?_ contDiffOn_const
  refine contDiffOn_piLpCLM fun a => ?_
  exact ((contDiffOn_adjointConnection he hA i).clm_comp contDiffOn_const).add
    (ContDiffOn.sum fun b _ => (hq a b).smul contDiffOn_const)

include hU hinv hA in
theorem contDiffOn_positiveOperatorConnectionTerm (P : QuaternionicRepresentation r s V) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => positiveOperatorConnectionTerm P (e z.1) (Ap z.1) z.2) (univ ×ˢ U) := by
  unfold positiveOperatorConnectionTerm
  exact contDiffOn_orthogonalSumProd (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp
      ((contDiffOn_positiveSpinorConnection hU he hinv hA P i).clm_comp contDiffOn_const))
    (ContDiffOn.sum fun i _ => (contDiffOn_const.clm_comp
      ((contDiffOn_adjointSelfDualConnection hU he hinv hA i).clm_comp contDiffOn_const)).neg)

include hU hinv hA in
theorem contDiffOn_negativeOperatorConnectionTerm (P : QuaternionicRepresentation r s V) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => negativeOperatorConnectionTerm P (e z.1) (Ap z.1) z.2) (univ ×ˢ U) := by
  have hT := contDiffOn_connection_cotangentTensor (Γ := fun t => adjointConnection (Ap t)) hU he hinv (contDiffOn_adjointConnection he hA)
  unfold negativeOperatorConnectionTerm
  exact contDiffOn_orthogonalSumProd (ContDiffOn.sum fun i _ => (contDiffOn_const.clm_comp
      ((contDiffOn_negativeSpinorConnection hU he hinv hA P i).clm_comp contDiffOn_const)).neg)
    (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp ((hT i).clm_comp contDiffOn_const))

end DeformationOperatorSymbol
end MonopoleEquations
