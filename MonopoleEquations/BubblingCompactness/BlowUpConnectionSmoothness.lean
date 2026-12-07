import MonopoleEquations.BubblingCompactness.BlowUpFieldEquations
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpRescaling

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fieldStrength_contDiffOn {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  refine (contDiffOn_piLp 2).2 fun i => (contDiffOn_piLp 2).2 fun j => ?_
  show ContDiffOn ℝ ∞ (fun x => e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
    InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k) U
  exact (((he.contDiffOn_directionalDeriv (contDiffOn_potential_apply hA j) i).sub (he.contDiffOn_directionalDeriv (contDiffOn_potential_apply hA i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)).clm_apply (contDiffOn_potential_apply hA j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (contDiffOn_potential_apply hA k))

theorem adjointConnection_contDiffOn {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U :=
  contDiffOn_pi.2 fun i => InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)

theorem gaugeConnection_contDiffOn (P : QuaternionicRepresentation r s V) {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (P.gaugeConnection A) U :=
  contDiffOn_pi.2 fun i => P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)

theorem blowUp_potential_apply (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (y : RealFourSpace)
    (i : Fin 4) : (D.blowUp P z lam pq).potential y i =
      lam • ∑ j, constFrameChange pq (EuclideanSpace.single i 1) j • D.potential (blowUpMap D.frame z lam pq y) j := by
  show (lam • pullbackTensorMap (constFrameChange pq) (ContinuousLinearMap.id ℝ _) (D.potential (blowUpMap D.frame z lam pq y))) i = _
  rw [PiLp.smul_apply, cotangentTensorMap_apply]
  rfl

theorem diagonalConnection_adjointConnection_blowUp (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) :
    diagonalConnection (adjointConnection (D.blowUp P z lam pq).potential) = fun y i => lam • (diagonalConnection (adjointConnection D.potential)).pullback
      (fun y => z + lam • blowUpLinearPart D z pq y) (fun _ => constFrameChange pq) y i := by
  funext y i
  simp only [diagonalConnection, adjointConnection, Connection.pullback, blowUp_potential_apply, map_smul, map_sum]
  rfl

theorem gaugeConnection_blowUp (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) :
    P.gaugeConnection (D.blowUp P z lam pq).potential = fun y i => lam • (P.gaugeConnection D.potential).pullback
      (fun y => z + lam • blowUpLinearPart D z pq y) (fun _ => constFrameChange pq) y i := by
  funext y i
  simp only [QuaternionicRepresentation.gaugeConnection, Connection.pullback, blowUp_potential_apply, map_smul, map_sum]
  rfl

theorem cotangentTensorMap_diagonalTensorMapCLM_comm {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W) (v : CotangentTensor (CotangentTensor W)) :
    pullbackTensorMap O (pullbackTensorMap O 1) (diagonalTensorMapCLM κ v) = diagonalTensorMapCLM κ (pullbackTensorMap O (pullbackTensorMap O 1) v) := by
  refine PiLp.ext fun a => PiLp.ext fun b => ?_
  simp only [cotangentTensorMap_apply, diagonalTensorMapCLM_apply, ContinuousLinearMap.one_apply, map_sum, map_smul,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]

end BlowUpRescaling
end MonopoleEquations
