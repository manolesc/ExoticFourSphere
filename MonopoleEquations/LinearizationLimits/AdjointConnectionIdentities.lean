import MonopoleEquations.LinearizationLimits.CurvatureComponentBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace CurvatureIdentityBounds

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem firstOrderOperator_neg {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) (f : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (fun y => -f y) x = -covariantFirstOrderOperator e Γ γ f x := by
  have h : ∀ i, covariantDerivAlong e Γ i (fun y => -f y) x = -covariantDerivAlong e Γ i f x := fun i => by
    unfold covariantDerivAlong Frame.directionalDeriv
    rw [show (fun y => -f y) = -f from rfl, fderiv_neg]
    simp only [Pi.neg_apply]
    simp only [ContinuousLinearMap.neg_apply, map_neg]
    abel
  simp only [covariantFirstOrderOperator, h, map_neg, Finset.sum_neg_distrib]

theorem selfDualCurvature_adjointConnection (hGC : GaugeConnectionIdentities) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) (a : Fin 3) :
    selfDualCurvature e (adjointConnection A) x a = InfinitesimalGaugeAlgebra.bracket (selfDualFieldStrength e A x a) := by
  have h := (hGC.adjointConnection_isMetricOn_and_curvature he hA).2.2.1 x hx
  fin_cases a <;> simp [selfDualCurvature, selfDualFieldStrength, selfDualComponents, h, map_add]

theorem adjointChiralCodiff_deformation_add_divCovariantDeriv_eq (hWS : SpinorSecondOrderCurvatureIdentities) (hWF : FormSecondOrderCurvatureIdentities) (hGC : GaugeConnectionIdentities) (hPA : ParallelMapProperties)
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) {u : RealFourSpace → DeformationDomainFiber r s V} (hu : ContDiffOn ℝ ∞ u U) :
    (P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x + divCovariantDeriv e (P.domainFiberConnection e A) u x).fst =
      (e.scalarCurvature x / 4) • (u x).fst + P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (u x).fst ∧
    (P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x + divCovariantDeriv e (P.domainFiberConnection e A) u x).snd.fst =
      -∑ a, selfDualCurvature e (adjointConnection A) x a ((u x).snd.snd a) ∧
    ∀ f, (P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x + divCovariantDeriv e (P.domainFiberConnection e A) u x).snd.snd f =
      ∑ c, e.curvatureSelfDualBlock x c f • (u x).snd.snd c + (e.scalarCurvature x / 2) • (u x).snd.snd f +
        selfDualCurvature e (adjointConnection A) x f (u x).snd.fst +
        ∑ a, ∑ c, imCoords (imaginaryUnits a * imaginaryUnits c) f • selfDualCurvature e (adjointConnection A) x a ((u x).snd.snd c) := by
  have hΓ : (adjointConnection A).IsMetricOn U := (hGC.adjointConnection_isMetricOn_and_curvature he hA).1
  have hcP : (P.positiveSpinorConnection e A).IsMetricOn U := (hGC.connections_isMetricOn hP he hA).2.1
  have hSD : ((adjointConnection A).selfDualTensor e).IsMetricOn U := hΓ.selfDualTensor he
  have hS : ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)).IsMetricOn U := hΓ.orthogonalSum hSD
  have hW : (P.domainFiberConnection e A).IsMetricOn U := hcP.orthogonalSum hS
  have hu1 : ContDiffOn ℝ ∞ (fun y => (u y).fst) U :=
    (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))).contDiff.comp_contDiffOn hu
  have hu2 : ContDiffOn ℝ ∞ (fun y => (u y).snd) U :=
    (orthogonalSumSnd V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))).contDiff.comp_contDiffOn hu
  have L1 : (divCovariantDeriv e (P.domainFiberConnection e A) u x).fst = divCovariantDeriv e (P.positiveSpinorConnection e A) (fun y => (u y).fst) x := by
    have := divCovariantDeriv_comp_parallel hPA he hW.contDiffOn (hPA.isParallel_orthogonalSum_maps e U (P.positiveSpinorConnection e A) _).1 hu hx
    simpa using this.symm
  have L2 : (divCovariantDeriv e (P.domainFiberConnection e A) u x).snd = divCovariantDeriv e ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e))
      (fun y => (u y).snd) x := by
    have := divCovariantDeriv_comp_parallel hPA he hW.contDiffOn (hPA.isParallel_orthogonalSum_maps e U (P.positiveSpinorConnection e A) _).2.1 hu hx
    simpa using this.symm
  have WS := hWS.chiralOperatorAdjoint_comp_eq hP he hA hu1 x hx
  have WF := hWF.codiffSelfDual_comp_eq (Γ := adjointConnection A) he hΓ hu2 x hx
  have D1 : (P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x).fst = P.chiralOperatorAdjoint e A (P.chiralOperator e A (fun y => (u y).fst)) x := rfl
  have D2 : (P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x).snd = -codiffSelfDualOperator e (adjointConnection A)
      (covariantFirstOrderOperator e ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)) (codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s)) (fun y => (u y).snd)) x := by
    change codiffSelfDualOperator e (adjointConnection A) (fun y => QuaternionicRepresentation.codiffSelfDualAdjoint e A (fun y => (u y).snd) y) x = _
    simp only [QuaternionicRepresentation.codiffSelfDualAdjoint, Pi.neg_apply]
    exact firstOrderOperator_neg _ _ _ _ _
  refine ⟨?_, ?_, fun f => ?_⟩
  · rw [WithLp.add_fst, D1, L1, WS]; abel
  · rw [WithLp.add_snd, WithLp.add_fst, D2, L2, WF.1]; abel
  · rw [WithLp.add_snd, WithLp.add_snd, D2, L2, PiLp.add_apply, WF.2 f]; abel

end CurvatureIdentityBounds
end MonopoleEquations
