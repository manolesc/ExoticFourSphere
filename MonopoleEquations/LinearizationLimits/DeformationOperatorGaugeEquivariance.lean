import MonopoleEquations.LinearizationLimits.FiberGaugeActionNorm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorAlgebra
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pullback_id_of_eq_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W)
    (O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ x, O x = 1) : Γ.pullback id O = Γ := by
  funext x i
  simp [Connection.pullback, hO, ite_smul]

theorem isParallel_orthogonalSum (hPA : ParallelMapProperties) {W₁ W₂ W₁' W₂' : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']
    [NormedAddCommGroup W₂'] [InnerProductSpace ℝ W₂'] {e : Frame} {U : Set RealFourSpace} {Γ₁ : Connection W₁}
    {Γ₂ : Connection W₂} {Γ₁' : Connection W₁'} {Γ₂' : Connection W₂'} {κ₁ : RealFourSpace → W₁ →L[ℝ] W₁'} {κ₂ : RealFourSpace → W₂ →L[ℝ] W₂'}
    (hU : IsOpen U) (h1 : IsParallel e U Γ₁ Γ₁' κ₁) (h2 : IsParallel e U Γ₂ Γ₂' κ₂) :
    IsParallel e U (Γ₁.orthogonalSum Γ₂) (Γ₁'.orthogonalSum Γ₂') fun x => orthogonalSumProd (κ₁ x ∘L orthogonalSumFst _ _) (κ₂ x ∘L orthogonalSumSnd _ _) := by
  have a1 := hPA.isParallel_comp hU (hPA.isParallel_comp hU (hPA.isParallel_orthogonalSum_maps e U Γ₁ Γ₂).1 h1) (hPA.isParallel_orthogonalSum_maps e U Γ₁' Γ₂').2.2.1
  have a2 := hPA.isParallel_comp hU (hPA.isParallel_comp hU (hPA.isParallel_orthogonalSum_maps e U Γ₁ Γ₂).2.1 h2) (hPA.isParallel_orthogonalSum_maps e U Γ₁' Γ₂').2.2.2
  refine isParallel_congr (isParallel_add hU a1 a2) fun x => ?_
  ext w : 1
  apply WithLp.ofLp_injective
  simp [orthogonalSumProd]

theorem isParallel_gaugeAction_gaugeTransform (hTC : ConnectionTransitionCovariance) (hAT : LeftRightMulIsDoubleCover) (hPA : ParallelMapProperties) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) :
    IsParallel e U (P.domainFiberConnection e A) (P.domainFiberConnection e (gaugeTransform e g A)) (fun x => sourceFiberGaugeAction P (g x)) ∧
    IsParallel e U (P.targetFiberConnection e A) (P.targetFiberConnection e (gaugeTransform e g A)) (fun x => targetFiberGaugeAction P (g x)) := by
  obtain ⟨hTr, hgA⟩ := hTC.gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary
  have hpar := hTC.isParallel_pullback_spinor_adjoint hP hTr (A := gaugeTransform e g A) (A' := A) (fun x _ => by rw [hgA])
  have hsd := (hTC.isParallel_pullback_selfDualTensor hTr hpar.2.2).1
  have hO : ∀ x, SpinGaugeMonoid.frameChange (fun x => ((1 : ℍ), (1 : ℍ), g x)) x = 1 := fun x => by
    simp [SpinGaugeMonoid.frameChange, hAT.2.1]
  rw [pullback_id_of_eq_one _ _ hO] at hsd
  rw [pullback_id_of_eq_one _ _ hO, pullback_id_of_eq_one _ _ hO, pullback_id_of_eq_one _ _ hO] at hpar
  obtain ⟨hp, hm, had⟩ := hpar
  have hact : ∀ x, P.positiveAction ((1 : ℍ), (1 : ℍ), g x) = P.groupAction (g x) := fun x => by
    simp [QuaternionicRepresentation.positiveAction, hP.quaternionMul_one]
  have hactM : ∀ x, P.negativeAction ((1 : ℍ), (1 : ℍ), g x) = P.groupAction (g x) := fun x => by
    simp [QuaternionicRepresentation.negativeAction, hP.quaternionMul_one]
  have hp' := isParallel_congr hp hact
  have hm' := isParallel_congr hm hactM
  have hU := he.isOpen
  refine ⟨isParallel_congr (isParallel_orthogonalSum hPA hU hp' (isParallel_orthogonalSum hPA hU had hsd)) fun x => rfl,
    isParallel_congr (isParallel_orthogonalSum hPA hU hm' (hPA.isParallel_cotangentTensorMap hU had).1) fun x => rfl⟩

theorem deformationSymbol_positiveGaugeAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (i : Fin 4) (w : DeformationDomainFiber r s V) :
    P.deformationSymbol i (P.positiveGaugeAction g w) = P.negativeGaugeAction g (P.deformationSymbol i w) := by
  rw [← sourceFiberGaugeAction_apply, ← targetFiberGaugeAction_apply]
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · have := congrArg (fun T => T w.fst) (hP.groupAction_commute_quaternionMul g (star (quaternionBasis i)))
    simpa [sourceFiberGaugeAction, targetFiberGaugeAction, QuaternionicRepresentation.deformationSymbol, QuaternionicRepresentation.symbol, orthogonalSumProd] using this.symm
  · have := codiffSelfDualSymbolAdjoint_sumSelfDualTensorMap (InfinitesimalGaugeAlgebra.adjointAction g) i w.snd
    simp only [sumSelfDualTensorMap] at this
    simp [sourceFiberGaugeAction, targetFiberGaugeAction, QuaternionicRepresentation.deformationSymbol, orthogonalSumProd]
    exact this

theorem adjointDeformationSymbol_negativeGaugeAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (i : Fin 4) (w : DeformationTargetFiber r s V) :
    P.adjointDeformationSymbol i (P.negativeGaugeAction g w) = P.positiveGaugeAction g (P.adjointDeformationSymbol i w) := by
  rw [← sourceFiberGaugeAction_apply, ← targetFiberGaugeAction_apply]
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · have := congrArg (fun T => T w.fst) (hP.groupAction_commute_quaternionMul g (quaternionBasis i))
    simpa [sourceFiberGaugeAction, targetFiberGaugeAction, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.adjointSymbol, orthogonalSumProd] using this.symm
  · have := codiffSelfDualSymbol_cotangentTensorMap (InfinitesimalGaugeAlgebra.adjointAction g) i w.snd
    simp only [sumSelfDualTensorMap] at this
    simp [sourceFiberGaugeAction, targetFiberGaugeAction, QuaternionicRepresentation.adjointDeformationSymbol, orthogonalSumProd, this]
    rfl

theorem deformationOperator_gaugeTransform (hTC : ConnectionTransitionCovariance) (hAT : LeftRightMulIsDoubleCover) (hPA : ParallelMapProperties) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    [FiniteDimensional ℝ V] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) (x : RealFourSpace) (hx : x ∈ U) :
    (∀ u : RealFourSpace → DeformationDomainFiber r s V, DifferentiableAt ℝ u x →
      P.unperturbedDeformationOperator e (gaugeTransform e g A) (fun y => P.positiveGaugeAction (g y) (u y)) x = P.negativeGaugeAction (g x) (P.unperturbedDeformationOperator e A u x) ∧
      ∀ i, covariantDerivAlong e (P.domainFiberConnection e (gaugeTransform e g A)) i (fun y => P.positiveGaugeAction (g y) (u y)) x =
        P.positiveGaugeAction (g x) (covariantDerivAlong e (P.domainFiberConnection e A) i u x)) ∧
    ∀ u : RealFourSpace → DeformationTargetFiber r s V, DifferentiableAt ℝ u x →
      P.adjointChiralCodiffOperator e (gaugeTransform e g A) (fun y => P.negativeGaugeAction (g y) (u y)) x = P.positiveGaugeAction (g x) (P.adjointChiralCodiffOperator e A u x) := by
  obtain ⟨hWp, hWneg⟩ := isParallel_gaugeAction_gaugeTransform hTC hAT hPA P hP (A := A) he hg
  have hgd : DifferentiableAt ℝ g x :=
    (hg.contDiffOn.differentiableOn (by simp)).differentiableAt (he.isOpen.mem_nhds hx)
  have hGp : DifferentiableAt ℝ (fun y => sourceFiberGaugeAction P (g y)) x :=
    ((contDiff_sourceFiberGaugeAction P hP).differentiable (by simp) _).comp x hgd
  have hGm : DifferentiableAt ℝ (fun y => targetFiberGaugeAction P (g y)) x :=
    ((contDiff_targetFiberGaugeAction P hP).differentiable (by simp) _).comp x hgd
  have hcp : ∀ u : RealFourSpace → DeformationDomainFiber r s V, DifferentiableAt ℝ u x → ∀ i,
      covariantDerivAlong e (P.domainFiberConnection e (gaugeTransform e g A)) i (fun y => P.positiveGaugeAction (g y) (u y)) x =
        P.positiveGaugeAction (g x) (covariantDerivAlong e (P.domainFiberConnection e A) i u x) := fun u hu i =>
    hPA.covariantDerivAlong_map_eq he.isOpen hWp x hx hu i
  have hcm : ∀ u : RealFourSpace → DeformationTargetFiber r s V, DifferentiableAt ℝ u x → ∀ i,
      covariantDerivAlong e (P.targetFiberConnection e (gaugeTransform e g A)) i (fun y => P.negativeGaugeAction (g y) (u y)) x =
        P.negativeGaugeAction (g x) (covariantDerivAlong e (P.targetFiberConnection e A) i u x) := fun u hu i =>
    hPA.covariantDerivAlong_map_eq he.isOpen hWneg x hx hu i
  refine ⟨fun u hu => ⟨?_, hcp u hu⟩, fun u hu => ?_⟩
  · have hd : DifferentiableAt ℝ (fun y => P.positiveGaugeAction (g y) (u y)) x := hGp.clm_apply hu
    rw [deformationOperator_eq_firstOrderOperator P e _ _ x hd, deformationOperator_eq_firstOrderOperator P e A u x hu]
    simp only [covariantFirstOrderOperator]
    rw [← targetFiberGaugeAction_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcp u hu i, deformationSymbol_positiveGaugeAction P hP, targetFiberGaugeAction_apply]
  · have hd : DifferentiableAt ℝ (fun y => P.negativeGaugeAction (g y) (u y)) x := hGm.clm_apply hu
    rw [adjointChiralCodiffOperator_eq_neg_firstOrderOperator P e _ _ x hd, adjointChiralCodiffOperator_eq_neg_firstOrderOperator P e A u x hu]
    simp only [covariantFirstOrderOperator]
    rw [← sourceFiberGaugeAction_apply, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcm u hu i, adjointDeformationSymbol_negativeGaugeAction P hP, sourceFiberGaugeAction_apply]

end DeformationOperatorAlgebra
end MonopoleEquations
