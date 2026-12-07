import MonopoleEquations.BubblingCompactness.GaugeActionDerivative
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open ConnectionSpinGaugeSplitting

theorem existsSpinGaugeSplitting [Fact DeformationOperatorLocalCalculus] : ExistsSpinGaugeSplitting := by
  intro r s V _ _ _ P τ hP
  obtain ⟨-, -, h3, -, ⟨Lp, Lm, -, -, hL, -⟩, -, h7, ⟨Gp, -, hGs, -, hG1, -, hGp, -⟩, -⟩ :=
    (Fact.out : DeformationOperatorLocalCalculus) r s V P τ hP
  have hflat : Frame.flat.IsSmoothOn Set.univ :=
    ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  have hDT := (h3 Frame.flat Set.univ 0 hflat contDiffOn_const).1
  have hp : ∀ ξ, Lp ξ = P.infinitesimalActionDomain ξ := fun ξ => (hL ξ).1
  have hm : ∀ ξ, Lm ξ = P.infinitesimalActionTarget ξ := fun ξ => (hL ξ).2
  have hmul : ∀ a b : GaugeAmbientAlgebra r s, Gp (a * b) = Gp a * Gp b := fun a b =>
    ContinuousLinearMap.ext fun u => by rw [ContinuousLinearMap.mul_apply, hGp, hGp, hGp, positiveGaugeAction_mul hP]
  refine ⟨Lp, Lm, Gp, domainSpinCoeff P, targetSpinCoeff P,
    { domainRepresentation_eq := hp
      target_eq_infinitesimalActionTarget := hm
      domainAction_eq := hGp
      isSkewAdjointRepresentation_domain := ⟨fun ξ η => by rw [hp, hp, hp]; exact infinitesimalActionDomain_bracket hP ξ η,
        fun ξ v w => by rw [hp]; exact inner_infinitesimalActionDomain_left hP ξ v w⟩
      target_isSkewAdjointRepresentation := ⟨fun ξ η => by rw [hm, hm, hm]; exact infinitesimalActionTarget_bracket hP ξ η,
        fun ξ v w => by rw [hm]; exact inner_infinitesimalActionTarget_left hP ξ v w⟩
      isSmoothOrthogonalAction_domain :=
        { contDiff := hGs
          map_one := hG1
          norm_apply_and_map_mul_of_mem_unitary := fun a ha => ⟨fun w => by rw [hGp]; exact (h7 a ha).1 w, fun b => ⟨hmul a b, hmul b a⟩⟩
          fderiv_one_eq := fun ξ => (fderiv_positiveGaugeAction_one_eq_infinitesimalAction hP Gp hGp ξ).trans (hp ξ).symm }
      symbol_equivariant := fun ξ j => ⟨fun v => by rw [hp, hm]; exact infinitesimalActionTarget_deformationSymbol_comm hP ξ j v,
        fun v => by rw [hp, hm]; exact infinitesimalActionDomain_adjointDeformationSymbol_comm hP ξ j v⟩
      gaugeAction_comm_spin := fun ξ c => ⟨fun v => by rw [hp]; exact infinitesimalActionDomain_domainSpinPart_comm hP ξ _ v,
        fun v => by rw [hm]; exact infinitesimalActionTarget_targetSpinCoeff_comm hP ξ c v⟩
      domainConnection_eq := fun e A x i => by
        show _ = Lp (A x i) + _
        rw [hp, domainFiberConnection_eq_add_domainSpinPart, domainSpinPart_selfDualConnectionForm]
      targetConnection_eq := fun e A x i => by
        show _ = Lm (A x i) + _
        rw [hm]; exact targetFiberConnection_eq_add_sum_targetSpinCoeff P e A x i
      symbolMul_anticomm := hDT.adjoint_comp_add_adjoint_comp }⟩

instance instFactWeightedSplitting [Fact DeformationOperatorLocalCalculus] : Fact ExistsSpinGaugeSplitting := ⟨existsSpinGaugeSplitting⟩

end MonopoleEquations
