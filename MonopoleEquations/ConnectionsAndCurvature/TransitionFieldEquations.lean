import MonopoleEquations.ConnectionsAndCurvature.TransitionFieldStrengthCharts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionFieldEquations
variable {r s : ℕ}

theorem fieldStrength_transition_covariant [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] {e e' : Frame}
    {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s} (hT : IsTransition e U e' U' ψ k)
    (hA' : ContDiffOn ℝ ∞ A' U') (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) (x : RealFourSpace) (hx : x ∈ U) :
    fieldStrength e A x = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x))) (fieldStrength e' A' (ψ x)) ∧
    selfDualFieldStrength e A x = selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (selfDualFieldStrength e' A' (ψ x)) ∧
    antiSelfDualFieldStrength e A x = selfDualTensorMap (k x).2.1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (antiSelfDualFieldStrength e' A' (ψ x)) ∧
    (∀ f, topologicalChargeDensity f (MonopoleEquations.fieldStrength e A x) = topologicalChargeDensity f (MonopoleEquations.fieldStrength e' A' (ψ x))) ∧
    ‖selfDualFieldStrength e A x‖ = ‖selfDualFieldStrength e' A' (ψ x)‖ ∧ ‖antiSelfDualFieldStrength e A x‖ = ‖antiSelfDualFieldStrength e' A' (ψ x)‖ ∧
    ‖MonopoleEquations.fieldStrength e A x‖ = ‖MonopoleEquations.fieldStrength e' A' (ψ x)‖ := by
  have hF := fieldStrength_eq_cotangentTensorMap_of_isTransition hT hA' hA hx
  obtain ⟨hp, hq, hg⟩ := norm_components_of_mem_unitary (hT.mem_unitary x hx)
  have skew : ∀ i j, fieldStrength e' A' (ψ x) j i = -fieldStrength e' A' (ψ x) i j := fun i j =>
    ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature hT.isLocalIsometry.target_smoothOn hA').2.2.2.1 (ψ x) i j
  have hsplit := ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew _ skew).1
  have hact : ∀ w : SelfDualTensor (InfinitesimalGaugeAlgebra r s),
      pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x))) (selfDualToTwoTensor _ w) =
        selfDualToTwoTensor _ (selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) w) ∧
      pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x))) (antiSelfDualInclusion _ w) =
        antiSelfDualInclusion _ (selfDualTensorMap (k x).2.1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) w) := (Fact.out : TwoFormDecomposition).cotangentTensorMap_inclusion_eq _ hp hq
  have hE : fieldStrength e A x = selfDualToTwoTensor _ (selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (selfDualFieldStrength e' A' (ψ x))) +
      antiSelfDualInclusion _ (selfDualTensorMap (k x).2.1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (antiSelfDualFieldStrength e' A' (ψ x))) := by
    rw [hF, congrArg (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)))) hsplit, map_add,
      (hact _).1, (hact _).2]
    rfl
  have hP : selfDualFieldStrength e A x = selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (selfDualFieldStrength e' A' (ψ x)) := by
    have h1 := (Fact.out : TwoFormDecomposition).parts_of_inclusions (selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (selfDualFieldStrength e' A' (ψ x)))
    have h2 := (Fact.out : TwoFormDecomposition).parts_of_inclusions (selfDualTensorMap (k x).2.1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (antiSelfDualFieldStrength e' A' (ψ x)))
    show selfDualComponents _ (fieldStrength e A x) = _
    rw [hE, map_add, h1.1, h2.2.2.1, add_zero]
  have hM : antiSelfDualFieldStrength e A x = selfDualTensorMap (k x).2.1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (antiSelfDualFieldStrength e' A' (ψ x)) := by
    have h1 := (Fact.out : TwoFormDecomposition).parts_of_inclusions (selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (selfDualFieldStrength e' A' (ψ x)))
    have h2 := (Fact.out : TwoFormDecomposition).parts_of_inclusions (selfDualTensorMap (k x).2.1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (antiSelfDualFieldStrength e' A' (ψ x)))
    show antiSelfDualComponents _ (fieldStrength e A x) = _
    rw [hE, map_add, h1.2.2.2.1, h2.2.1, zero_add]
  have hAd : ∀ v, ‖InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) v‖ = ‖v‖ := fun v => InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg v
  refine ⟨hF, hP, hM, fun f => ?_, ?_, ?_, ?_⟩
  · rw [topologicalChargeDensity_eq_selfDual_sub_antiSelfDual, topologicalChargeDensity_eq_selfDual_sub_antiSelfDual]
    change ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (selfDualFieldStrength e A x a α) ^ 2 else 0) -
      ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (antiSelfDualFieldStrength e A x a α) ^ 2 else 0) =
      ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (selfDualFieldStrength e' A' (ψ x) a α) ^ 2 else 0) -
      ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (antiSelfDualFieldStrength e' A' (ψ x) a α) ^ 2 else 0)
    rw [hP, hM, sum_sq_factor_selfDualTensorMap (g := SpinGaugeMonoid.gaugePart k x) hp hg f, sum_sq_factor_selfDualTensorMap (g := SpinGaugeMonoid.gaugePart k x) hq hg f]
  · rw [hP, norm_selfDualTensorMap hp hAd]
  · rw [hM, norm_selfDualTensorMap hq hAd]
  · have horth := hT.isLocalIsometry.norm_frameChange_apply x hx
    rw [hF]
    exact ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap horth
      ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (κ := InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) horth hAd).1).1 _

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem contDiffOn_spinorConnections {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (P.positiveSpinorConnection e A) U ∧ ContDiffOn ℝ ∞ (P.negativeSpinorConnection e A) U := by
  have hAi : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U := fun i =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA
  constructor <;> refine contDiffOn_pi.2 fun i => ?_
  · exact (P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i)).add
      (P.infinitesimalAction.contDiff.comp_contDiffOn (hAi i))
  · exact (P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_antiSelfDualConnectionForm i)).add
      (P.infinitesimalAction.contDiff.comp_contDiffOn (hAi i))

theorem contDiffOn_positiveAction_of_isTransition (hP : P.IsQuaternionicUnitary) {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (hT : IsTransition e U e' U' ψ k) : ContDiffOn ℝ ∞ (fun x => P.positiveAction (k x)) U := by
  have hk1 : ContDiffOn ℝ ∞ (fun x => (k x).1) U := contDiff_fst.comp_contDiffOn hT.contDiffOn
  have hk3 : ContDiffOn ℝ ∞ (fun x => (k x).2.2) U :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hT.contDiffOn
  exact (P.quaternionMul.contDiff.comp_contDiffOn hk1).mul (hP.contDiff_groupAction.comp_contDiffOn hk3)

theorem equations_transition_covariant [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] [Fact ConnectionTransitionCovariance]
    [Fact PrincipalSymbolEquivariance] {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} (hP : P.IsQuaternionicUnitary) (hT : IsTransition e U e' U' ψ k)
    (hA' : ContDiffOn ℝ ∞ A' U') (hΦ' : ContDiffOn ℝ ∞ Φ' U')
    (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) :
    ((∀ x ∈ U, Φ x = P.positiveAction (k x) (Φ' (ψ x))) → ∀ x ∈ U,
      P.chiralOperator e A Φ x = P.negativeAction (k x) (P.chiralOperator e' A' Φ' (ψ x)) ∧
      ∀ t, P.curvatureResidual t e A Φ x = MonopoleEquations.selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (P.curvatureResidual t e' A' Φ' (ψ x))) ∧
    ((∀ x ∈ U, Φ x = P.negativeAction (k x) (Φ' (ψ x))) → ∀ x ∈ U,
      P.chiralOperatorAdjoint e A Φ x = P.positiveAction (k x) (P.chiralOperatorAdjoint e' A' Φ' (ψ x))) := by
  obtain ⟨hpar1, hpar2, -⟩ := (Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint hP hT hA
  have hsm' := contDiffOn_spinorConnections (P := P) hT.isLocalIsometry.target_smoothOn hA'
  refine ⟨fun hΦ x hx => ⟨?_, fun t => ?_⟩, fun hΦ x hx => ?_⟩
  · have hc := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel hT.isLocalIsometry hpar1 hsm'.1 hΦ' hΦ x hx).1
    have hs := congrArg (fun L => L (covariantDeriv e' (P.positiveSpinorConnection e' A') Φ' (ψ x)))
      ((Fact.out : PrincipalSymbolEquivariance).symbol_equivariant hP (hT.mem_unitary x hx)).1
    simp only [ContinuousLinearMap.comp_apply] at hs
    rw [QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.chiralOperator, firstOrderOperator_eq_principalSymbol, firstOrderOperator_eq_principalSymbol, hc]
    exact hs
  · rw [QuaternionicRepresentation.curvatureResidual, QuaternionicRepresentation.curvatureResidual, (fieldStrength_transition_covariant hT hA' hA x hx).2.1, hΦ x hx, scaledMomentMap_positiveAction hP (hT.mem_unitary x hx),
      map_sub]
    rfl
  · have hc := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel hT.isLocalIsometry hpar2 hsm'.2 hΦ' hΦ x hx).1
    have hs := congrArg (fun L => L (covariantDeriv e' (P.negativeSpinorConnection e' A') Φ' (ψ x)))
      ((Fact.out : PrincipalSymbolEquivariance).symbol_equivariant hP (hT.mem_unitary x hx)).2
    simp only [ContinuousLinearMap.comp_apply] at hs
    rw [QuaternionicRepresentation.chiralOperatorAdjoint, QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, Pi.neg_apply, firstOrderOperator_eq_principalSymbol, firstOrderOperator_eq_principalSymbol, hc, map_neg]
    exact congrArg Neg.neg hs
end
end TransitionFieldEquations
open TransitionFieldEquations

theorem transitionCovariance_holds [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] [Fact ConnectionTransitionCovariance]
    [Fact PrincipalSymbolEquivariance] : FieldEquationTransitionCovariance where
  fieldStrength_transition := fun hT hA' hA x hx => fieldStrength_transition_covariant hT hA' hA x hx
  norm_action_of_mem_unitary := fun hP hk => ⟨norm_positiveAction hP hk, norm_negativeAction hP hk, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (norm_components_of_mem_unitary hk).2.2,
    (norm_components_of_mem_unitary hk).1, (norm_components_of_mem_unitary hk).2.1, (norm_components_of_mem_unitary hk).2.2, weightedMomentMapNormSq_positiveAction hP hk, scaledMomentMap_positiveAction hP hk⟩
  selfDualTensorMap_comp := fun p q κ κ' => ⟨selfDualTensorMap_comp p q κ κ', selfDualTensorMap_one, selfDualTensorMap_neg p κ,
    fun hp hκ w => norm_selfDualTensorMap hp hκ w⟩
  chiralOperator_transition := fun hP hT hA' hΦ' hA => equations_transition_covariant hP hT hA' hΦ' hA
  isSolutionOn_transition := by
    intro r s V _ _ P t e e' U U' ψ k A A' Φ Φ' η η' hP hT hsol hA hΦ hη
    have hE := (equations_transition_covariant hP hT hsol.contDiffOn_potential hsol.contDiffOn_section hA).1 hΦ
    refine ⟨((Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential hT hsol.contDiffOn_potential).congr hA,
      ((contDiffOn_positiveAction_of_isTransition hP hT).clm_apply (hsol.contDiffOn_section.comp hT.isLocalIsometry.contDiffOn hT.isLocalIsometry.mapsTo)).congr hΦ,
      fun x hx => ?_, fun x hx => ?_⟩
    · rw [(hE x hx).2 t, hsol.curvatureResidual_eq (ψ x) (hT.isLocalIsometry.mapsTo hx), hη x hx]
    · rw [(hE x hx).1, hsol.chiralOperator_eq_zero (ψ x) (hT.isLocalIsometry.mapsTo hx), map_zero]

instance instFactTransitionInvariantEquations
    [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] [Fact ConnectionTransitionCovariance]
    [Fact PrincipalSymbolEquivariance] : Fact FieldEquationTransitionCovariance := ⟨transitionCovariance_holds⟩

end MonopoleEquations
