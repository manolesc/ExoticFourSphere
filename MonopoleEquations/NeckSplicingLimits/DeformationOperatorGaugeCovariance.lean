import MonopoleEquations.NeckSplicingLimits.OrthogonalSumParallelSymbol
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace ParallelSymbolTransformation
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem principalSymbol_neg {W X : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (γ : Fin 4 → (W →L[ℝ] X)) : principalSymbol (fun i => -γ i) = -principalSymbol γ := by
  ext1 w; simp [principalSymbol_apply, Finset.sum_neg_distrib]

theorem isParallel_domainFiberAction (hPA : ParallelMapProperties) (hTC : ConnectionTransitionCovariance) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e e' : Frame}
    {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s} (hT : IsTransition e U e' U' ψ k)
    (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) :
    IsParallel e U ((P.domainFiberConnection e' A').pullback ψ (SpinGaugeMonoid.frameChange k)) (P.domainFiberConnection e A) (fun x => P.domainFiberAction (k x)) := by
  have hU := hT.isLocalIsometry.source_smoothOn.isOpen
  have c := hTC.isParallel_pullback_spinor_adjoint hP hT hA
  have sd := (hTC.isParallel_pullback_selfDualTensor hT c.2.2).1
  have h := isParallel_orthogonalSum_map hPA hU c.1 (isParallel_orthogonalSum_map hPA hU c.2.2 sd)
  unfold QuaternionicRepresentation.domainFiberConnection
  rw [pullback_orthogonalSum, pullback_orthogonalSum]
  exact h

theorem isParallel_targetFiberAction (hPA : ParallelMapProperties) (hTC : ConnectionTransitionCovariance) (hIC : NaturalUnderLocalIsometry) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s}
    (hT : IsTransition e U e' U' ψ k) (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) :
    IsParallel e U ((P.targetFiberConnection e' A').pullback ψ (SpinGaugeMonoid.frameChange k)) (P.targetFiberConnection e A) (fun x => P.targetFiberAction (k x)) := by
  have hU := hT.isLocalIsometry.source_smoothOn.isOpen
  have c := hTC.isParallel_pullback_spinor_adjoint hP hT hA
  have t := (hIC.isParallel_cotangentTensorMap hT.isLocalIsometry c.2.2).1
  have h := isParallel_orthogonalSum_map hPA hU c.2.1 t
  unfold QuaternionicRepresentation.targetFiberConnection
  rw [pullback_orthogonalSum]
  exact h

theorem principalSymbol_deformationSymbol_comp_cotangentTensorMap (hTS : PrincipalSymbolEquivariance) (hTE : FieldEquationTransitionCovariance) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (z : SpinGaugeMonoid r s)
    (hz : z ∈ unitary (SpinGaugeMonoid r s)) :
    principalSymbol P.deformationSymbol ∘L pullbackTensorMap (leftRightMulCLM (star z.1) (star z.2.1)) (P.domainFiberAction z) = P.targetFiberAction z ∘L principalSymbol P.deformationSymbol := by
  have hn := hTE.norm_action_of_mem_unitary hP hz
  have h1 := (hTS.symbol_equivariant hP hz).1
  have h2 : principalSymbol (fun i => -codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s) i) ∘L pullbackTensorMap (leftRightMulCLM (star z.1) (star z.2.1))
      (orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction z.2.2 ∘L orthogonalSumFst _ _) (selfDualTensorMap z.1 (InfinitesimalGaugeAlgebra.adjointAction z.2.2) ∘L orthogonalSumSnd _ _)) =
      pullbackTensorMap (leftRightMulCLM (star z.1) (star z.2.1)) (InfinitesimalGaugeAlgebra.adjointAction z.2.2) ∘L principalSymbol (fun i => -codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s) i) := by
    rw [principalSymbol_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
      (hTS.codiffSymbol_equivariant (InfinitesimalGaugeAlgebra.adjointAction z.2.2) hn.2.2.2.1 hn.2.2.2.2.1).2.1]
  exact principalSymbol_orthogonalSum_comp_cotangentTensorMap _ _ _ _ _ _ _ h1 h2

theorem principalSymbol_adjointDeformationSymbol_comp_cotangentTensorMap (hTS : PrincipalSymbolEquivariance) (hTE : FieldEquationTransitionCovariance) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (z : SpinGaugeMonoid r s)
    (hz : z ∈ unitary (SpinGaugeMonoid r s)) :
    principalSymbol P.adjointDeformationSymbol ∘L pullbackTensorMap (leftRightMulCLM (star z.1) (star z.2.1)) (P.targetFiberAction z) = P.domainFiberAction z ∘L principalSymbol P.adjointDeformationSymbol := by
  have hn := hTE.norm_action_of_mem_unitary hP hz
  have h1 := (hTS.symbol_equivariant hP hz).2
  have h2 : principalSymbol (fun i => -codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i) ∘L pullbackTensorMap (leftRightMulCLM (star z.1) (star z.2.1))
      (pullbackTensorMap (leftRightMulCLM (star z.1) (star z.2.1)) (InfinitesimalGaugeAlgebra.adjointAction z.2.2)) =
      orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction z.2.2 ∘L orthogonalSumFst _ _) (selfDualTensorMap z.1 (InfinitesimalGaugeAlgebra.adjointAction z.2.2) ∘L orthogonalSumSnd _ _) ∘L
        principalSymbol (fun i => -codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i) := by
    rw [principalSymbol_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
      (hTS.codiffSymbol_equivariant (InfinitesimalGaugeAlgebra.adjointAction z.2.2) hn.2.2.2.1 hn.2.2.2.2.1).1]
  exact principalSymbol_orthogonalSum_comp_cotangentTensorMap _ _ _ _ _ _ _ h1 h2

theorem differentiableAt_apply_comp_of_contDiffOn {W X : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {κ : RealFourSpace → (W →L[ℝ] X)} {u : RealFourSpace → W}
    {x : RealFourSpace} (hU : IsOpen U) (hU' : IsOpen U') (hκ : ContDiffOn ℝ ∞ κ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hm : Set.MapsTo ψ U U') (hu : ContDiffOn ℝ ∞ u U') (hx : x ∈ U) :
    DifferentiableAt ℝ (fun y => κ y (u (ψ y))) x := by
  have dk : DifferentiableAt ℝ κ x := (hκ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have dψ : DifferentiableAt ℝ ψ x := (hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have du : DifferentiableAt ℝ u (ψ x) :=
    (hu.contDiffAt (hU'.mem_nhds (hm hx))).differentiableAt (by simp)
  exact dk.clm_apply (du.comp x dψ)

theorem differentiableAt_of_contDiffOn_of_isOpen {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U' : Set RealFourSpace}
    {u : RealFourSpace → W} {y : RealFourSpace} (hU' : IsOpen U') (hu : ContDiffOn ℝ ∞ u U') (hy : y ∈ U') :
    DifferentiableAt ℝ u y := (hu.contDiffAt (hU'.mem_nhds hy)).differentiableAt (by simp)

end ParallelSymbolTransformation

open ParallelSymbolTransformation in
theorem deformationOperatorCovariant_holds [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact ParallelMapProperties]
    [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact FiberActionProperties] : DeformationOperatorCovariant := by
  intro r s V _ _ _ P τ hP e e' U U' ψ k A A' hT hA' hA
  have hPA : ParallelMapProperties := Fact.out
  have hTC : ConnectionTransitionCovariance := Fact.out
  have hTE : FieldEquationTransitionCovariance := Fact.out
  have hTS : PrincipalSymbolEquivariance := Fact.out
  have hIA : LocalIsometryNaturality := Fact.out
  have hIC : NaturalUnderLocalIsometry := Fact.out
  have hW := (Fact.out : DeformationOperatorIsCovariantFirstOrder) r s V P τ hP
  have hact := (Fact.out : FiberActionProperties) r s V P τ hP
  have hU := hT.isLocalIsometry.source_smoothOn.isOpen
  have hU' := hT.isLocalIsometry.target_smoothOn.isOpen
  have pWp := isParallel_domainFiberAction hPA hTC P hP hT hA
  have ptgt := isParallel_targetFiberAction hPA hTC hIC P hP hT hA
  have mW' := (hW.2.2.2 e' U' A').1 hT.isLocalIsometry.target_smoothOn hA'
  refine ⟨pWp, ptgt, ?_, ?_⟩
  · intro u' hu' x hx
    have dw := differentiableAt_apply_comp_of_contDiffOn hU hU' pWp.contDiffOn hT.isLocalIsometry.contDiffOn hT.isLocalIsometry.mapsTo hu' hx
    have du := differentiableAt_of_contDiffOn_of_isOpen hU' hu' (hT.isLocalIsometry.mapsTo hx)
    have hc := (hIC.covariantDeriv_eq_of_isParallel hT.isLocalIsometry pWp mW'.2.1.contDiffOn hu' (fun _ _ => rfl) x hx).1
    have hs := congrArg (fun L => L (covariantDeriv e' (P.domainFiberConnection e' A') u' (ψ x)))
      (principalSymbol_deformationSymbol_comp_cotangentTensorMap hTS hTE P hP (k x) (hT.mem_unitary x hx))
    simp only [ContinuousLinearMap.comp_apply] at hs
    refine ⟨?_, ?_⟩
    · rw [(hW.2.2.2 e U A).2.1 _ x dw, (hW.2.2.2 e' U' A').2.1 _ _ du, firstOrderOperator_eq_principalSymbol, firstOrderOperator_eq_principalSymbol,
        hc]
      exact hs
    · rw [hc]
      have hiso : ∀ v, ‖P.domainFiberAction (k x) v‖ = ‖v‖ := by
        intro v
        have hi := (hact.2.2.2.2.2.2.2.2 (k x) (hT.mem_unitary x hx)).1 v v
        rw [@norm_eq_sqrt_real_inner, @norm_eq_sqrt_real_inner, hi]
      exact (hIA.norm_cotangentTensorMap (hT.isLocalIsometry.norm_frameChange_apply x hx) hiso).1 _
  · intro χ' hχ' x hx
    have dw := differentiableAt_apply_comp_of_contDiffOn hU hU' ptgt.contDiffOn hT.isLocalIsometry.contDiffOn hT.isLocalIsometry.mapsTo hχ' hx
    have du := differentiableAt_of_contDiffOn_of_isOpen hU' hχ' (hT.isLocalIsometry.mapsTo hx)
    have hc := (hIC.covariantDeriv_eq_of_isParallel hT.isLocalIsometry ptgt mW'.2.2.contDiffOn hχ' (fun _ _ => rfl) x hx).1
    have hs := congrArg (fun L => L (covariantDeriv e' (P.targetFiberConnection e' A') χ' (ψ x)))
      (principalSymbol_adjointDeformationSymbol_comp_cotangentTensorMap hTS hTE P hP (k x) (hT.mem_unitary x hx))
    simp only [ContinuousLinearMap.comp_apply] at hs
    rw [(hW.2.2.2 e U A).2.2 _ x dw, (hW.2.2.2 e' U' A').2.2 _ _ du, firstOrderOperator_eq_principalSymbol, firstOrderOperator_eq_principalSymbol,
      hc, map_neg]
    exact congrArg Neg.neg hs

instance instFactFibreOperatorGaugeCovariance
    [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact ParallelMapProperties] [Fact LocalIsometryNaturality]
    [Fact NaturalUnderLocalIsometry] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact FiberActionProperties] : Fact DeformationOperatorCovariant := ⟨deformationOperatorCovariant_holds⟩

end MonopoleEquations
