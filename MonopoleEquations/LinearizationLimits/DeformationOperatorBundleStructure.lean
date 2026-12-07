import MonopoleEquations.LinearizationLimits.DeformationOperatorPrincipalSymbol
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GlobalDeformationOperator
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps] [Fact DeformationOperatorLocalCalculus]
  [Fact PrincipalSymbolEquivariance] [Fact FieldEquationTransitionCovariance]

theorem hasAssociatedBundleCocycles : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
theorem hasSmoothSectionCalculus : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
theorem hasMetricConnectionCalculus : HasMetricConnectionCalculus := @Fact.out HasMetricConnectionCalculus _
theorem hasSmoothOperations : HasSmoothOperations := @Fact.out HasSmoothOperations _
theorem hasEquivariantBundleMaps : HasEquivariantBundleMaps := @Fact.out HasEquivariantBundleMaps _
theorem deformationOperatorLocalCalculus : DeformationOperatorLocalCalculus := @Fact.out DeformationOperatorLocalCalculus _
theorem principalSymbolEquivariance : PrincipalSymbolEquivariance := @Fact.out PrincipalSymbolEquivariance _
theorem transitionCovariance_holds : FieldEquationTransitionCovariance := @Fact.out FieldEquationTransitionCovariance _
theorem existsConnection_of_fact [Fact ExistsConnection] : ExistsConnection := @Fact.out ExistsConnection _

theorem adjointCocycle_isOrthogonalCocycle (hP : P.IsQuaternionicUnitary) : B.adjointCocycle.IsOrthogonalCocycle := (hasAssociatedBundleCocycles B.adjointCocycle hP : B.HasOrthogonalAssociatedCocycles B.adjointCocycle).adjointCocycle_isOrthogonalCocycle
theorem positiveActionCocycle_isOrthogonalCocycle (hP : P.IsQuaternionicUnitary) : B.positiveActionCocycle.IsOrthogonalCocycle := (hasAssociatedBundleCocycles B.adjointCocycle hP : B.HasOrthogonalAssociatedCocycles B.adjointCocycle).positiveActionCocycle_isOrthogonalCocycle
theorem negativeActionCocycle_isOrthogonalCocycle (hP : P.IsQuaternionicUnitary) : B.negativeActionCocycle.IsOrthogonalCocycle := (hasAssociatedBundleCocycles B.adjointCocycle hP : B.HasOrthogonalAssociatedCocycles B.adjointCocycle).negativeActionCocycle_isOrthogonalCocycle
theorem selfDualCocycle_isOrthogonalCocycle (hP : P.IsQuaternionicUnitary) : (B.selfDualCocycle B.adjointCocycle).IsOrthogonalCocycle :=
  (hasAssociatedBundleCocycles B.adjointCocycle hP : B.HasOrthogonalAssociatedCocycles B.adjointCocycle).selfDualCocycle_isOrthogonalCocycle (adjointCocycle_isOrthogonalCocycle hP)
theorem positiveFieldCocycle_isOrthogonalCocycle (hP : P.IsQuaternionicUnitary) (G : OrthonormalFrameMetric 𝒜) : B.positiveFieldCocycle.IsOrthogonalCocycle :=
  (hasSmoothSectionCalculus G B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).orthogonalSum_isOrthogonalCocycle (positiveActionCocycle_isOrthogonalCocycle hP)
    ((hasSmoothSectionCalculus G B.adjointCocycle (B.selfDualCocycle B.adjointCocycle)).orthogonalSum_isOrthogonalCocycle (adjointCocycle_isOrthogonalCocycle hP) (selfDualCocycle_isOrthogonalCocycle hP))
theorem cotangentAdjointCocycle_isOrthogonalCocycle (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) : B.cotangentAdjointCocycle.IsOrthogonalCocycle :=
  (hasSmoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).cotangentTensor_isOrthogonalCocycle (adjointCocycle_isOrthogonalCocycle hP)
theorem negativeFieldCocycle_isOrthogonalCocycle (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) : B.negativeFieldCocycle.IsOrthogonalCocycle :=
  (hasSmoothSectionCalculus M.frameGeometry B.negativeActionCocycle B.cotangentAdjointCocycle).orthogonalSum_isOrthogonalCocycle (negativeActionCocycle_isOrthogonalCocycle hP) (cotangentAdjointCocycle_isOrthogonalCocycle hP M)

theorem isConstantBundleMap_codiffSelfDualSymbolAdjoint (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) :
    ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).cotangentTensor M.frameGeometry).IsConstantBundleMap (B.adjointCocycle.cotangentTensor M.frameGeometry) (principalSymbol (codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s))) := by
  intro a b x hx
  obtain ⟨-, -, -, h1, h2, -⟩ := transitionCovariance_holds.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)
  exact (principalSymbolEquivariance.codiffSymbol_equivariant (InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2) h1 h2).2.1.symm

theorem isConstantBundleMap_deformationSymbol (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) : (B.positiveFieldCocycle.cotangentTensor M.frameGeometry).IsConstantBundleMap B.negativeFieldCocycle (principalSymbol P.deformationSymbol) := by
  have hC : HasSmoothSectionCalculus := hasSmoothSectionCalculus
  rw [principalSymbol_deformationSymbol]
  exact isConstantBundleMap_orthogonalSumProd
    (isConstantBundleMap_comp ((hC M.frameGeometry B.positiveFieldCocycle B.positiveActionCocycle).hom_cotangentTensorMap (hC M.frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).hom_orthogonalSumFst)
      (hasEquivariantBundleMaps M B.adjointCocycle hP (adjointCocycle_isOrthogonalCocycle hP)).symbol_isConstantBundleMap)
    (isConstantBundleMap_neg (isConstantBundleMap_comp ((hC M.frameGeometry B.positiveFieldCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).hom_cotangentTensorMap
      (hC M.frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).hom_orthogonalSumSnd) (isConstantBundleMap_codiffSelfDualSymbolAdjoint hP M)))

theorem isConstantBundleMap_adjointDeformationSymbol (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) : (B.negativeFieldCocycle.cotangentTensor M.frameGeometry).IsConstantBundleMap B.positiveFieldCocycle (principalSymbol P.adjointDeformationSymbol) := by
  have hC : HasSmoothSectionCalculus := hasSmoothSectionCalculus
  rw [principalSymbol_adjointDeformationSymbol]
  exact isConstantBundleMap_orthogonalSumProd
    (isConstantBundleMap_comp ((hC M.frameGeometry B.negativeFieldCocycle B.negativeActionCocycle).hom_cotangentTensorMap (hC M.frameGeometry B.negativeActionCocycle B.cotangentAdjointCocycle).hom_orthogonalSumFst)
      (hasEquivariantBundleMaps M B.adjointCocycle hP (adjointCocycle_isOrthogonalCocycle hP)).adjointSymbol_isConstantBundleMap)
    (isConstantBundleMap_neg (isConstantBundleMap_comp ((hC M.frameGeometry B.negativeFieldCocycle B.cotangentAdjointCocycle).hom_cotangentTensorMap (hC M.frameGeometry B.negativeActionCocycle B.cotangentAdjointCocycle).hom_orthogonalSumSnd)
      (hasEquivariantBundleMaps M B.adjointCocycle hP (adjointCocycle_isOrthogonalCocycle hP)).codiffSelfDualSymbol_isConstantBundleMap))

theorem isMetricConnection_domainFiberConnection (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    B.positiveFieldCocycle.IsMetricConnection M.frameGeometry (fun a => P.domainFiberConnection (M.frame a) (A a)) := by
  have hCn : HasMetricConnectionCalculus := hasMetricConnectionCalculus
  have hMA := hasSmoothOperations M 0 hP
  exact ((hCn M.frameGeometry).2.2 B.positiveActionCocycle (fun a => P.positiveSpinorConnection (M.frame a) (A a)) (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))
    (fun a => (adjointConnection (A a)).orthogonalSum ((adjointConnection (A a)).selfDualTensor (M.frame a))) (positiveActionCocycle_isOrthogonalCocycle hP) (hMA.positiveSpinorConnection_isMetricConnection hA)).orthogonalSum_isMetricConnection
    (((hCn M.frameGeometry).2.2 B.adjointCocycle (fun a => adjointConnection (A a)) (B.selfDualCocycle B.adjointCocycle)
      (fun a => (adjointConnection (A a)).selfDualTensor (M.frame a)) (adjointCocycle_isOrthogonalCocycle hP) (hMA.adjointConnection_isMetricConnection hA)).orthogonalSum_isMetricConnection
      ((hasEquivariantBundleMaps M B.adjointCocycle hP (adjointCocycle_isOrthogonalCocycle hP)).selfDualTensor_isMetricConnection (hMA.adjointConnection_isMetricConnection hA)))

theorem isMetricConnection_targetFiberConnection (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    B.negativeFieldCocycle.IsMetricConnection M.frameGeometry (fun a => P.targetFiberConnection (M.frame a) (A a)) := by
  have hCn : HasMetricConnectionCalculus := hasMetricConnectionCalculus
  have hMA := hasSmoothOperations M 0 hP
  exact ((hCn M.frameGeometry).2.2 B.negativeActionCocycle (fun a => P.negativeSpinorConnection (M.frame a) (A a)) B.cotangentAdjointCocycle
    (fun a => (adjointConnection (A a)).cotangentTensor (M.frame a)) (negativeActionCocycle_isOrthogonalCocycle hP) (hMA.negativeSpinorConnection_isMetricConnection hA)).orthogonalSum_isMetricConnection
    ((hCn M.frameGeometry).2.2 B.adjointCocycle (fun a => adjointConnection (A a)) B.adjointCocycle (fun a => adjointConnection (A a)) (adjointCocycle_isOrthogonalCocycle hP)
      (hMA.adjointConnection_isMetricConnection hA)).cotangentTensor_isMetricConnection

theorem differentiableAt_of_contDiffOn_of_isOpen {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {U : Set RealFourSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem isSmoothSection_localDeformationOperator (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B.positiveFieldCocycle.IsSmoothSection u) : B.negativeFieldCocycle.IsSmoothSection (M.localDeformationOperator A u) := by
  have hd := (hasMetricConnectionCalculus M.frameGeometry).2.2 B.positiveFieldCocycle (fun a => P.domainFiberConnection (M.frame a) (A a)) B.negativeFieldCocycle
    (fun a => P.targetFiberConnection (M.frame a) (A a)) (positiveFieldCocycle_isOrthogonalCocycle hP M.frameGeometry) (isMetricConnection_domainFiberConnection hP M hA) |>.isSmoothSection_firstOrderOperator
    (isConstantBundleMap_deformationSymbol hP M) hu
  refine (hasSmoothSectionCalculus M.frameGeometry B.negativeFieldCocycle B.negativeFieldCocycle).isSmoothSection_congr hd fun a x hx => ?_
  exact (deformationOperatorLocalCalculus r s V P 0 hP).1 (M.frame a) (A a) (u a) x
    (differentiableAt_of_contDiffOn_of_isOpen (M.frame_isSmoothOn a).isOpen (hu.1 a) hx)

theorem isSmoothSection_localAdjointDeformationOperator (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    {u : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hu : B.negativeFieldCocycle.IsSmoothSection u) : B.positiveFieldCocycle.IsSmoothSection (M.localDeformationAdjoint A u) := by
  have hd := (hasMetricConnectionCalculus M.frameGeometry).2.2 B.negativeFieldCocycle (fun a => P.targetFiberConnection (M.frame a) (A a)) B.positiveFieldCocycle
    (fun a => P.domainFiberConnection (M.frame a) (A a)) (negativeFieldCocycle_isOrthogonalCocycle hP M) (isMetricConnection_targetFiberConnection hP M hA) |>.isSmoothSection_firstOrderOperator
    (isConstantBundleMap_adjointDeformationSymbol hP M) hu
  refine (hasSmoothSectionCalculus M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmoothSection_congr
    ((hasSmoothSectionCalculus M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmoothSection_neg hd) fun a x hx => ?_
  exact (deformationOperatorLocalCalculus r s V P 0 hP).2.1 (M.frame a) (A a) (u a) x
    (differentiableAt_of_contDiffOn_of_isOpen (M.frame_isSmoothOn a).isOpen (hu.1 a) hx)

theorem isSmoothSection_operatorPerturbation [Fact ExistsConnection] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))}
    (hα : B.cotangentAdjointCocycle.IsSmoothSection α) {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B.positiveFieldCocycle.IsSmoothSection u) :
    B.negativeFieldCocycle.IsSmoothSection fun a x => P.deformationOperatorPerturbation (α a x) (u a x) := by
  obtain ⟨A, hA⟩ := existsConnection_of_fact M hP
  have hA' : M.IsConnection fun a x => A a x + α a x := (hasSmoothOperations M 0 hP).isConnection_add_of_isSmoothSection hA hα
  have hC := hasSmoothSectionCalculus M.frameGeometry B.negativeFieldCocycle B.negativeFieldCocycle
  refine hC.isSmoothSection_congr (hC.isSmoothSection_sub (isSmoothSection_localDeformationOperator hP M hA' hu) (isSmoothSection_localDeformationOperator hP M hA hu)) fun a x _ => ?_
  have h := ((deformationOperatorLocalCalculus r s V P 0 hP).2.2.2.1 (M.frame a) (A a) (α a) x).2.1 (u a)
  show P.deformationOperatorPerturbation (α a x) (u a x) =
    P.unperturbedDeformationOperator (M.frame a) (fun y => A a y + α a y) (u a) x - P.unperturbedDeformationOperator (M.frame a) (A a) (u a) x
  rw [show (fun y => A a y + α a y) = A a + α a from rfl, h]
  abel

theorem isSmoothSection_adjointOperatorPerturbation [Fact ExistsConnection] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))}
    (hα : B.cotangentAdjointCocycle.IsSmoothSection α) {u : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hu : B.negativeFieldCocycle.IsSmoothSection u) :
    B.positiveFieldCocycle.IsSmoothSection fun a x => P.adjointOperatorPerturbation (α a x) (u a x) := by
  obtain ⟨A, hA⟩ := existsConnection_of_fact M hP
  have hA' : M.IsConnection fun a x => A a x + α a x := (hasSmoothOperations M 0 hP).isConnection_add_of_isSmoothSection hA hα
  have hC := hasSmoothSectionCalculus M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  refine hC.isSmoothSection_congr (hC.isSmoothSection_sub (isSmoothSection_localAdjointDeformationOperator hP M hA' hu) (isSmoothSection_localAdjointDeformationOperator hP M hA hu)) fun a x _ => ?_
  have h := ((deformationOperatorLocalCalculus r s V P 0 hP).2.2.2.1 (M.frame a) (A a) (α a) x).2.2 (u a)
  show P.adjointOperatorPerturbation (α a x) (u a x) =
    P.adjointChiralCodiffOperator (M.frame a) (fun y => A a y + α a y) (u a) x - P.adjointChiralCodiffOperator (M.frame a) (A a) (u a) x
  rw [show (fun y => A a y + α a y) = A a + α a from rfl, h]
  abel

end GlobalDeformationOperator
end MonopoleEquations
