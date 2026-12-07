import MonopoleEquations.LinearizationLimits.DeformationOperatorBundleStructure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GlobalDeformationOperator
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps] [Fact DeformationOperatorLocalCalculus]
  [Fact PrincipalSymbolEquivariance] [Fact FieldEquationTransitionCovariance] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities]

theorem integralPropertiesHold : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
theorem integrationByPartsIdentities : IntegrationByPartsIdentities := @Fact.out IntegrationByPartsIdentities _

theorem l2Inner_localDeformationOperator (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} {χ : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hu : B.positiveFieldCocycle.IsSmoothSection u) (hχ : B.negativeFieldCocycle.IsSmoothSection χ) :
    M.l2Inner (M.localDeformationOperator A u) χ = M.l2Inner u (M.localDeformationAdjoint A χ) := by
  have hG := integralPropertiesHold M.frameGeometry
  have hD := deformationOperatorLocalCalculus r s V P 0 hP
  have h3 := (integrationByPartsIdentities M.frameGeometry B.positiveFieldCocycle (fun a => P.domainFiberConnection (M.frame a) (A a)) (positiveFieldCocycle_isOrthogonalCocycle hP M.frameGeometry)
    (isMetricConnection_domainFiberConnection hP M hA)).2.2 B.negativeFieldCocycle (fun a => P.targetFiberConnection (M.frame a) (A a)) P.deformationSymbol P.adjointDeformationSymbol (negativeFieldCocycle_isOrthogonalCocycle hP M)
    (isMetricConnection_targetFiberConnection hP M hA) (isConstantBundleMap_deformationSymbol hP M)
    (fun a => (hD.2.2.1 (M.frame a) (𝒜.chartTarget a) (A a) (M.frame_isSmoothOn a) (hA.smooth a)).1) u χ hu hχ
  have e1 : M.l2Inner (M.localDeformationOperator A u) χ = M.frameGeometry.integral fun a x =>
      ⟪covariantFirstOrderOperator (M.frameGeometry.frame a) (P.domainFiberConnection (M.frame a) (A a)) P.deformationSymbol (u a) x, χ a x⟫ := by
    refine hG.integral_congr fun a x hx => ?_
    show ⟪P.unperturbedDeformationOperator (M.frame a) (A a) (u a) x, χ a x⟫ = _
    rw [hD.1 (M.frame a) (A a) (u a) x (differentiableAt_of_contDiffOn_of_isOpen (M.frame_isSmoothOn a).isOpen (hu.1 a) hx)]
    rfl
  have e2 : M.l2Inner u (M.localDeformationAdjoint A χ) = M.frameGeometry.integral fun a x =>
      (-1) * ⟪u a x, covariantFirstOrderOperator (M.frameGeometry.frame a) (P.targetFiberConnection (M.frame a) (A a)) P.adjointDeformationSymbol (χ a) x⟫ := by
    refine hG.integral_congr fun a x hx => ?_
    show ⟪u a x, P.adjointChiralCodiffOperator (M.frame a) (A a) (χ a) x⟫ = _
    rw [hD.2.1 (M.frame a) (A a) (χ a) x (differentiableAt_of_contDiffOn_of_isOpen (M.frame_isSmoothOn a).isOpen (hχ.1 a) hx), inner_neg_right]
    simp only [neg_one_mul]
    rfl
  rw [e1, e2, h3, hG.integral_const_mul]
  ring

end GlobalDeformationOperator
open GlobalDeformationOperator

theorem deformationOperatorGlobalProperties [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps]
    [Fact IntegrationByPartsIdentities] [Fact DeformationOperatorLocalCalculus] [Fact PrincipalSymbolEquivariance] [Fact FieldEquationTransitionCovariance] [Fact IntegralPropertiesHold] [Fact ExistsConnection] :
    DeformationOperatorGlobalProperties := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP
  have hC : HasSmoothSectionCalculus := hasSmoothSectionCalculus
  refine ⟨positiveFieldCocycle_isOrthogonalCocycle hP M.frameGeometry, negativeFieldCocycle_isOrthogonalCocycle hP M, cotangentAdjointCocycle_isOrthogonalCocycle hP M,
    fun α hα => ⟨fun u hu => isSmoothSection_operatorPerturbation hP M hα hu, fun u hu => isSmoothSection_adjointOperatorPerturbation hP M hα hu⟩,
    fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_,
    fun A hA => ⟨isMetricConnection_domainFiberConnection hP M hA, isMetricConnection_targetFiberConnection hP M hA, fun u hu => isSmoothSection_localDeformationOperator hP M hA hu,
      fun u hu => isSmoothSection_localAdjointDeformationOperator hP M hA hu, fun u χ hu hχ => l2Inner_localDeformationOperator hP M hA hu hχ⟩⟩
  · exact (isSmoothSection_orthogonalSum_iff hC M.frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) u).trans
      (and_congr Iff.rfl (isSmoothSection_orthogonalSum_iff hC M.frameGeometry B.adjointCocycle (B.selfDualCocycle B.adjointCocycle) fun a x => (u a x).snd))
  · exact isSmoothSection_orthogonalSum_iff hC M.frameGeometry B.negativeActionCocycle B.cotangentAdjointCocycle u
  · exact isSmoothSection_orthogonalSum_iff hC M.frameGeometry B.cotangentAdjointCocycle B.positiveActionCocycle u
  · exact isSmoothSection_orthogonalSum_iff hC M.frameGeometry (B.selfDualCocycle B.adjointCocycle) B.negativeActionCocycle u

instance instFactDeformationOperatorGlobalProperties
    [Fact HasAssociatedBundleCocycles] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps]
    [Fact IntegrationByPartsIdentities] [Fact DeformationOperatorLocalCalculus] [Fact PrincipalSymbolEquivariance] [Fact FieldEquationTransitionCovariance] [Fact IntegralPropertiesHold] [Fact ExistsConnection] :
    Fact DeformationOperatorGlobalProperties := ⟨deformationOperatorGlobalProperties⟩

end MonopoleEquations
