import MonopoleEquations.ConnectionsAndCurvature.ConnectionAffineStructure
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations.SmoothSectionOperators
open MonopoleEquations

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)

theorem isSmoothSection_fieldStrength (hG : GaugeConnectionIdentities) (hTE : FieldEquationTransitionCovariance) {A} (hA : M.IsConnection A) :
    ((B.adjointCocycle.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsSmoothSection fun a => fieldStrength (M.frame a) (A a) :=
  ⟨fun a => (hG.adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hA.smooth a)).2.1, fun a b x hx =>
    (hTE.fieldStrength_transition (M.isTransition a b) (hA.smooth b) (hA.eq_transitionPotential a b) x hx).1⟩

theorem isSmoothSection_selfDualFieldStrength (hG : GaugeConnectionIdentities) (hTE : FieldEquationTransitionCovariance) {A} (hA : M.IsConnection A) :
    (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a => selfDualFieldStrength (M.frame a) (A a) :=
  ⟨fun a => (selfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff.comp_contDiffOn (hG.adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hA.smooth a)).2.1,
    fun a b x hx => (hTE.fieldStrength_transition (M.isTransition a b) (hA.smooth b) (hA.eq_transitionPotential a b) x hx).2.1⟩

theorem isSmoothSection_antiSelfDualFieldStrength (hG : GaugeConnectionIdentities) (hTE : FieldEquationTransitionCovariance) {A} (hA : M.IsConnection A) :
    (B.antiSelfDualCocycle B.adjointCocycle).IsSmoothSection fun a => antiSelfDualFieldStrength (M.frame a) (A a) :=
  ⟨fun a => (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff.comp_contDiffOn (hG.adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hA.smooth a)).2.1,
    fun a b x hx => (hTE.fieldStrength_transition (M.isTransition a b) (hA.smooth b) (hA.eq_transitionPotential a b) x hx).2.2.1⟩

theorem isContinuous_topologicalChargeDensity (hG : GaugeConnectionIdentities) (hTE : FieldEquationTransitionCovariance) {A} (hA : M.IsConnection A) (f : GaugeFactor r s) :
    𝒜.IsContinuous fun a x => topologicalChargeDensity f (MonopoleEquations.fieldStrength (M.frame a) (A a) x) :=
  ⟨fun a b x hx => (hTE.fieldStrength_transition (M.isTransition a b) (hA.smooth b) (hA.eq_transitionPotential a b) x hx).2.2.2.1 f,
    fun a => (continuous_topologicalChargeDensity f).comp_continuousOn
      (hG.adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hA.smooth a)).2.1.continuousOn⟩

theorem isContinuous_factorNormSq_of_selfDual (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) {w} (hw : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection w) (f : GaugeFactor r s) :
    𝒜.IsContinuous fun a x => factorNormSq f (w a x) :=
  ⟨fun a b x hx => by
    have hn := hTE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)
    show factorNormSq f (w a x) = factorNormSq f (w b (𝒜.transition a b x))
    rw [hw.2 a b x hx]
    exact factorNormSq_selfDualTensorMap hn.2.2.2.1 hn.2.2.2.2.2.1 f _,
    fun a => (continuous_factorNormSq f).comp_continuousOn (hw.1 a).continuousOn⟩

theorem isContinuous_factorNormSq_of_antiSelfDual (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) {w} (hw : (B.antiSelfDualCocycle B.adjointCocycle).IsSmoothSection w) (f : GaugeFactor r s) :
    𝒜.IsContinuous fun a x => factorNormSq f (w a x) :=
  ⟨fun a b x hx => by
    have hn := hTE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)
    show factorNormSq f (w a x) = factorNormSq f (w b (𝒜.transition a b x))
    rw [hw.2 a b x hx]
    exact factorNormSq_selfDualTensorMap hn.2.2.2.2.1 hn.2.2.2.2.2.1 f _,
    fun a => (continuous_factorNormSq f).comp_continuousOn (hw.1 a).continuousOn⟩

theorem isSmoothSection_chiralOperator (hP : P.IsQuaternionicUnitary) (hB : HasAssociatedBundleCocycles) (hH : HasEquivariantBundleMaps) (hC : HasMetricConnectionCalculus) (hG : GaugeConnectionIdentities)
    (hT : ConnectionTransitionCovariance) {A u} (hA : M.IsConnection A) (hu : B.positiveActionCocycle.IsSmoothSection u) :
    B.negativeActionCocycle.IsSmoothSection fun a => P.chiralOperator (M.frame a) (A a) (u a) := by
  have hb := hB (B := B) B.adjointCocycle hP
  exact ((hC M.frameGeometry).2.2 B.positiveActionCocycle _ B.negativeActionCocycle (fun a => P.negativeSpinorConnection (M.frame a) (A a)) hb.positiveActionCocycle_isOrthogonalCocycle
    (isMetricConnection_positiveSpinorConnection M hP hG hT hA)).isSmoothSection_firstOrderOperator (hH M B.adjointCocycle hP hb.adjointCocycle_isOrthogonalCocycle).symbol_isConstantBundleMap hu

theorem isSmoothSection_chiralOperatorAdjoint (hP : P.IsQuaternionicUnitary) (hCo : HasSmoothSectionCalculus) (hB : HasAssociatedBundleCocycles) (hH : HasEquivariantBundleMaps) (hC : HasMetricConnectionCalculus)
    (hG : GaugeConnectionIdentities) (hT : ConnectionTransitionCovariance) {A u} (hA : M.IsConnection A) (hu : B.negativeActionCocycle.IsSmoothSection u) :
    B.positiveActionCocycle.IsSmoothSection fun a => P.chiralOperatorAdjoint (M.frame a) (A a) (u a) := by
  have hb := hB (B := B) B.adjointCocycle hP
  have h := ((hC M.frameGeometry).2.2 B.negativeActionCocycle _ B.positiveActionCocycle (fun a => P.positiveSpinorConnection (M.frame a) (A a)) hb.negativeActionCocycle_isOrthogonalCocycle
    (isMetricConnection_negativeSpinorConnection M hP hG hT hA)).isSmoothSection_firstOrderOperator (hH M B.adjointCocycle hP hb.adjointCocycle_isOrthogonalCocycle).adjointSymbol_isConstantBundleMap hu
  exact (hCo M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_neg h

end MonopoleEquations.SmoothSectionOperators
