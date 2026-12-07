import MonopoleEquations.ConnectionsAndCurvature.FieldStrengthSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations.SmoothSectionOperators
open MonopoleEquations

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)

theorem isSmoothSection_scaledMomentMap (hP : P.IsQuaternionicUnitary) (hG : GaugeConnectionIdentities) (hTE : FieldEquationTransitionCovariance) (t : GaugeFactor r s → ℝ) {u v}
    (hu : B.positiveActionCocycle.IsSmoothSection u) (hv : B.positiveActionCocycle.IsSmoothSection v) :
    (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a x => P.scaledMomentMap t (u a x) (v a x) := by
  obtain ⟨β, hβ, -⟩ := (hG.isParallelBilinear_maps (P := P) Frame.flat Set.univ 0 hP).2.2.1 t
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · have h := contDiffOn_bilinear_apply β (hu.1 a) (hv.1 a)
    simp only [hβ] at h
    exact h
  · show P.scaledMomentMap t (u a x) (v a x) = _
    rw [hu.2 a b x hx, hv.2 a b x hx]
    exact (hTE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)).2.2.2.2.2.2.2 t _ _

theorem isSmoothSection_infinitesimalActionDual (hP : P.IsQuaternionicUnitary) (hG : GaugeConnectionIdentities) (hS : PrincipalSymbolEquivariance) {u v}
    (hu : B.positiveActionCocycle.IsSmoothSection u) (hv : B.positiveActionCocycle.IsSmoothSection v) :
    B.adjointCocycle.IsSmoothSection fun a x => P.infinitesimalActionDual (u a x) (v a x) := by
  obtain ⟨β, hβ, -⟩ := (hG.isParallelBilinear_maps (P := P) Frame.flat Set.univ 0 hP).2.2.2.1
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · have h := contDiffOn_bilinear_apply β (hu.1 a) (hv.1 a)
    simp only [hβ] at h
    exact h
  · show P.infinitesimalActionDual (u a x) (v a x) = _
    rw [hu.2 a b x hx, hv.2 a b x hx]
    exact infinitesimalActionDual_positiveAction hS hP (B.liftedTransition_mem_unitary a b x hx) _ _

theorem isContinuous_weightedMomentMapNormSq (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) (t : GaugeFactor r s → ℝ) {u} (hu : B.positiveActionCocycle.IsSmoothSection u) :
    𝒜.IsContinuous fun a x => P.weightedMomentMapNormSq t (u a x) :=
  ⟨fun a b x hx => by
    show P.weightedMomentMapNormSq t (u a x) = P.weightedMomentMapNormSq t (u b (𝒜.transition a b x))
    rw [hu.2 a b x hx]
    exact (hTE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)).2.2.2.2.2.2.1 t _,
    fun a => (P.contDiff_weightedMomentMapNormSq t).continuous.comp_continuousOn (hu.1 a).continuousOn⟩

theorem isSmoothSection_imQuaternionTensorAction (hP : P.IsQuaternionicUnitary) (hG : GaugeConnectionIdentities) (hTE : FieldEquationTransitionCovariance) {w u}
    (hw : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection w) (hu : B.positiveActionCocycle.IsSmoothSection u) :
    B.positiveActionCocycle.IsSmoothSection fun a x => P.imQuaternionTensorAction (fun b => w a x b) (u a x) := by
  obtain ⟨β, hβ, -⟩ := (hG.isParallelBilinear_maps (P := P) Frame.flat Set.univ 0 hP).2.2.2.2.1
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · have h := contDiffOn_bilinear_apply β (hw.1 a) (hu.1 a)
    simp only [hβ] at h
    exact h
  · have hn := hTE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)
    show P.imQuaternionTensorAction (fun c => w a x c) (u a x) = _
    rw [hw.2 a b x hx, hu.2 a b x hx]
    exact imQuaternionTensorAction_equivariant hP hn.2.2.2.1 hn.2.2.2.2.2.1 _ _

theorem isSmoothSection_infinitesimalAction (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) {ξ u} (hξ : B.adjointCocycle.IsSmoothSection ξ) (hu : B.positiveActionCocycle.IsSmoothSection u) :
    B.positiveActionCocycle.IsSmoothSection fun a x => P.infinitesimalAction (ξ a x) (u a x) := by
  refine ⟨fun a => contDiffOn_bilinear_apply P.infinitesimalAction (hξ.1 a) (hu.1 a), fun a b x hx => ?_⟩
  have hg : (B.liftedTransition a b x).2.2 ∈ unitary (GaugeAmbientAlgebra r s) := (hTE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)).2.2.2.2.2.1
  show P.infinitesimalAction (ξ a x) (u a x) = _
  rw [hξ.2 a b x hx, hu.2 a b x hx]
  exact infinitesimalAction_equivariant hP hg _ _

theorem isSmoothSection_curvatureResidual (hP : P.IsQuaternionicUnitary) (hCo : HasSmoothSectionCalculus) (hG : GaugeConnectionIdentities) (hTE : FieldEquationTransitionCovariance)
    (t : GaugeFactor r s → ℝ) {c : Configuration 𝒜 r s V} (hc : M.IsSmoothConfiguration c) :
    (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a => P.curvatureResidual t (M.frame a) (c.potential a) (c.matterField a) :=
  (hCo M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (B.selfDualCocycle B.adjointCocycle)).isSmoothSection_sub (isSmoothSection_selfDualFieldStrength M hG hTE hc.isConnection)
    (isSmoothSection_scaledMomentMap hP hG hTE t hc.isSmoothSection hc.isSmoothSection)

theorem isSmoothSection_infinitesimalGaugeAction (hP : P.IsQuaternionicUnitary) (hCo : HasSmoothSectionCalculus) (hB : HasAssociatedBundleCocycles) (hC : HasMetricConnectionCalculus) (hG : GaugeConnectionIdentities)
    (hT : ConnectionTransitionCovariance) (hTE : FieldEquationTransitionCovariance) {c : Configuration 𝒜 r s V} {ξ} (hc : M.IsSmoothConfiguration c)
    (hξ : B.adjointCocycle.IsSmoothSection ξ) : ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle).IsSmoothSection fun a =>
      P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a) := by
  have hb := hB (B := B) B.adjointCocycle hP
  have h1 := ((hC M.frameGeometry).2.2 B.adjointCocycle _ B.adjointCocycle (fun a => MonopoleEquations.adjointConnection (c.potential a)) hb.adjointCocycle_isOrthogonalCocycle
    (isMetricConnection_adjointConnection M hP hG hT hc.isConnection)).isSmoothSection_covariantDeriv hξ
  have h2 := (hCo M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle).isSmoothSection_neg h1
  exact (hCo M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle).isSmoothSection_pair h2 (isSmoothSection_infinitesimalAction hP hTE hξ hc.isSmoothSection)

end MonopoleEquations.SmoothSectionOperators
