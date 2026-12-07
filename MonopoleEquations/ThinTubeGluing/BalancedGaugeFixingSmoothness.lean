import MonopoleEquations.ThinTubeGluing.BalancedGaugeCondition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem adjointCocycle_isConstantBundleMap_couplingScale (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (t : GaugeFactor 2 2 → ℝ) : B.adjointCocycle.IsConstantBundleMap B.adjointCocycle (InfinitesimalGaugeAlgebra.couplingScale t) := by
  intro a b x _
  ext1 ξ
  simp [LiftedPrincipalBundle.adjointCocycle, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

theorem adjointCocycle_isConstantBundleMap_invCouplingScale (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) : B.adjointCocycle.IsConstantBundleMap B.adjointCocycle invCouplingScale := adjointCocycle_isConstantBundleMap_couplingScale B invCoupling

theorem adjointCocycle_isConstantBundleMap_oneSubTwoCouplingScale (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) : B.adjointCocycle.IsConstantBundleMap B.adjointCocycle oneSubTwoCouplingScale := by
  intro a b x _
  ext1 ξ
  simp [LiftedPrincipalBundle.adjointCocycle, oneSubTwoCouplingScale, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

theorem adjointCocycle_isOrthogonalCocycle (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) : B.adjointCocycle.IsOrthogonalCocycle := ((@Fact.out HasAssociatedBundleCocycles _) (B := B) B.adjointCocycle bifundamentalDoubletFirstRep_isQuaternionicUnitary).adjointCocycle_isOrthogonalCocycle
theorem configCocycle_isOrthogonalCocycle (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) : B.configCocycle.IsOrthogonalCocycle := ((@Fact.out BundleCocyclesOrthogonal _) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary B).1
theorem frameGeometry_integralProperties (M : CompatibleMetric B) : M.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
theorem hasSmoothGaugeOperations_firstRepCouplings (M : CompatibleMetric B) : M.HasSmoothGaugeOperations firstRepCouplings := (@Fact.out HasSmoothOperations _) M firstRepCouplings bifundamentalDoubletFirstRep_isQuaternionicUnitary
theorem transitionCocycle_smoothSectionCalculus {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (G : OrthonormalFrameMetric 𝒜)
    (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') : TransitionCocycle.SmoothSectionCalculus G κ κ' := (@Fact.out HasSmoothSectionCalculus _) G κ κ'

theorem isSmoothSection_invCouplingScale (M : CompatibleMetric B) {ξ : 𝒜.LocalFamily GaugeAlgebra} (h : B.adjointCocycle.IsSmoothSection ξ) : B.adjointCocycle.IsSmoothSection fun a x => invCouplingScale (ξ a x) :=
  (transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_map (adjointCocycle_isConstantBundleMap_invCouplingScale B) h

theorem isSmoothSection_fst (M : CompatibleMetric B) {v : 𝒜.LocalFamily FieldSpace} (h : B.configCocycle.IsSmoothSection v) : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection fun a x => (v a x).fst :=
  (transitionCocycle_smoothSectionCalculus M.frameGeometry B.configCocycle (B.adjointCocycle.cotangentTensor M.frameGeometry)).isSmoothSection_map (transitionCocycle_smoothSectionCalculus M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle).hom_orthogonalSumFst h

theorem isSmoothSection_snd (M : CompatibleMetric B) {v : 𝒜.LocalFamily FieldSpace} (h : B.configCocycle.IsSmoothSection v) : B.positiveActionCocycle.IsSmoothSection fun a x => (v a x).snd :=
  (transitionCocycle_smoothSectionCalculus M.frameGeometry B.configCocycle B.positiveActionCocycle).isSmoothSection_map (transitionCocycle_smoothSectionCalculus M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle).hom_orthogonalSumSnd h

theorem isSmoothSection_balancedWeight (M : CompatibleMetric B) {v : 𝒜.LocalFamily FieldSpace} (h : B.configCocycle.IsSmoothSection v) : B.configCocycle.IsSmoothSection fun a x => balancedWeight (v a x) := by
  have h1 := (transitionCocycle_smoothSectionCalculus M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) (B.adjointCocycle.cotangentTensor M.frameGeometry)).isSmoothSection_map
    ((transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).hom_cotangentTensorMap (adjointCocycle_isConstantBundleMap_invCouplingScale B)) (isSmoothSection_fst M h)
  have h2 := (transitionCocycle_smoothSectionCalculus M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_smul (f := fun _ _ => (2 : ℝ)) (fun _ _ _ _ => rfl)
    (fun _ => contDiffOn_const) (isSmoothSection_snd M h)
  exact (transitionCocycle_smoothSectionCalculus M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle).isSmoothSection_pair h1 h2

theorem isSmoothSection_infinitesimalGaugeAction (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) {ξ : 𝒜.LocalFamily GaugeAlgebra} (h : B.adjointCocycle.IsSmoothSection ξ) :
    B.configCocycle.IsSmoothSection fun a x => infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x :=
  (hasSmoothGaugeOperations_firstRepCouplings M).isSmoothSection_infinitesimalGaugeAction hz h

theorem isSmoothSection_balancedGaugeCondition (M : CompatibleMetric B) {z : Configuration 𝒜 2 2 RepresentationSpace} (hz : M.IsSmoothConfiguration z) {v : 𝒜.LocalFamily FieldSpace} (h : B.configCocycle.IsSmoothSection v) :
    B.adjointCocycle.IsSmoothSection fun a x => balancedGaugeCondition (M.frame a) (z.toFields a) (v a) x := by
  have e : (fun a x => balancedGaugeCondition (M.frame a) (z.toFields a) (v a) x) = fun a x =>
      (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings (M.frame a) (z.potential a) (z.matterField a) (v a) x).fst.fst + oneSubTwoCouplingScale (bifundamentalDoubletFirstRep.infinitesimalActionDual (z.matterField a x) (v a x).snd) := by
    funext a x; rw [balancedGaugeCondition_eq_deformationOperator_add]; simp [zeroOrderGaugeFixing]; rfl
  rw [e]
  have hd := (hasSmoothGaugeOperations_firstRepCouplings M).isSmoothSection_deformationOperator hz h
  have h1 := (transitionCocycle_smoothSectionCalculus M.frameGeometry ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).isSmoothSection_map
    (transitionCocycle_smoothSectionCalculus M.frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) B.negativeActionCocycle).hom_orthogonalSumFst hd
  have h2 := (transitionCocycle_smoothSectionCalculus M.frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) B.adjointCocycle).isSmoothSection_map
    (transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle (B.selfDualCocycle B.adjointCocycle)).hom_orthogonalSumFst h1
  have h3 := (transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_map (adjointCocycle_isConstantBundleMap_oneSubTwoCouplingScale B) ((hasSmoothGaugeOperations_firstRepCouplings M).isSmoothSection_infinitesimalActionDual hz.isSmoothSection (isSmoothSection_snd M h))
  exact (transitionCocycle_smoothSectionCalculus M.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_add h2 h3

end
end MonopoleEquations.BalancedGaugeFixing
