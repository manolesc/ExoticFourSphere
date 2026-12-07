import MonopoleEquations.ConnectionsAndCurvature.DeformationOperatorSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations

theorem hasSmoothOperations_of_bundle_transitions [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps]
    [Fact ConnectionTransitionCovariance] [Fact GaugeConnectionIdentities] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact PrincipalSymbolEquivariance] :
    HasSmoothOperations := by
  intro X _ _ _ _ _ r s V _ _ _ P 𝒜 B M t hP
  have hAt : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hCo : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hC : HasMetricConnectionCalculus := @Fact.out HasMetricConnectionCalculus _
  have hB : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hH : HasEquivariantBundleMaps := @Fact.out HasEquivariantBundleMaps _
  have hT : ConnectionTransitionCovariance := @Fact.out ConnectionTransitionCovariance _
  have hG : GaugeConnectionIdentities := @Fact.out GaugeConnectionIdentities _
  have hTE : FieldEquationTransitionCovariance := @Fact.out FieldEquationTransitionCovariance _
  have hTC : TransitionGroupoidLaws := @Fact.out TransitionGroupoidLaws _
  have hS : PrincipalSymbolEquivariance := @Fact.out PrincipalSymbolEquivariance _
  exact
    { positiveSpinorConnection_isMetricConnection := fun hA => SmoothSectionOperators.isMetricConnection_positiveSpinorConnection M hP hG hT hA
      negativeSpinorConnection_isMetricConnection := fun hA => SmoothSectionOperators.isMetricConnection_negativeSpinorConnection M hP hG hT hA
      adjointConnection_isMetricConnection := fun hA => SmoothSectionOperators.isMetricConnection_adjointConnection M hP hG hT hA
      isSmoothSection_sub_of_isConnection := fun hA hA' => SmoothSectionOperators.isSmoothSection_sub_of_isConnection M hTC hA hA'
      isConnection_add_of_isSmoothSection := fun hA hu => SmoothSectionOperators.isConnection_add M hTC hA hu
      isConnection_congr := fun hA h => SmoothSectionOperators.isConnection_congr M hAt hA h
      isSmoothSection_fieldStrength := fun hA => SmoothSectionOperators.isSmoothSection_fieldStrength M hG hTE hA
      isSmoothSection_selfDualFieldStrength := fun hA => SmoothSectionOperators.isSmoothSection_selfDualFieldStrength M hG hTE hA
      isSmoothSection_antiSelfDualFieldStrength := fun hA => SmoothSectionOperators.isSmoothSection_antiSelfDualFieldStrength M hG hTE hA
      isContinuous_topologicalChargeDensity := fun hA f => SmoothSectionOperators.isContinuous_topologicalChargeDensity M hG hTE hA f
      isContinuous_factorNormSq_of_selfDual := fun hw f => SmoothSectionOperators.isContinuous_factorNormSq_of_selfDual hP hTE hw f
      isContinuous_factorNormSq_of_antiSelfDual := fun hw f => SmoothSectionOperators.isContinuous_factorNormSq_of_antiSelfDual hP hTE hw f
      isSmoothSection_chiralOperator := fun hA hu => SmoothSectionOperators.isSmoothSection_chiralOperator M hP hB hH hC hG hT hA hu
      isSmoothSection_chiralSpinorDeriv := fun hA hu => SmoothSectionOperators.isSmoothSection_chiralOperatorAdjoint M hP hCo hB hH hC hG hT hA hu
      isSmoothSection_scaledMomentMap := fun hu hv => SmoothSectionOperators.isSmoothSection_scaledMomentMap hP hG hTE t hu hv
      isSmoothSection_infinitesimalActionDual := fun hu hv => SmoothSectionOperators.isSmoothSection_infinitesimalActionDual hP hG hS hu hv
      smooth_weightedMomentMapNormSq := fun hu => SmoothSectionOperators.isContinuous_weightedMomentMapNormSq hP hTE t hu
      isSmoothSection_imQuaternionTensorAction := fun hw hu => SmoothSectionOperators.isSmoothSection_imQuaternionTensorAction hP hG hTE hw hu
      isSmoothSection_curvatureResidual := fun hc => SmoothSectionOperators.isSmoothSection_curvatureResidual M hP hCo hG hTE t hc
      isSmoothSection_infinitesimalGaugeAction := fun hc hξ => SmoothSectionOperators.isSmoothSection_infinitesimalGaugeAction M hP hCo hB hC hG hT hTE hc hξ
      deformation_zero := fun hΦ hu => SmoothSectionOperators.isSmoothSection_zerothOrderDeformation M hP hG hS t hΦ hu
      isSmoothSection_deformationOperator := fun hc hu => SmoothSectionOperators.isSmoothSection_deformationOperator M hP hCo hB hH hC hG hT hS t hc hu
      isSolution_congr := fun h hη hA hΦ => SmoothSectionOperators.isSolution_congr M hAt hCo h hη hA hΦ }

instance instFactHasSmoothOperations
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps]
    [Fact ConnectionTransitionCovariance] [Fact GaugeConnectionIdentities] [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact PrincipalSymbolEquivariance] :
    Fact HasSmoothOperations := ⟨hasSmoothOperations_of_bundle_transitions⟩

end MonopoleEquations
