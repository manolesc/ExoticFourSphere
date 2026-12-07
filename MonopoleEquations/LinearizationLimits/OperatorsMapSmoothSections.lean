import MonopoleEquations.LinearizationLimits.PointwiseOperatorAdmissibility
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open DeformationDomainOperators

theorem operators_mapSmoothSections [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact FieldEquationTransitionCovariance] [Fact RepresentationBracketIdentities] [Fact ConjImMatrixKernelSign] :
    SourcesAreSmoothSections := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP
  have hA := @Fact.out AtlasPropertiesHold _
  have hC := @Fact.out HasSmoothSectionCalculus _
  have hB := @Fact.out HasAssociatedBundleCocycles _
  have hT := @Fact.out FieldEquationTransitionCovariance _
  have hL := @Fact.out RepresentationBracketIdentities _
  have hK := @Fact.out ConjImMatrixKernelSign _
  refine ⟨fun o ho => ⟨fun B' h => linearBundleMap_isAdmissible_of_hasSameSpinTransitions o ho h, fun u hu => ?_, ?_, ?_⟩,
    fun w hw => ⟨fun B' h => operatorWord_isAdmissible_of_hasSameSpinTransitions w hw h, isAdmissible_and_subwords_closed_of_mem_subwords w hw⟩, mem_subwords_self, fun u v hu hv => ⟨?_, ?_⟩,
    fun b => ?_, ⟨momentMapQuadraticCLM P, actionQuadraticCLM P, fun u v => ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · have := isSmoothSection_linearMap_apply (isSmooth_pointwiseOperator hA o ho) (pointwiseOperator_comm_liftedTransition hA hT hK hP o ho) hu
    simpa only [pointwiseOperator_apply] using this
  · obtain ⟨C, hC'⟩ := exists_isNormBoundedBy_pointwiseOperator hA hC hB hP M.frameGeometry o ho
    exact ⟨pointwiseOperator P o, C, isSmooth_pointwiseOperator hA o ho, fun a x u => pointwiseOperator_apply o a x u, hC'⟩
  · intro a x g hg u
    rw [positiveGaugeAction_eq_deformationDomainTransition hP, positiveGaugeAction_eq_deformationDomainTransition hP, ← pointwiseOperator_apply, ← pointwiseOperator_apply, pointwiseOperator_comm_constantGauge hK hP o ho hg]
  · exact isSmoothSection_bilinearMap_apply (momentMapQuadraticCLM P) (fun a b x hx u v => momentMapPairing_deformationDomainTransition hT hP (B.liftedTransition_mem_unitary a b x hx) u v) hu hv
  · exact isSmoothSection_bilinearMap_apply (actionQuadraticCLM P) (fun a b x hx u v => infinitesimalActionPairing_deformationDomainTransition hL hP (norm_liftedTransition_fst_eq_one_and_mem_unitary hT hP a b x hx).2 u v) hu hv
  · refine ⟨fun a => contDiffOn_const, fun a c x hx => ?_⟩
    show circleFactorGeneratorElement b = B.positiveFieldCocycle a c x (circleFactorGeneratorElement b)
    rw [positiveFieldCocycle_eq_deformationDomainTransition, deformationDomainTransition_circleFactorGeneratorElement (norm_liftedTransition_fst_eq_one_and_mem_unitary hT hP a c x hx).2]
  · intro g hg u v
    have e1 : ∀ u v, momentMapQuadraticCLM P u v = momentMapPairing P u v := fun _ _ => rfl
    have e2 : ∀ u v, actionQuadraticCLM P u v = infinitesimalActionPairing P u v := fun _ _ => rfl
    simp only [e1, e2, positiveGaugeAction_eq_deformationDomainTransition hP]
    exact ⟨momentMapPairing_deformationDomainTransition hT hP (mk_one_one_mem_unitary hg) u v, infinitesimalActionPairing_deformationDomainTransition hL hP hg u v⟩
  · intro g hg b
    rw [positiveGaugeAction_eq_deformationDomainTransition hP]
    exact deformationDomainTransition_circleFactorGeneratorElement (P := P) (k := ((1, 1, g) : SpinGaugeMonoid r s)) hg b

instance instFactSourcesAreSmoothSections
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact FieldEquationTransitionCovariance] [Fact RepresentationBracketIdentities] [Fact ConjImMatrixKernelSign] :
    Fact SourcesAreSmoothSections := ⟨operators_mapSmoothSections⟩

end MonopoleEquations
