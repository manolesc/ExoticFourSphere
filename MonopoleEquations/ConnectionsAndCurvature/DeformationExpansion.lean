import MonopoleEquations.ConnectionsAndCurvature.DeformationTermsAdditivity
import MonopoleEquations.ConnectionsAndCurvature.InfinitesimalGaugeActionDivergence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations

theorem deformationExpansion_holds [Fact FieldStrengthIdentities] [Fact GaugeConnectionIdentities] [Fact BilinearProductRule] [Fact CurvatureIdentities]
    [Fact CodiffSelfDualIdentities] : DeformationExpansion where
  equations_add_eq_linear_add_quadratic := fun t _ _ _ _ _ _ h hA ha hΦ hφ =>
    ⟨DeformationComplexExpansion.curvatureResidual_add _ h (Fact.out : FieldStrengthIdentities) (Fact.out : CodiffSelfDualIdentities) t hA ha,
      DeformationComplexExpansion.chiralOperator_add _ t hΦ hφ⟩
  deformationOperator_comp_infinitesimalGaugeAction := fun t _ _ _ _ _ h he hA hΦ hξ x hx =>
    ⟨fun a => DeformationComplexExpansion.deformationOperator_infinitesimalGaugeAction_fst_snd _ h (Fact.out : CurvatureIdentities) (Fact.out : GaugeConnectionIdentities)
        (Fact.out : CodiffSelfDualIdentities) t he hA hξ hx a,
      DeformationComplexExpansion.deformationOperator_infinitesimalGaugeAction_snd _ h (Fact.out : BilinearProductRule) (Fact.out : GaugeConnectionIdentities) t he hΦ hξ hx,
      DeformationComplexExpansion.deformationOperator_infinitesimalGaugeAction_fst_fst _ (Fact.out : CodiffSelfDualIdentities) t⟩
  inner_infinitesimalGaugeAction_add_inner_eq_neg_divergence := fun t _ _ _ _ _ _ hξ hu => DeformationComplexExpansion.inner_infinitesimalGaugeAction_add_eq_neg_divergence _ (Fact.out : CodiffSelfDualIdentities) t hξ hu
  deformationOperator_eq_firstOrderOperator_add := fun t _ _ _ _ _ hu => DeformationComplexExpansion.deformationOperator_eq_firstOrderOperator_add _ t hu

instance instFactDeformationExpansion
    [Fact FieldStrengthIdentities] [Fact GaugeConnectionIdentities] [Fact BilinearProductRule] [Fact CurvatureIdentities] [Fact CodiffSelfDualIdentities] :
    Fact DeformationExpansion := ⟨deformationExpansion_holds⟩

end MonopoleEquations
