import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations

theorem solutionTraceSecondDerivNormSqIdentity_holds [Fact SpinorSecondOrderCurvatureIdentities] : SolutionTraceSecondDerivNormSqIdentity := by
  intro r s V _ _ _ P t e U η A Φ hP he hs x hx
  have h := ((Fact.out : SpinorSecondOrderCurvatureIdentities).divCovariantDeriv_of_isSolutionOn hP he hs x hx).2
  have hc : ⟪P.imQuaternionTensorAction (fun b => η x b) (Φ x), Φ x⟫ = ∑ a, ⟪η x a, P.momentMap (Φ x) a⟫ :=
    QuaternionicRepresentation.inner_imQuaternionTensorAction P _ _ _
  rw [h, hc]
  ring

instance instFactSolutionTraceSecondDerivNormSqIdentity [Fact SpinorSecondOrderCurvatureIdentities] : Fact SolutionTraceSecondDerivNormSqIdentity :=
  ⟨solutionTraceSecondDerivNormSqIdentity_holds⟩

end MonopoleEquations
