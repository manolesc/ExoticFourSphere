import MonopoleEquations.ProductDecompositionDegree.PositivePassiveActionCommute
import MonopoleEquations.ProductDecompositionDegree.NegativePassiveActionCommute
import MonopoleEquations.ProductDecompositionDegree.ProjectionGaugeActionBilinear
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PassiveActionComplexLinearity

theorem restrict_comp_projection_comp_include_act_comm {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁}
    {Q : QuaternionicRepresentation r s W} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}
    (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (π1 : V →L[ℝ] V) (hbl : ∀ g, π1 * P.groupAction g = P.groupAction g * π1)
    (h5 : ∀ g v, ρ (P.groupAction g v) = P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ v)) (h : GaugeAmbientAlgebra r s₁) (v : V₁) :
    (ρ ∘L π1 ∘L ι) (P₁.groupAction h v) = P₁.groupAction h ((ρ ∘L π1 ∘L ι) v) := by
  obtain ⟨g, rfl⟩ := exists_restrict_eq_of_injective (r := r) hpas.isSubrepresentation_base.injective_factorIndex h
  show ρ (π1 (ι (P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) v))) = P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ (π1 (ι v)))
  rw [← hpas.isSubrepresentation_base.groupAction_incl, ← h5]
  exact congrArg ρ (DFunLike.congr_fun (hbl g) (ι v))

end PassiveActionComplexLinearity
open PassiveActionComplexLinearity

set_option maxHeartbeats 1600000 in
theorem gaugeCovariance [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ScaledSystemValid] [Fact PassiveBlockFibreAlgebra] : ComponentComplexEquivariant := by
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD
  have hpas := hS.isSplitWithCircleFactor
  obtain ⟨-, -, -, -, h5, -⟩ :=
    (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hpas
  have hV : S.realization.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V S.jointRepresentation hpas.isQuaternionicUnitary.1 S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  have hV₁ : S.reducedRealization.scaledSystem.IsAdmissible :=
    (Fact.out : ScaledSystemValid) X 𝒜 r s₁ V₁ S.reducedRep hpas.isQuaternionicUnitary.2.1 S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric
  refine ⟨fun g => ?_, ?_⟩
  · have hsa : ∀ u, ∃ z, Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) z) = (0, 0, Y.passivePositiveScale.toCompletedLevel (7 + 1) u) := fun u => by
      obtain ⟨z, hz⟩ := hY.configSplitting_surjective_on_smooth 0 0 u
      exact ⟨z, hz.trans (by rw [map_zero, map_zero])⟩
    have hsb : ∀ u, ∃ z, Y.equationEquiv (S.equationScale.toCompletedLevel 7 z) = (0, 0, Y.passiveNegativeScale.toCompletedLevel 7 u) := fun u => by
      obtain ⟨z, hz⟩ := hY.equationSplitting_surjective_on_smooth 0 0 u
      exact ⟨z, hz.trans (by rw [map_zero, map_zero])⟩
    have hS1 := positivePassiveAction_commute_and_bilin_eq S.realization.isGeometric hV hpas.isQuaternionicUnitary.1 S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion Y.passivePositiveScale S.passiveRep hpas.isQuaternionicUnitary.2.2 S.passiveProjection
      (fun g v => (h5 g v).2) Y.configEquiv hsa hY.configEquiv_passive_extends (InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor)) hpas.groupAction_commute_circleGenerator D.complexStructure hD.isLinearData.configComplexStructure_isPointwise S.metric.frameGeometry D.spinorInner
      hD.isLinearData.passiveInner_extends_l2 D.fiberAction hD.passiveConfigAction_eq g
    have hT1 := negativePassiveAction_commute S.realization.isGeometric hV hpas.isQuaternionicUnitary.1 S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion Y.passiveNegativeScale S.passiveRep S.passiveProjection
      (fun g v => (h5 g v).2) Y.equationEquiv hsb hY.equationEquiv_passive_extends (InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor)) hpas.groupAction_commute_circleGenerator D.targetComplexStructure hD.isLinearData.equationComplexStructure_isPointwise D.fiberEquationAction hD.passiveEquationAction_eq g
    exact ⟨hS1.1, hT1, hS1.2⟩
  · obtain ⟨p, hp, hO⟩ := hD.openSet_eq_inner_projection_gt
    have hbl : ∀ g, S.blockProjection 1 * S.jointRepresentation.groupAction g = S.jointRepresentation.groupAction g * S.blockProjection 1 := (hS.extension_isAdmissible.blocks.isEquivariantProjection (1 : Fin 3)).2.2.2
    have hπ : ∀ h v, S.reducedActiveProjection (S.reducedRep.groupAction h v) = S.reducedRep.groupAction h (S.reducedActiveProjection v) :=
      restrict_comp_projection_comp_include_act_comm hpas (S.blockProjection 1) hbl fun g v => (h5 g v).1
    refine ⟨?_, fun g y hy => ?_⟩
    · rw [hO]
      exact isOpen_lt continuous_const ((D.factorInner.continuous.comp p.continuous).clm_apply p.continuous)
    · have key := bilin_projection_gaugeAction_self_eq S.reducedRealization.isGeometric hV₁ hpas.isQuaternionicUnitary.2.1 S.reducedRealization.gaugeSystem S.reducedRealization.gaugeGroupValue S.reducedRealization.isLevelCompletion S.reducedActiveProjection hπ S.metric.frameGeometry D.factorInner
        hD.isLinearData.subtheoryInner_extends_l2 p hp S.reducedTime g y
      rw [hO] at hy ⊢
      exact lt_of_lt_of_eq hy key.symm

instance instFactGaugeDeformationComplex [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ScaledSystemValid]
    [Fact PassiveBlockFibreAlgebra] : Fact ComponentComplexEquivariant := ⟨gaugeCovariance⟩
end MonopoleEquations
