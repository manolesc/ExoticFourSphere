import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.NeckSplicingLimits.DeformationOperatorFirstOrderForm
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations

theorem deformationOperatorIsCovariantFirstOrder [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact GaugeConnectionIdentities] : DeformationOperatorIsCovariantFirstOrder := by
  intro r s V _ _ _ P τ hP
  have hf := DeformationOperatorFirstOrderForm.hasParallelAnticommutingSymbol_deformationSymbol (A := (0 : GaugePotential r s)) P hP
    (Frame.isSmoothOn_flat (U := Set.univ) isOpen_univ) contDiffOn_const
  obtain ⟨h1, h2⟩ := DeformationOperatorFirstOrderForm.isAnticommutingSymbol_of_hasParallelAnticommutingSymbol hf.1
  obtain ⟨-, h4⟩ := DeformationOperatorFirstOrderForm.isAnticommutingSymbol_of_hasParallelAnticommutingSymbol
    ((Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol Frame.flat Set.univ (0 : GaugePotential r s) hP)
  exact ⟨h1, h2, h4, fun e U A => ⟨fun he hA => DeformationOperatorFirstOrderForm.hasParallelAnticommutingSymbol_deformationSymbol P hP he hA,
    fun u x hu => DeformationOperatorFirstOrderForm.deformationOperator_eq_firstOrderOperator P e A u x hu, fun χ x hχ => DeformationOperatorFirstOrderForm.adjointChiralCodiffOperator_eq_neg_firstOrderOperator P e A χ x hχ⟩⟩

instance instFactChiralOperatorSquareFormula
    [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact GaugeConnectionIdentities] : Fact DeformationOperatorIsCovariantFirstOrder := ⟨deformationOperatorIsCovariantFirstOrder⟩

end MonopoleEquations
