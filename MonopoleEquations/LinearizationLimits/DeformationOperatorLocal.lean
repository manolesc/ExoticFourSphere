import MonopoleEquations.LinearizationLimits.DeformationOperatorGaugeEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open DeformationOperatorAlgebra

theorem deformationOperatorLocalCalculus [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact GaugeConnectionIdentities] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance]
    [Fact LeftRightMulIsDoubleCover] [Fact RepresentationBracketIdentities] [Fact ParallelMapProperties] : DeformationOperatorLocalCalculus := by
  intro r s V _ _ _ P τ hP
  have hW : FirstOrderOperatorIdentities := Fact.out
  have hD : CodiffSelfDualIdentities := Fact.out
  have hG : GaugeConnectionIdentities := Fact.out
  have hE : FieldEquationTransitionCovariance := Fact.out
  have hTC : ConnectionTransitionCovariance := Fact.out
  have hAT : LeftRightMulIsDoubleCover := Fact.out
  have hPA : ParallelMapProperties := Fact.out
  have hL : P.BracketIdentities := (Fact.out : RepresentationBracketIdentities) r s V P hP
  exact ⟨fun e A u x hu => deformationOperator_eq_firstOrderOperator P e A u x hu, fun e A u x hu => adjointChiralCodiffOperator_eq_neg_firstOrderOperator P e A u x hu,
    fun e U A he hA => fiberConnection_hasParallelAnticommutingSymbol_isMetricOn hG hD hW P hP he hA,
    fun e A α x => ⟨fun i => ⟨domainFiberConnection_add P e A α x i, targetFiberConnection_add P e A α x i⟩,
      fun u => deformationOperator_add P e A α u x, fun u => adjointChiralCodiffOperator_add P e A α u x⟩,
    exists_continuousLinearMap_action_perturbation P,
    fun α u χ => inner_deformationOperatorPerturbation_eq hG hD hW P hP hL α u χ,
    fun g hg => ⟨norm_positiveGaugeAction hE P hP hg, norm_negativeGaugeAction hE P hP hg,
      fun h _ => ⟨positiveGaugeAction_mul P hP g h, negativeGaugeAction_mul P hP g h⟩⟩,
    ⟨sourceFiberGaugeAction P, targetFiberGaugeAction P, contDiff_sourceFiberGaugeAction P hP, contDiff_targetFiberGaugeAction P hP, sourceFiberGaugeAction_one P hP, targetFiberGaugeAction_one P hP, sourceFiberGaugeAction_apply P, targetFiberGaugeAction_apply P⟩,
    fun e U A g he _ hg x hx => deformationOperator_gaugeTransform hTC hAT hPA P hP he hg x hx⟩

instance instFactDeformationOperatorLocalCalculus
    [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact GaugeConnectionIdentities] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance]
    [Fact LeftRightMulIsDoubleCover] [Fact RepresentationBracketIdentities] [Fact ParallelMapProperties] : Fact DeformationOperatorLocalCalculus := ⟨deformationOperatorLocalCalculus⟩

end MonopoleEquations
