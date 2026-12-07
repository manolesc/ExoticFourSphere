import MonopoleEquations.ConnectionsAndCurvature.ExponentialWeightedCurrentDivergence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open SelfDualCurrentIdentity

theorem selfDualCurrentIdentities_of_curvatureIdentities [Fact ParallelComplexStructureIdentities] [Fact CurvatureIdentities] : SelfDualCurrentIdentities where
  algebraic_identities := fun B v hP => ⟨norm_principalSymbol_sq_eq hP B, norm_sq_sub_selfDualQuadraticForm_zero hP B, fun a => norm_selfDualCurrent_le hP a B v, fun i => sum_selfDualCurrent_apply hP B v i,
    fun a κ => abs_currentDivergenceError_le hP a κ B v, fun κ => norm_sum_symbol_quaternionMul_le hP κ v⟩
  twistedConnection_isMetricOn_and_curvature := fun hP he hA hθ => ⟨twistedConnection_isMetricOn hP he hA hθ, fun _ hx a => selfDualCurvature_twistedConnection hP he hA hθ hx a⟩
  twistSelfDualCurvature_of_hasParallelComplexStructureOn := fun c he hK hf _ hx => ⟨connectionFormJKPart_eq_zero_of_hasParallelComplexStructureOn hK hx, fun a => twistSelfDualCurvature_scaledComplexGradient (Fact.out) c he hK hf hx a⟩
  firstOrderOperator_twistedConnection_eq := fun e A Ψ x hP => ⟨fun θ => firstOrderOperator_twistedConnection hP e A Ψ x θ, fun c f => sum_symbol_quaternionMul_scaledComplexGradient hP e Ψ x c f⟩
  divergence_selfDualCurrent_eq := fun hP he hA hθ hΨ _ hx =>
    ⟨divergence_selfDualCurrent_zero (Fact.out) hP he hA hθ hΨ hx, divergence_selfDualCurrent_one_add_two (Fact.out) hP he hA hθ hΨ hx⟩
  divergence_exp_mul_selfDualCurrent_eq := fun c hP he hA hf hΨ _ hx => divergence_exp_mul_selfDualCurrent (Fact.out) hP c he hA hf hΨ hx

instance instFactSelfDualCurrentIdentities [Fact ParallelComplexStructureIdentities] [Fact CurvatureIdentities] : Fact SelfDualCurrentIdentities :=
  ⟨selfDualCurrentIdentities_of_curvatureIdentities⟩

end MonopoleEquations
