import MonopoleEquations.WeightedAnalysis.FirstOrderOperatorAdjoint
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane

theorem standardScaleOperatorBounds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] : StandardScaleOperatorBounds := by
  intro W _ _ _ σ s hs W' _ _ _ σ' s' hs'
  exact ⟨fun u v h => WeightedFirstOrderOperator.rapidEquivariantSubmodule_ext_of_eqOn u v h,
    fun f hf he => WeightedFirstOrderOperator.exists_rapidEquivariantSubmodule_eqOn f hf he,
    fun p B hB he => WeightedFirstOrderOperator.exists_representsMultiplication p B hB he,
    fun γ B hB hγ he => WeightedFirstOrderOperator.exists_representsFirstOrderOperator γ B hB hγ he,
    fun K B d hK hB k => WeightedFirstOrderOperator.isBoundedLinear_of_representsMultiplication hs hs' K B d hK hB k,
    fun P γ B hP hB k => WeightedFirstOrderOperator.isBoundedLinear_succ_of_representsFirstOrderOperator hs hs' P γ B hP hB k,
    fun K Ks B Bs hK hKs hB hBs hA => WeightedFirstOrderOperator.isOrderZeroWithAdjoint_of_representsMultiplication hs hs' K Ks B Bs hK hKs hB hBs hA,
    fun P Ps γ γs B Bs _ hBs hγ hA hP hPs => WeightedFirstOrderOperator.inner_zero_apply_eq_inner_adjoint_of_representsFirstOrderOperator hs hs' P Ps γ γs B Bs hBs hγ hA hP hPs⟩

instance instFactStandardFormOperator
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] : Fact StandardScaleOperatorBounds :=
  ⟨standardScaleOperatorBounds⟩

end MonopoleEquations
