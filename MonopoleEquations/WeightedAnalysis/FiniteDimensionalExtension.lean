import MonopoleEquations.WeightedAnalysis.ContinuousExtensionFiniteIndex
import MonopoleEquations.WeightedAnalysis.FiniteDimensionalScaleProductExtension
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
open InnerProductScale NormScaleExtension FiniteDimensionalScaleProduct in
theorem regularityIndexFiniteDimExtension_of_properties [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws]
    [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] : RegularityIndexFiniteDimExtension := by
  intro S _ _ σ S' _ _ σ' Z _ _ _ d Q hσ hσ' hQ
  have hτ := isAdmissible_prod_ofInnerProductSpace (Z := Z) σ hσ
  have hb : ∀ k, ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).IsBoundedLinear σ' (k + d) k Q := isBoundedLinear_prod_of_isBoundedLinear_comp_inr σ σ' d Q hQ.isBoundedLinear
  have hr := exists_inclusion_eq_of_continuousExtension_prod_eq σ σ' d Q hQ.isBoundedLinear hQ.exists_inclusion_eq_of_extension_eq_inclusion
  have hf := isFiniteIndex_continuousExtension_prod σ σ' d Q hQ.isBoundedLinear hQ.isFiniteIndex_and_index_eq
  have hind : algebraicIndex Q = algebraicIndex (Q ∘ₗ LinearMap.inr ℝ Z S) + Module.finrank ℝ Z := by
    rw [← (hf 0).2]
    exact (index_continuousExtension_eq_algebraicIndex _ σ' d Q hτ hσ' hb hr 0 (hf 0).1.isClosed_range (hf 0).1.finiteDimensional_cokernel).symm
  refine ⟨⟨hb, fun k => ⟨(hf k).1, (hf k).2.trans hind.symm⟩, hr⟩, hind, fun hinj hle => ?_⟩
  have hk : Module.finrank ℝ (LinearMap.ker Q) = 0 := by
    rw [LinearMap.ker_eq_bot.2 hinj]; simp
  have hle0 : algebraicIndex Q ≤ 0 := by
    unfold algebraicIndex; rw [hk]; simp
  linarith

instance instFactFiniteExtension
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws]
    [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] : Fact RegularityIndexFiniteDimExtension := ⟨regularityIndexFiniteDimExtension_of_properties⟩

end MonopoleEquations
