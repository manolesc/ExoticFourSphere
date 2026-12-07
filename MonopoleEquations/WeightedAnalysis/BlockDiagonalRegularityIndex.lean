import MonopoleEquations.WeightedAnalysis.BlockDiagonalEllipticRegularity
noncomputable section
namespace MonopoleEquations
open InnerProductScale

theorem regularityIndexBlockDiagonal [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact InclusionProperties] [Fact IndexCalculus] : RegularityIndexBlockDiagonal := by
  intro S _ _ σ S₁ _ _ σ₁ S₂ _ _ σ₂ R _ _ τ R₁ _ _ τ₁ R₂ _ _ τ₂ p₁ p₂ i₁ i₂ q₁ q₂ j₁ j₂ d A B
    hσ hσ₁ hσ₂ hτ hτ₁ hτ₂ hs ht
  refine ⟨⟨fun hM => ⟨NormScaleBlockDiagonal.hasEllipticRegularity_left_of_blockDiagonal hσ₁ hτ₁ hs ht hM, ?_⟩,
    fun h => (NormScaleBlockDiagonal.hasEllipticRegularity_blockDiagonal_and_algebraicIndex_eq_add hσ hτ hs ht h.1 h.2).1⟩,
    fun hA hB => (NormScaleBlockDiagonal.hasEllipticRegularity_blockDiagonal_and_algebraicIndex_eq_add hσ hτ hs ht hA hB).2⟩
  refine NormScaleBlockDiagonal.hasEllipticRegularity_left_of_blockDiagonal (A := B) (B := A) hσ₂ hτ₂ (NormScaleBlockDiagonal.orthogonalSplitting_swap hs)
    (NormScaleBlockDiagonal.orthogonalSplitting_swap ht) ?_
  rw [add_comm (j₂ ∘ₗ B ∘ₗ p₂)]
  exact hM

instance instFactRegularityIndexBlockDiagonal
    [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact InclusionProperties] [Fact IndexCalculus] : Fact RegularityIndexBlockDiagonal :=
  ⟨regularityIndexBlockDiagonal⟩

end MonopoleEquations
