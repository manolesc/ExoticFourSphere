import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormTransitionBounds

noncomputable section
namespace MonopoleEquations

open JetNormChartComparison in
theorem cnNormComparison [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact FlatPointwiseJetBound] : ChartJetNormBound := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ K a L k hL hLU
  obtain ⟨C1, hC10, hC1⟩ := exists_integralJetNormSq_le_mul_jetNormSq hκ K a L k hL hLU
  obtain ⟨L', hL'c, hLL', hL'U⟩ := exists_compact_between hL (𝒜.chart a).open_target hLU
  obtain ⟨C2, hC2⟩ := (Fact.out : FlatPointwiseJetBound) W L L' (𝒜.chartTarget a) k
    ⟨hL, hL'c, (𝒜.chart a).open_target, hLL', hL'U⟩
  obtain ⟨C3, hC30, hC3⟩ := exists_integralJetNormSq_le_mul_jetNormSq hκ K a L' (k + 4) hL'c hL'U
  refine ⟨max C1 (max C2 0 * C3), fun u => ⟨?_, fun x hx => ?_⟩⟩
  · exact (hC1 u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (compactShrinking_jetNormSq_nonneg _ _ _))
  · calc jetNormSq k (u.1 a) x ≤ C2 * integralJetNormSq L' (k + 4) (u.1 a) := hC2 _ (u.2.1.1 a) x hx
      _ ≤ max C2 0 * integralJetNormSq L' (k + 4) (u.1 a) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (integralJetNormSq_nonneg _ _ _)
      _ ≤ max C2 0 * (C3 * K.jetNormSq (k + 4) u.1) :=
          mul_le_mul_of_nonneg_left (hC3 u) (le_max_right _ _)
      _ ≤ max C1 (max C2 0 * C3) * K.jetNormSq (k + 4) u.1 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (compactShrinking_jetNormSq_nonneg _ _ _)

instance instFactChartJetNormBound [Fact AtlasShrinkingExists] [Fact LocalJetEstimates]
    [Fact FlatPointwiseJetBound] : Fact ChartJetNormBound := ⟨cnNormComparison⟩

end MonopoleEquations
