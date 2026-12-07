import MonopoleEquations.BubbleTreeModels.CountableRegularChartCover

noncomputable section

namespace MonopoleEquations

theorem countableBaseChartCover_of_secondCountable [Fact SmoothConvergenceSecondCountable] : CountableBaseChartCover := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p b ε hC d
  exact RegularPointChartCover.exists_countable_chart_cover (Fact.out : SmoothConvergenceSecondCountable) hS.isAdmissible p b ε hC d

instance instFactCountableBaseChartCover [Fact SmoothConvergenceSecondCountable] : Fact CountableBaseChartCover := ⟨countableBaseChartCover_of_secondCountable⟩

end MonopoleEquations
