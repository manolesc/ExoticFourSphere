import MonopoleEquations.ConnectionsAndCurvature.WeightedSolutions
noncomputable section
namespace MonopoleEquations

theorem posScalarWeightedSolutionChargeNonpos [Fact WeightedSolutionRescalesToUnweighted] [Fact SolutionsTrivialOfPositiveScalarCurvature] : PosScalarWeightedSolutionChargeNonpos := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M E t c hP hB ha ht hscal hc f
  have hs := (@Fact.out WeightedSolutionRescalesToUnweighted _ X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M E hP hB ha).2.2.2.1 t 0 c hc
  exact ((@Fact.out SolutionsTrivialOfPositiveScalarCurvature _ X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M t _ hP ht hscal hs).2 f).1

instance instFactPosScalarWeightedSolutionChargeNonpos [Fact WeightedSolutionRescalesToUnweighted] [Fact SolutionsTrivialOfPositiveScalarCurvature] : Fact PosScalarWeightedSolutionChargeNonpos :=
  ⟨posScalarWeightedSolutionChargeNonpos⟩

end MonopoleEquations
