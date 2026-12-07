import MonopoleEquations.LinearizationLimits.GoodThickening
import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
open Filter
noncomputable section
namespace MonopoleEquations

theorem thickeningConvergence_of_limit [Fact ExistsLimitOfBoundedStabilizedSolutions] : ExistsLimitOfBoundedThickenedFamily := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p κ hp hx ι l Bn z hz
  have hz' : ∀ᶠ n in (l : Filter ι), BoundedStabilizedSolution 𝒟 p κ (Bn n) (z n) := hz
  obtain ⟨B', t', c', S, g, m, h1, h2, h3, -⟩ :=
    (Fact.out : ExistsLimitOfBoundedStabilizedSolutions) r s V X P 𝒜 B 𝒟 hS.isAdmissible p κ hS.hasConvexCharts hp hx ι l Bn z hz'
  exact ⟨B', t', c', S, g, m, h1, h2, h3⟩

instance instFactExistsLimitOfBoundedThickenedFamily [Fact ExistsLimitOfBoundedStabilizedSolutions] : Fact ExistsLimitOfBoundedThickenedFamily :=
  ⟨thickeningConvergence_of_limit⟩

end MonopoleEquations
