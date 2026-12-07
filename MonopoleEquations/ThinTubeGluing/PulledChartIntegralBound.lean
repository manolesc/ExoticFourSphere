import MonopoleEquations.ThinTubeGluing.PerturbedSolutionInChart
import MonopoleEquations.ThinTubeGluing.IntegralTargetBox
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem integral_pulledChart_le_integral_slab_of_continuousOn [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {x₀ : RealFourSpace} {ρ : ℝ} (hx : 3 ≤ threeHalvesRadius x₀) (hρ : threeHalvesRadius x₀ + 1 < ρ)
    (u : RealFourSpace → ℝ) (hu : ContinuousOn u {x | 1 < threeHalvesRadius x ∧ threeHalvesRadius x < ρ}) (h0 : ∀ x, 0 ≤ u x) {r : ℝ} (hr : r < 1) :
    IntegrableOn (fun y => u (pulledChart x₀ y) * (complexCoordFrame x₀).volumeDensity y) (ball (0 : RealFourSpace) r) ∧
    (∫ y in ball (0 : RealFourSpace) r, u (pulledChart x₀ y) * (complexCoordFrame x₀).volumeDensity y) ≤
      ∫ x in {x : RealFourSpace | |x 1 - x₀ 1| ≤ 1 / baseCoshRe x₀ ∧ |x 3 - x₀ 3| ≤ 1 / baseCoshIm x₀ ∧
        threeHalvesRadius x₀ - 1 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ threeHalvesRadius x₀ + 1}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) :=
  integrableOn_and_integral_pulledChart_le hx hρ u hu h0 hr
end BranchedChartPullback
end MonopoleEquations
