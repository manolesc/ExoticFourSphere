import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IsolatedCriticalPair
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData.IsolatedCriticalPair

variable {S : GradientSlabData I M} {b : ℝ} {p q : M}

def connectingOrbit (_T : S.IsolatedCriticalPair p q b) (z₀ : M) : Set M := range fun t => S.cutoffFlow t z₀

end GradientSlabData.IsolatedCriticalPair

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
