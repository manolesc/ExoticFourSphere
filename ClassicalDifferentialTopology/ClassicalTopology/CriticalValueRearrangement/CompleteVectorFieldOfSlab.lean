import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ScaledSphereEmbeddings
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.TransitMap
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumber

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def GradientSlabData.toCompleteVectorField (S : GradientSlabData I M) : CompleteVectorField I M where
  vectorField := S.cutoffField
  contMDiff_vectorField := S.contMDiff_cutoffField
  exists_isMIntegralCurve := S.exists_isMIntegralCurve_cutoffField

@[simp] lemma GradientSlabData.toCompleteVectorField_vectorField (S : GradientSlabData I M) : S.toCompleteVectorField.vectorField = S.cutoffField := rfl
@[simp] lemma GradientSlabData.toCompleteVectorField_flow (S : GradientSlabData I M) : S.toCompleteVectorField.flowMap = S.cutoffFlow := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
