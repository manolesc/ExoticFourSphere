import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormModelMaps

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair.NormalFormData.LinearizationData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ} {Fr : T.NormalFormData lam k} (L : Fr.LinearizationData)

def axisBox (a b : ℝ) : Set (EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) :=
  {m | ‖m.1‖ < b ∧ m.2.1 ∈ Ioo (-a) (1 + a) ∧ ‖m.2.2‖ < b}

variable [SigmaCompactSpace M]

structure ConnectingTrajectoryChart where
  axisMargin : ℝ
  transverseRadius : ℝ
  axisMargin_pos : 0 < axisMargin
  transverseRadius_pos : 0 < transverseRadius
  chart : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k) → M
  chartInverse : M → EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)
  conformalFactor : EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k) → ℝ
  contMDiffAt_chart : ∀ m ∈ axisBox axisMargin transverseRadius,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 (n + 1)) ∞ chart m
  injOn_chart : InjOn chart (axisBox axisMargin transverseRadius)
  isOpen_image_chart : IsOpen (chart '' axisBox axisMargin transverseRadius)
  chartInverse_chart : ∀ m ∈ axisBox axisMargin transverseRadius, chartInverse (chart m) = m
  contMDiffAt_chartInverse : ∀ m ∈ axisBox axisMargin transverseRadius,
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) ∞ chartInverse (chart m)
  conformalFactor_pos : ∀ m ∈ axisBox axisMargin transverseRadius, 0 < conformalFactor m
  contDiffAt_conformalFactor : ∀ m ∈ axisBox axisMargin transverseRadius, ContDiffAt ℝ ∞ conformalFactor m
  mfderiv_chart_modelField : ∀ m ∈ axisBox axisMargin transverseRadius,
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × ℝ × EuclideanSpace ℝ (Fin k)) (𝓡 (n + 1)) chart m
      (modelField L.modelSpeed m) = conformalFactor m • L.alteredGradientSlabData.cutoffField (chart m)
  chart_axis_zero : chart (0, 0, 0) = p
  chart_axis_one : chart (0, 1, 0) = q
  exists_flow_eq_chart_axis : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ t : ℝ, L.alteredGradientSlabData.cutoffFlow t Fr.upperLevelAxisPoint = chart (0, u, 0)
  exists_mem_Ioo_chart_axis_eq_flow : ∀ t : ℝ, ∃ u ∈ Ioo (0 : ℝ) 1, L.alteredGradientSlabData.cutoffFlow t Fr.upperLevelAxisPoint = chart (0, u, 0)
  heightFunction_chart_mem_Ioo : ∀ m ∈ axisBox axisMargin transverseRadius, S.heightFunction (chart m) ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)
  isCriticalPoint_chart_iff : ∀ m ∈ axisBox axisMargin transverseRadius,
    IsCriticalPoint (𝓡 (n + 1)) S.heightFunction (chart m) ↔ m = (0, 0, 0) ∨ m = (0, 1, 0)

end GradientSlabData.IsolatedCriticalPair.NormalFormData.LinearizationData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
