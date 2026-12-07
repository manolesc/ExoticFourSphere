import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.FlowDerivative
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormSymmetry
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexSplitConcatEquiv
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CriticalPairTrajectory
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexOrderedCriticalValues
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.GradientLikeFlowProduct
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.EmbeddedCompactDomain

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair

structure NormalFormData (T : S.IsolatedCriticalPair p q b) (lam k : ℕ) where
  index_succ_add_eq_finrank : lam + 1 + k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  lowerChart : S.AdaptedChart p lam
  upperChart : S.AdaptedChart q (lam + 1)
  radius : ℝ
  sliceParameter : ℝ
  sliceParameter_pos : 0 < sliceParameter
  four_mul_sliceParameter_lt_one : 4 * sliceParameter < 1
  three_mul_sliceParameter_le_radius : 3 * sliceParameter ≤ radius
  closedBall_subset_lowerChart_target : closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) radius ⊆ lowerChart.chart.target
  closedBall_subset_upperChart_target : closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) radius ⊆ upperChart.chart.target
  heightFunction_add_lt_heightFunction_sub : S.heightFunction p + 16 * sliceParameter ^ 2 < S.heightFunction q - 16 * sliceParameter ^ 2
  orbitPoint : M
  orbitPoint_mem_levelSetFlow_inter : orbitPoint ∈ S.levelSetFlowAbove b (S.heightFunction p) ∩ S.levelSetFlowBelow b (S.heightFunction q)
  levelSetFlow_inter_subset_singleton : S.levelSetFlowAbove b (S.heightFunction p) ∩ S.levelSetFlowBelow b (S.heightFunction q) ⊆ {orbitPoint}
  lowerChart_axis_mem_connectingOrbit : ∀ r ∈ Ioc 0 radius, lowerChart.chart.symm (tripleConcatEquiv index_succ_add_eq_finrank (0, r, 0)) ∈ T.connectingOrbit orbitPoint
  upperChart_axis_mem_connectingOrbit : ∀ r ∈ Ioc 0 radius, upperChart.chart.symm (tripleConcatEquiv index_succ_add_eq_finrank (0, -r, 0)) ∈ T.connectingOrbit orbitPoint
  expandingSubspace_map_transverse : ((lowerChart.expandingSubspace (lowerChart.chart.symm (tripleConcatEquiv index_succ_add_eq_finrank (0, 2 * sliceParameter, 0)))).map
      (S.mfderivFlow (S.crossingTime (S.heightFunction q - sliceParameter ^ 2) (lowerChart.chart.symm (tripleConcatEquiv index_succ_add_eq_finrank (0, 2 * sliceParameter, 0)))) (lowerChart.chart.symm (tripleConcatEquiv index_succ_add_eq_finrank (0, 2 * sliceParameter, 0)))).toLinearMap
      : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ⊔
    upperChart.contractingSubspace (upperChart.chart.symm (tripleConcatEquiv index_succ_add_eq_finrank (0, -sliceParameter, 0))) = ⊤

namespace NormalFormData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ} (Fr : T.NormalFormData lam k)

lemma radius_pos : 0 < Fr.radius := by linarith [Fr.sliceParameter_pos, Fr.three_mul_sliceParameter_le_radius]

lemma sliceParameter_le_radius : Fr.sliceParameter ≤ Fr.radius := by linarith [Fr.sliceParameter_pos, Fr.three_mul_sliceParameter_le_radius]

lemma two_mul_sliceParameter_le_radius : 2 * Fr.sliceParameter ≤ Fr.radius := by linarith [Fr.sliceParameter_pos, Fr.three_mul_sliceParameter_le_radius]

end NormalFormData

end GradientSlabData.IsolatedCriticalPair

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
