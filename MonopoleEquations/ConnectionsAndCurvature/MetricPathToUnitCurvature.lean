import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

namespace TrivialClutchingMap

variable {r s : ℕ}

theorem isClutchingMap_one : IsClutchingMap (fun _ : RealFourSpace => (1 : GaugeAmbientAlgebra r s)) :=
  ⟨contDiffOn_const, fun _ _ => one_mem _⟩

end TrivialClutchingMap

theorem metricJoinedToUnitCurvature [Fact ClutchedBundleHasRoundMetric] [Fact MetricJoinedToAnyMetric] [Fact VolumeScalarCurvatureDependOnMetric] [Fact ConstantCurvatureModels] :
    MetricJoinedToUnitCurvature := by
  intro X _ _ _ _ _ r s V _ _ P 𝒜 B M hP ⟨T⟩
  have hRM : ClutchedBundleHasRoundMetric := @Fact.out ClutchedBundleHasRoundMetric _
  have hMP : MetricJoinedToAnyMetric := @Fact.out MetricJoinedToAnyMetric _
  have hvol : VolumeScalarCurvatureDependOnMetric := @Fact.out VolumeScalarCurvatureDependOnMetric _
  obtain ⟨hU, -, -, B', -, -, M', hM'⟩ :=
    hRM P T (fun _ => (1 : GaugeAmbientAlgebra r s)) hP TrivialClutchingMap.isClutchingMap_one
  obtain ⟨N, hN, h0, h1, hip⟩ := hMP M M'.frameGeometry
  refine ⟨N, hN, h0, h1, fun a x hx => ?_⟩
  borelize X
  have hI := (hvol (N 1).frameGeometry M'.frameGeometry hip).1
  have hMF : ConstantCurvatureModels := Fact.out
  obtain ⟨b, hb⟩ := T.toFiniteAtlas.exists_mem_chart_source ((𝒜.chart a).symm x)
  have hc : (M'.frameGeometry.frame b).HasConstSectionalCurvature (T.toFiniteAtlas.chartTarget b) 1 := by
    have h2 : M'.frameGeometry.frame b = Frame.stereographicSphere := hM' b
    rw [h2, hU b]
    exact hMF.stereographicSphere_hasConstSectionalCurvature_one.2
  have hx2 : x ∈ 𝒜.mapOverlap T.toFiniteAtlas id Set.univ a b := ⟨hx, Set.mem_univ _, hb⟩
  exact hMF.hasConstSectionalCurvature_of_isLocalIsometry (hI a b) hc x hx2

instance instFactMetricJoinedToUnitCurvature
    [Fact ClutchedBundleHasRoundMetric] [Fact MetricJoinedToAnyMetric] [Fact VolumeScalarCurvatureDependOnMetric] [Fact ConstantCurvatureModels] : Fact MetricJoinedToUnitCurvature :=
  ⟨metricJoinedToUnitCurvature⟩

end MonopoleEquations
