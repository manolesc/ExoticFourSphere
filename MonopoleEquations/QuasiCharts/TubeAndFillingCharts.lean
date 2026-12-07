import MonopoleEquations.QuasiCharts.AdaptedChartFibers
import MonopoleEquations.QuasiCharts.FillingDeckFrameChange
import MonopoleEquations.QuasiCharts.FillingGluingPreimage
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
open TorusFillingCharts

theorem tubeAndFillingCharts : TubeAndFillingCharts := by
  refine ⟨isLocalDiffeomorphAt_adaptedChartMap, exists_adaptedChartMap_eq_angles_mem_Ico, adaptedChartMap_negPlaneInvolution_and_norm_snd, adaptedChartMap_eq_iff_exists_angleShift, branchedCoverMap_eq_iff, fun k hk => ?_⟩
  exact ⟨det_gluingMatrix hk, isLocalDiffeomorphAt_fillingChartMap k, exists_fillingChartMap_eq_angles_mem_Ico k, norm_fillingChartMap_snd k, fillingChartMap_eq_iff_exists_fillingDeckTransformation hk,
    fun l ε hl hε a b y => isSmoothNear_and_frameChange_isOrientedOrthogonal hl hε k a b y, fun y hy => exists_mem_adaptedDomain_fillingGluingMap_eq hk y hy⟩

instance instFactTubeAndFillingCharts : Fact TubeAndFillingCharts := ⟨tubeAndFillingCharts⟩

end TubeModelGeometry
end MonopoleEquations
