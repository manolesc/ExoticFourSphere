import MonopoleEquations.QuasiCharts.ChartTransitionFrameChange
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
open FillingChartTransition

theorem fillingChart_isometric_adaptedChart [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties] [Fact AdaptedChartFrameProperties] : FillingChartIsometricToAdaptedChart := by
  intro k hk y hy0 hy x hx
  have hz := norm_evenCoordsToComplex_sq_of_fillingGluingMap_eq k hk x y hx
  have hN : explicitNeighborhood (evenCoordsToComplex y) ∈ 𝓝 y := (isOpen_explicitNeighborhood _).mem_nhds (mem_explicitNeighborhood_self hy0 hy)
  refine ⟨logChartToAdaptedChart k (evenCoordsToComplex y) (evenCoordsToComplex x) x y, ?_, ?_, ?_, ?_⟩
  · have hell : logRatio (evenCoordsToComplex y) y = 0 := by rw [logRatio, div_self hy0, Complex.log_one]
    have hm1 : FillingChartTransition.sqrtRatioPhase (evenCoordsToComplex y) y = 1 := by rw [FillingChartTransition.sqrtRatioPhase, hell]; simp
    ext i; fin_cases i
    · show (evenCoordsToComplex x * FillingChartTransition.sqrtRatioPhase (evenCoordsToComplex y) y).re = x 0; rw [hm1, mul_one]; rfl
    · show x 1 + (y 1 - y 1) + k * (logRatio (evenCoordsToComplex y) y).im = x 1; rw [hell]; simp
    · show (evenCoordsToComplex x * FillingChartTransition.sqrtRatioPhase (evenCoordsToComplex y) y).im = x 2; rw [hm1, mul_one]; rfl
    · show x 3 + (y 3 - y 3) = x 3; ring
  · exact Filter.eventually_of_mem hN fun y' h =>
      (contDiffOn_logChartToAdaptedChart k hy0 (evenCoordsToComplex x) x y).contDiffAt ((isOpen_explicitNeighborhood _).mem_nhds h)
  · exact Filter.eventually_of_mem hN fun y' h => fillingGluingMap_eq_branchedCoverMap_logChart k hk x y y' hy0 (div_mem_slitPlane_and_abs_logRatio_im_lt_of_mem hy0 h).2.2.1 hx
  · intro l ε hl hε
    exact Filter.eventually_of_mem hN fun y' h =>
      isOrientedOrthogonalNormalizingIf_frameChange (Fact.out : AdaptedChartFrameProperties) (Fact.out : IsRadialChange) (Fact.out : ArgumentFormProperties) (Fact.out : IsModelMetric) k hy0 hz x y l ε
        hl hε h

instance instFactFillingChartIsometricToAdaptedChart [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties]
    [Fact AdaptedChartFrameProperties] : Fact FillingChartIsometricToAdaptedChart := ⟨fillingChart_isometric_adaptedChart⟩

end TubeModelGeometry
end MonopoleEquations
