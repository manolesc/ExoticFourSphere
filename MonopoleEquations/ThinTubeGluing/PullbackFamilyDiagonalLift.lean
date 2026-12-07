import MonopoleEquations.ThinTubeGluing.DiagonalLiftComparison
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.PullbackDiagonalLift
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback LeftRightQuaternionMul

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem chart_mem_chartImage {a : Fin 𝒜.numCharts} {Y : Set X} {p : X} (hp : p ∈ (𝒜.chart a).source) (hY : p ∈ Y) :
    𝒜.chart a p ∈ 𝒜.chartTargetOver Y a :=
  ⟨(𝒜.chart a).map_source hp, by simp only [mem_preimage, (𝒜.chart a).left_inv hp]; exact hY⟩

variable (hB : B.HasDiagonalTransitions) {b : Fin 𝒜.numCharts} {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} (hL : T.DiagonalLift b W k)
  {x : RealFourSpace} (hx : x ∈ W) {Y : Set X} (hY : T.coveringMap x ∈ Y)
include hB hL hx hY

theorem pullbackConfig_eq_of_diagonalLift (c : Configuration 𝒜 2 2 RepresentationSpace) (hc : M.IsSmoothConfigurationOn Y c) : T.pullbackConfig c x = WithLp.toLp 2
    (transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart b ∘ T.coveringMap) k (c.potential b) x, bifundamentalDoubletFirstRep.positiveAction (k x) (c.matterField b (𝒜.chart b (T.coveringMap x)))) := by
  obtain ⟨hov, hψ, hA, hP, -, -, -, -, -, -⟩ := chosenLift_comparison_of_diagonalLift T hB hL hx
  have hU := chart_mem_chartImage (coveringMap_mem_chart_chartIndex_source T x) hY
  have h1 := hc.eq_transition_on_overlap _ b _ ⟨hov, hU⟩
  simp only [TubeCoveringChart.pullbackConfig, TubeCoveringChart.chartCoord]
  rw [transA_apply_eq_of_apply_eq _ _ _ h1.1, hA, hP, h1.2, SymmetryGroupAction.positiveAction_mul]
  simp only [LiftedPrincipalBundle.positiveActionCocycle, hψ]
  rfl

theorem pullbackFieldFamily_eq_of_diagonalLift (v : 𝒜.LocalFamily FieldSpace) (hv : B.configCocycle.IsSmoothSectionOn Y v) :
    T.pullbackField v x = fieldSymmetryAction (k x) (v b (𝒜.chart b (T.coveringMap x))) := by
  obtain ⟨hov, hψ, -, -, hX, -, -, -, -, -⟩ := chosenLift_comparison_of_diagonalLift T hB hL hx
  have hU := chart_mem_chartImage (coveringMap_mem_chart_chartIndex_source T x) hY
  have h1 := hv.2 _ b _ ⟨hov, hU⟩
  simp only [TubeCoveringChart.pullbackField, TubeCoveringChart.chartCoord]
  rw [h1, hX, SymmetryGroupAction.fieldSymmetryAction_mul, hψ]
  rfl

theorem pullbackEquationFamily_eq_of_diagonalLift (w : 𝒜.LocalFamily EquationSpace) (hw : B.equationCocycle.IsSmoothSectionOn Y w) :
    T.pullbackEquation w x = equationSymmetryAction (k x) (w b (𝒜.chart b (T.coveringMap x))) := by
  obtain ⟨hov, hψ, -, -, -, hYY, -, -, -, -⟩ := chosenLift_comparison_of_diagonalLift T hB hL hx
  have hU := chart_mem_chartImage (coveringMap_mem_chart_chartIndex_source T x) hY
  have h1 := hw.2 _ b _ ⟨hov, hU⟩
  simp only [TubeCoveringChart.pullbackEquation, TubeCoveringChart.chartCoord]
  rw [h1, hYY, SymmetryGroupAction.equationSymmetryAction_mul, hψ]
  rfl

theorem pullbackGaugeAlgebraFamily_eq_of_diagonalLift (ξ : 𝒜.LocalFamily GaugeAlgebra) (hξ : B.adjointCocycle.IsSmoothSectionOn Y ξ) :
    T.pullbackGaugeAlgebra ξ x = InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 (ξ b (𝒜.chart b (T.coveringMap x))) := by
  obtain ⟨hov, hψ, -, -, -, -, hAd, -, -, -⟩ := chosenLift_comparison_of_diagonalLift T hB hL hx
  have hU := chart_mem_chartImage (coveringMap_mem_chart_chartIndex_source T x) hY
  have h1 := hξ.2 _ b _ ⟨hov, hU⟩
  simp only [TubeCoveringChart.pullbackGaugeAlgebra, TubeCoveringChart.chartCoord]
  rw [h1, hAd, InfinitesimalGaugeAlgebra.adjointAction_mul, hψ]
  rfl

end
end MonopoleEquations.PullbackDiagonalLift
