import MonopoleEquations.ThinTubeGluing.TubeChartPullback
import MonopoleEquations.APrioriEstimates.ChartLiftOverlap
import MonopoleEquations.RadialAndCylinderGauges.SymmetryGroupActionBasic
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.PullbackDiagonalLift
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback LeftRightQuaternionMul

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem isOpen_of_diagonalLift {b : Fin 𝒜.numCharts} {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} (h : T.DiagonalLift b W k) : IsOpen W :=
  h.transition.isLocalIsometry.source_smoothOn.isOpen

theorem exists_diagonalLift (b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) :
    ∃ k W, T.DiagonalLift b W k ∧ x ∈ W := by
  have hI := T.isLocalIsometry b
  have hV : IsOpen (tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) := hI.source_smoothOn.isOpen
  have hOs := (Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI
  obtain ⟨N, pp, qq, hN, hall⟩ := (Fact.out : SpinCoverLiftProperties).exists_local_sections
  obtain ⟨j, hj⟩ := (hall (T.frameChange b x) (hI.norm_frameChange_apply x hx) (T.det_frameChange_pos b x hx)).1
  set W := (tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) ∩ T.frameChange b ⁻¹' N j with hW
  have hWo : IsOpen W := hOs.continuousOn.isOpen_inter_preimage hV (hN j).1
  have hWs : W ⊆ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source := inter_subset_left
  have hu : ∀ y ∈ W, ‖pp j (T.frameChange b y)‖ = 1 ∧ ‖qq j (T.frameChange b y)‖ = 1 ∧
      leftRightMulCLM (pp j (T.frameChange b y)) (qq j (T.frameChange b y)) = T.frameChange b y := fun y hy =>
    (hall (T.frameChange b y) (hI.norm_frameChange_apply y hy.1) (T.det_frameChange_pos b y hy.1)).2 j hy.2
  have hPs : ContDiffOn ℝ ∞ (fun y => star (pp j (T.frameChange b y))) W :=
    contDiff_star_quaternion.comp_contDiffOn ((hN j).2.1.comp (hOs.mono hWs) fun y hy => hy.2)
  have hQs : ContDiffOn ℝ ∞ (fun y => star (qq j (T.frameChange b y))) W :=
    contDiff_star_quaternion.comp_contDiffOn ((hN j).2.2.comp (hOs.mono hWs) fun y hy => hy.2)
  refine ⟨fun y => diagonalGaugeElement (star (pp j (T.frameChange b y))) (star (qq j (T.frameChange b y))), W,
    ⟨hWs, ⟨isLocalIsometry_restrict hI hWo hWs hI.target_smoothOn.isOpen subset_rfl (hI.mapsTo.mono_left hWs) fun y hy => ?_,
      contDiffOn_diagonalGaugeElement hPs hQs, fun y hy => ?_⟩, fun y _ => rfl⟩, ⟨hx, hj⟩⟩
  · show leftRightMulCLM (star (star (pp j (T.frameChange b y)))) (star (star (qq j (T.frameChange b y)))) = T.frameChange b y
    rw [star_star, star_star, (hu y hy).2.2]
  · exact diagonalGaugeElement_mem_unitary (by rw [norm_star, (hu y hy).1]) (by rw [norm_star, (hu y hy).2.1])

theorem coveringMap_mem_chart_chartIndex_source (x : RealFourSpace) : T.coveringMap x ∈ (𝒜.chart (T.chartIndex x)).source := (𝒜.exists_mem_chart_source (T.coveringMap x)).choose_spec

theorem exists_diagonalLift_chosenLift {x : RealFourSpace} (hx : x ∈ tube ρ) : ∃ W, T.DiagonalLift (T.chartIndex x) W (T.chosenLift x) ∧ x ∈ W := by
  have h : ∃ k W, T.DiagonalLift (T.chartIndex x) W k ∧ x ∈ W := exists_diagonalLift T _ ⟨hx, coveringMap_mem_chart_chartIndex_source T x⟩
  have e : T.chosenLift x = h.choose := by
    classical
    simp only [TubeCoveringChart.chosenLift]
    rw [dif_pos h]
  rw [e]; exact h.choose_spec

end
end MonopoleEquations.PullbackDiagonalLift
