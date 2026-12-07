import MonopoleEquations.ThinTubeGluing.TransitionRelatedPullbackConfig
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties]

theorem pullbackField_screwMotion_translation_norm (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {v} (hv : B.configCocycle.IsSmoothSectionOn Y v) {x : RealFourSpace}
    (hx : x ∈ tube ρ ∩ T.coveringMap ⁻¹' Y) :
    T.pullbackField v x = fieldSymmetryAction (rotationLift thirdTurnAngle screwMotionLift) (T.pullbackField v (L.screwMotion x)) ∧ T.pullbackField v x = T.pullbackField v (L.translation x) ∧
      ‖T.pullbackField v x‖ = ‖𝒜.globalize (fun a y => ‖v a y‖) (T.coveringMap x)‖ ∧
      ‖(T.pullbackField v x).snd‖ = 𝒜.globalize (fun a y => ‖(v a y).snd‖) (T.coveringMap x) := by
  refine ⟨pullbackField_eq_deckGenerator T hD 0 hY hv hx.1 hx.2, ?_, ?_, ?_⟩
  · rw [pullbackField_eq_deckGenerator T hD 1 hY hv hx.1 hx.2]; exact fieldSymmetryAction_one _
  · show _ = ‖‖v (T.chartIndex x) (T.chartCoord x)‖‖
    rw [norm_norm]; exact norm_fieldSymmetryAction (chosenLift_self_mem_unitary T hD hx.1) _
  · exact norm_positiveAction (chosenLift_self_mem_unitary T hD hx.1) _

theorem pullbackGaugeAlgebra_screwMotion_translation (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {ξ} (hξ : B.adjointCocycle.IsSmoothSectionOn Y ξ) {x : RealFourSpace}
    (hx : x ∈ tube ρ ∩ T.coveringMap ⁻¹' Y) :
    T.pullbackGaugeAlgebra ξ x = InfinitesimalGaugeAlgebra.adjointAction screwMotionLift (T.pullbackGaugeAlgebra ξ (L.screwMotion x)) ∧ T.pullbackGaugeAlgebra ξ x = T.pullbackGaugeAlgebra ξ (L.translation x) := by
  refine ⟨pullbackGaugeAlgebra_eq_deckGenerator T hD 0 hY hξ hx.1 hx.2, ?_⟩
  rw [pullbackGaugeAlgebra_eq_deckGenerator T hD 1 hY hξ hx.1 hx.2]
  show InfinitesimalGaugeAlgebra.adjointAction 1 _ = _
  rw [InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

theorem pullbackGauge_screwMotion_translation (hD : B.HasDiagonalTransitions) {g} (hg : B.IsGaugeTransformation g) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    T.pullbackGauge g x * screwMotionLift = screwMotionLift * T.pullbackGauge g (L.screwMotion x) ∧ T.pullbackGauge g x = T.pullbackGauge g (L.translation x) := by
  refine ⟨?_, ?_⟩
  · rw [pullbackGauge_eq_deckGenerator T hD 0 hg hx]
    show screwMotionLift * _ * star screwMotionLift * screwMotionLift = _
    rw [mul_assoc _ (star screwMotionLift), Unitary.star_mul_self_of_mem screwMotionLift_mem_unitary, mul_one]; rfl
  · rw [pullbackGauge_eq_deckGenerator T hD 1 hg hx]
    show 1 * _ * star 1 = _
    rw [star_one, one_mul, mul_one]; rfl

end
end MonopoleEquations.TransitionSymmetryActions
