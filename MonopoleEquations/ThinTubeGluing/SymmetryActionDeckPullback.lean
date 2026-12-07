import MonopoleEquations.ThinTubeGluing.DeckGeneratorLifts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem fieldSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (v : FieldSpace) : fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 v
theorem equationSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (v : EquationSpace) : equationSymmetryAction (k * k') v = equationSymmetryAction k (equationSymmetryAction k' v) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').2.1 v
theorem norm_fieldSymmetryAction [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) :
    ‖fieldSymmetryAction k v‖ = ‖v‖ := ((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.1 v
theorem doubletFirstDefect_positiveAction [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (t₀ t' : ℝ) (v : MatterSpace) :
    doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.positiveAction k v) = doubletFirstDefect t₀ t' v := ((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.2.2.2.2.2 t₀ t' v
theorem fieldSymmetryAction_one [Fact FrameChangeActionProperties] (v : FieldSpace) : fieldSymmetryAction 1 v = v := (Fact.out : FrameChangeActionProperties).2.1 v

theorem bifundamentalDoubletFirstRep_valid : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
theorem positiveAction_mul (k k' : SpinGaugeMonoid 2 2) : bifundamentalDoubletFirstRep.positiveAction (k * k') = bifundamentalDoubletFirstRep.positiveAction k * bifundamentalDoubletFirstRep.positiveAction k' :=
  (((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_valid).2.2 k k').1
theorem norm_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction k v‖ = ‖v‖ :=
  ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_valid hk).1 v

theorem fieldSymmetryAction_toLp (k : SpinGaugeMonoid 2 2) (a : CotangentTensor GaugeAlgebra) (φ : MatterSpace) : fieldSymmetryAction k (WithLp.toLp 2 (a, φ)) =
    WithLp.toLp 2 (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) a, bifundamentalDoubletFirstRep.positiveAction k φ) := rfl

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem pullbackPerturbation_smul_add (N N' : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (t : ℝ) : T.pullbackPerturbation (t • N + N') = t • T.pullbackPerturbation N + T.pullbackPerturbation N' := by
  funext x v
  simp only [TubeCoveringChart.pullbackPerturbation, Pi.add_apply, Pi.smul_apply, map_add, map_smul]

theorem chosenLift_self_mem_unitary [Fact TubeChartPullbackViaAnyLift] (hD : B.HasDiagonalTransitions) {x : RealFourSpace} (hx : x ∈ tube ρ) : T.chosenLift x x ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hx
  exact hL.transition.mem_unitary x hW

variable [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties]

theorem pullbackField_eq_deckGenerator (hD : B.HasDiagonalTransitions) (i : Fin 2) {Y : Set X} (hY : IsOpen Y) {v} (hv : B.configCocycle.IsSmoothSectionOn Y v)
    {x : RealFourSpace} (hx : x ∈ tube ρ) (hxY : T.coveringMap x ∈ Y) : T.pullbackField v x = fieldSymmetryAction (deckGeneratorLift i) (T.pullbackField v (deckGenerator L i x)) := by
  obtain ⟨b, W, k, W', hL, hdW, hL', hxW', -, hψ, -⟩ := exists_diagonalLift_deckGenerator T hD i hx
  have h1 := ((((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W' _ hL').2 x hxW' Y hY hxY).2.1 v hv
  have h2 := ((((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W k hL).2 _ hdW Y hY
    (by rw [hψ]; exact hxY)).2.1 v hv
  rw [hψ] at h2
  rw [h1, h2, ← fieldSymmetryAction_mul (deckGeneratorLift_mem_unitary i) (hL.transition.mem_unitary _ hdW)]

theorem pullbackGaugeAlgebra_eq_deckGenerator (hD : B.HasDiagonalTransitions) (i : Fin 2) {Y : Set X} (hY : IsOpen Y) {ξ} (hξ : B.adjointCocycle.IsSmoothSectionOn Y ξ)
    {x : RealFourSpace} (hx : x ∈ tube ρ) (hxY : T.coveringMap x ∈ Y) :
    T.pullbackGaugeAlgebra ξ x = InfinitesimalGaugeAlgebra.adjointAction (deckGeneratorLift i).2.2 (T.pullbackGaugeAlgebra ξ (deckGenerator L i x)) := by
  obtain ⟨b, W, k, W', hL, hdW, hL', hxW', -, hψ, -⟩ := exists_diagonalLift_deckGenerator T hD i hx
  have h1 := ((((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W' _ hL').2 x hxW' Y hY hxY).2.2.2.1 ξ hξ
  have h2 := ((((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W k hL).2 _ hdW Y hY
    (by rw [hψ]; exact hxY)).2.2.2.1 ξ hξ
  rw [hψ] at h2
  rw [h1, h2, Prod.snd_mul, Prod.snd_mul, InfinitesimalGaugeAlgebra.adjointAction_mul, ContinuousLinearMap.mul_apply]

theorem pullbackGauge_eq_deckGenerator (hD : B.HasDiagonalTransitions) (i : Fin 2) {g} (hg : B.IsGaugeTransformation g) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    T.pullbackGauge g x = (deckGeneratorLift i).2.2 * T.pullbackGauge g (deckGenerator L i x) * star (deckGeneratorLift i).2.2 := by
  obtain ⟨b, W, k, W', hL, hdW, hL', hxW', -, hψ, -⟩ := exists_diagonalLift_deckGenerator T hD i hx
  have h1 := ((((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W' _ hL').2 x hxW' univ isOpen_univ
    (mem_univ _)).2.2.2.2.1 g hg
  have h2 := ((((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W k hL).2 _ hdW univ isOpen_univ
    (mem_univ _)).2.2.2.2.1 g hg
  rw [hψ] at h2
  rw [h1, h2, Prod.snd_mul, Prod.snd_mul, star_mul]
  simp only [mul_assoc]

theorem pullbackConfig_eq_deckGenerator (hD : B.HasDiagonalTransitions) (i : Fin 2) {Y : Set X} (hY : IsOpen Y) {c} (hc : M.IsSmoothConfigurationOn Y c)
    {x : RealFourSpace} (hx : x ∈ tube ρ) (hxY : T.coveringMap x ∈ Y) : T.pullbackConfig c x = fieldSymmetryAction (deckGeneratorLift i) (T.pullbackConfig c (deckGenerator L i x)) := by
  obtain ⟨b, W, k, W', hL, hdW, hL', hxW', -, hψ, htr⟩ := exists_diagonalLift_deckGenerator T hD i hx
  have h1 := ((((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W' _ hL').2 x hxW' Y hY hxY).1 c hc
  have h2 := ((((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W k hL).2 _ hdW Y hY
    (by rw [hψ]; exact hxY)).1 c hc
  rw [hψ] at h2
  rw [h1, h2, fieldSymmetryAction_toLp, htr, positiveAction_mul, ContinuousLinearMap.mul_apply]

end
end MonopoleEquations.TransitionSymmetryActions
