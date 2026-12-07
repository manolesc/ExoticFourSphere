import MonopoleEquations.ThinTubeGluing.DeckLatticeAreaIntegralBound
import MonopoleEquations.ThinTubeGluing.JetNormSquaredMonotonicity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

theorem continuous_threeHalvesRadius [Fact CoverCoordinateDeckProperties] : Continuous threeHalvesRadius := by
  obtain ⟨-, -, -, h4, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact h4

theorem exists_threeHalvesRadius_eq [Fact CoverCoordinateDeckProperties] {R : ℝ} (hR : 0 ≤ R) : ∃ x : RealFourSpace, threeHalvesRadius x = R := by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  refine ⟨ofCoords ((R ^ (2 / 3 : ℝ) : ℝ) : ℂ) 0 0, ?_⟩
  rw [(h6 _).1, (h7 _ 0 0).1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← Real.rpow_mul hR]
  norm_num

theorem fieldGaugeTransform_eq_of_eq_one_on_open {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace} {U : Set RealFourSpace} (hU : IsOpen U)
    (hg : ∀ y ∈ U, g y = 1) {x : RealFourSpace} (hx : x ∈ U) : fieldGaugeTransform e g c x = c x := by
  rw [fieldGaugeTransform_congr (g₂ := fun _ => 1) hU hg hx rfl, fieldGaugeTransform_one]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem isIrreducible_of_near_seed [Fact IrreducibleNearSeed] [Fact CoverCoordinateDeckProperties] [Fact TubeChartRadiusProperties] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    [ConnectedSpace X] {S : ConformalStructureData B} (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) (hok : S.Admissible Ω) {R θ₀ : ℝ}
    (hR : 0 ≤ R) (hRρ : R < ρ) (hΩ : T.farZone (R - 1) ⊆ Ω) {c₀ z : Configuration 𝒜 2 2 RepresentationSpace}
    (hfs : S.IsLocallySeedEquivalent (T.farZone (R - 1)) c₀) (hz : S.metric.IsSmoothConfiguration z)
    (hsmall : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a, ‖z.toFields a x - c₀.toFields a x‖ ≤ θ₀) (hθ : θ₀ < δ₀) :
    S.metric.HasTrivialStabilizer z := by
  obtain ⟨x₀, hx₀⟩ := exists_threeHalvesRadius_eq hR
  have hx₀T : x₀ ∈ tube ρ := by show threeHalvesRadius x₀ < ρ; rw [hx₀]; exact hRρ
  set p := T.coveringMap x₀
  have hp : T.coveringMap x₀ ∈ (TubeCoveringChart.farZone (S := S) T (R - 1) : Set X) := by
    show R - 1 < T.radius (T.coveringMap x₀)
    rw [radius_coveringMap_eq_threeHalvesRadius T hd hx₀T, hx₀]; linarith
  set a := 𝒜.chartIndex p
  have hmem : p ∈ (𝒜.chart a).source := (finiteAtlas_chartProperties 𝒜).mem_chart_chartIndex_source p
  have hy : 𝒜.chart a p ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a :=
    ⟨(𝒜.chart a).map_source hmem, (show (𝒜.chart a).symm (𝒜.chart a p) ∈ T.farZone (R - 1) by rw [(𝒜.chart a).left_inv hmem]; exact hp)⟩
  obtain ⟨r, hr, g, hb, hu, hgz⟩ := hfs.locallyGaugeEquivalent_seed a _ hy
  have hgy := (hgz _ (mem_ball_self hr)).2
  have hgu := hu.mem_unitary _ (mem_ball_self hr)
  have hc₀ : c₀.matterField a (𝒜.chart a p) ∈ seedOrbit := by
    refine ⟨star (g (𝒜.chart a p)), Unitary.star_mem hgu, ?_⟩
    have e : bifundamentalDoubletFirstRep.groupAction (g (𝒜.chart a p)) (c₀.matterField a (𝒜.chart a p)) = firstRepBasePointAtOne := hgy
    rw [← e, show ∀ w, bifundamentalDoubletFirstRep.groupAction (star (g (𝒜.chart a p))) (bifundamentalDoubletFirstRep.groupAction (g (𝒜.chart a p)) w) =
      (bifundamentalDoubletFirstRep.groupAction (star (g (𝒜.chart a p))) * bifundamentalDoubletFirstRep.groupAction (g (𝒜.chart a p))) w from fun _ => rfl, bifundamentalDoubletFirstRep_valid.groupAction_star_mul_self hgu]
    rfl
  have hd0 : distSeedOrbit (c₀.matterField a (𝒜.chart a p)) = 0 := Metric.infDist_zero_of_mem hc₀
  have hdist : dist (z.matterField a (𝒜.chart a p)) (c₀.matterField a (𝒜.chart a p)) ≤ θ₀ := by
    rw [dist_eq_norm]
    refine le_trans ?_ (hsmall a _ hy)
    exact WithLp.norm_snd_le (x := z.toFields a (𝒜.chart a p) - c₀.toFields a (𝒜.chart a p))
  refine (Fact.out : IrreducibleNearSeed) δ₀ n hT X 𝒜 B S Ω hok inferInstance z hz ⟨a, 𝒜.chart a p, ⟨hy.1, hΩ hy.2⟩, ?_⟩
  have := Metric.infDist_le_infDist_add_dist (x := z.matterField a (𝒜.chart a p)) (y := c₀.matterField a (𝒜.chart a p)) (s := seedOrbit)
  show distSeedOrbit (z.matterField a (𝒜.chart a p)) < δ₀
  unfold distSeedOrbit at hd0 ⊢
  linarith

theorem norm_pullbackField_eq_globalize_norm [Fact TubeChartPullbackOperatorProperties] {S : ConformalStructureData B} (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {v : 𝒜.LocalFamily FieldSpace}
    (hv : B.configCocycle.IsSmoothSectionOn univ v) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    ‖T.pullbackField v x‖ = ‖𝒜.globalize (fun a y => ‖v a y‖) (T.coveringMap x)‖ := by
  obtain ⟨-, -, -, -, hYf, -⟩ := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨-, hvcl, -, -⟩ := hYf univ isOpen_univ
  exact ((hvcl v hv).2 x (mem_tube_inter_preimage_univ T hx)).2.2.1

end

theorem isDeckInvariant_norm_sq [Fact DeformationOperatorDeckEquivariance] {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} (hBg : IsTubeBackground L ρ e N)
    {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {f : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f (tube ρ))
    (hfe : IsDeckEquivariantField L ρ h f) : IsDeckInvariant L ρ (fun x => ‖f x‖ ^ 2) :=
  ((((Fact.out : DeformationOperatorDeckEquivariance) L ρ e N hBg).2 h hh f hf hfe).2.2.2.2.2.2.1 f hf hfe).1

theorem exists_abs_le_mesh_and_eq_of_isDeckInvariant [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {u : RealFourSpace → ℝ} (hD : IsDeckInvariant L ρ u) {x : RealFourSpace}
    (hx : x ∈ tube ρ) : ∃ y, |y 1| ≤ L.mesh ∧ |y 3| ≤ L.mesh ∧ threeHalvesRadius y = threeHalvesRadius x ∧ u y = u x := by
  obtain ⟨y, hy, h1, h2⟩ := ((Fact.out : EquivariantJetBoxComparison) ℝ L ρ (ContinuousLinearMap.id ℝ ℝ) (fun _ => 0)
    (fun _ => rfl) contDiffOn_const (fun _ _ => ⟨rfl, rfl⟩) 0).2.2.2 u hD x hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hc := (h16 L).2.2.2.2.2.2.2.2.2 y hy
  exact ⟨y, hc.1, hc.2, h1, h2⟩

end TubeModelComparison
end MonopoleEquations
