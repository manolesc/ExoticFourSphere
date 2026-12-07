import MonopoleEquations.ThinTubeGluing.TubeDeckSymmetries
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isEquivariantPointwisePerturbation_add {N₁ N₂ : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} (h₁ : IsEquivariantPointwisePerturbation B (fun _ => N₁)) (h₂ : IsEquivariantPointwisePerturbation B (fun _ => N₂)) :
    IsEquivariantPointwisePerturbation B (fun _ => N₁ + N₂) := by
  refine ⟨⟨fun a => ?_, fun t a b x hx v => ?_⟩, fun t a x hx g hg v => ?_⟩
  · exact (h₁.isSmoothFibreMapFamily.contDiffOn a).add (h₂.isSmoothFibreMapFamily.contDiffOn a)
  · simp only [Pi.add_apply]
    rw [h₁.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v, h₂.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v, map_add]
  · simp only [Pi.add_apply]
    rw [h₁.apply_groupAction_eq t a x hx g hg v, h₂.apply_groupAction_eq t a x hx g hg v]
    simp only [FibreAlgebra.actOnEquation, WithLp.add_fst, WithLp.add_snd, map_add]
    rfl
end

theorem isEquivariantPointwisePerturbation_structurePerturbation [Fact PinnedPerturbationAdmissible] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (S : ConformalStructureData B) (Ω : Set X) (lam : X → ℝ) (hok : S.Admissible Ω)
    (hlam : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam) (hlamΩ : ∀ p, lam p ≠ 1 → p ∈ Ω) :
    IsEquivariantPointwisePerturbation B (fun _ => S.pinnedPerturbation n 1 lam) := by
  have hP : IsSmoothStructureFamily (fun _ : ℝ => S) := ⟨fun a => (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn
      (fun z hz => hz.2), hok.contMDiff_conformalFactor.comp contMDiff_snd, hok.contMDiff_cutoff.comp contMDiff_snd, hok.contMDiff_depth.comp contMDiff_snd⟩
  exact ((Fact.out : PinnedPerturbationAdmissible) δ₀ n hT X 𝒜 B (fun _ => S) Ω (fun _ => 1) (fun _ => lam) hP (fun _ => hok)
    contDiff_const (hlam.comp contMDiff_snd) (fun _ p hp => hlamΩ p hp)).1

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem isSmoothConfigurationOver_univ {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) : M.IsSmoothConfigurationOn univ c := by
  have hO : LocalNotionsUnivIffAndRestrict := @Fact.out LocalNotionsUnivIffAndRestrict inferInstance
  exact (hO M firstRepCouplings c c).1.2 hc

theorem mem_tube_inter_preimage_univ (T : TubeCoveringChart M Ω L ρ) {x : RealFourSpace} (hx : x ∈ tube ρ) : x ∈ tube ρ ∩ T.coveringMap ⁻¹' univ := ⟨hx, trivial⟩

theorem contDiffOn_pullbackConfig_and_isDeckEquivariantField [Fact TubeChartPullbackOperatorProperties] (T : TubeCoveringChart M Ω L ρ) (hd : B.HasDiagonalTransitions) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) :
    ContDiffOn ℝ ∞ (T.pullbackConfig c) (tube ρ) ∧ IsDeckEquivariantField L ρ screwMotionLift (T.pullbackConfig c) := by
  obtain ⟨-, -, -, -, hY, -⟩ := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hd
  obtain ⟨-, -, -, hc'⟩ := hY univ isOpen_univ
  obtain ⟨h1, h2, -⟩ := hc' c (isSmoothConfigurationOver_univ hc)
  exact ⟨h1.mono fun x hx => mem_tube_inter_preimage_univ T hx, fun x hx => ⟨(h2 x (mem_tube_inter_preimage_univ T hx)).1, (h2 x (mem_tube_inter_preimage_univ T hx)).2.1⟩⟩

theorem solvesOn_pullback_and_isTubeBackground [Fact TubeChartPullbackOperatorProperties] (T : TubeCoveringChart M Ω L ρ) (hd : B.HasDiagonalTransitions) {N : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)}
    (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsPerturbedSolution firstRepCouplings 0 N c) :
    SolvesOn branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) (tube ρ) (T.pullbackConfig c) ∧ IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) := by
  obtain ⟨-, hBg, -, -, -, hs⟩ := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hd
  exact ⟨((hs c N hN hc.1).2.1 hc), hBg N hN⟩

end

theorem orthonormalFrame_isSmoothOn_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, h11, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact ⟨(h11 ρ).1, h1.contDiffOn.mono (subset_univ _), fun x _ => h1.isInvertible x trivial⟩

theorem isOpen_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h11 ρ).1

theorem isDeckEquivariantField_zero (L : DeckLattice) (ρ : ℝ) (h : GaugeAmbientAlgebra 2 2) : IsDeckEquivariantField L ρ h (0 : RealFourSpace → FieldSpace) :=
  fun x _ => ⟨by simp, rfl⟩

theorem isDeckGaugeIntertwiner_star [Fact DeformationOperatorDeckEquivariance] {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} (hBg : IsTubeBackground L ρ e N)
    {h h' : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) {H : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hH : IsDeckGaugeIntertwiner L ρ h h' H) : IsDeckGaugeIntertwiner L ρ h' h (fun x => star (H x)) :=
  (((Fact.out : DeformationOperatorDeckEquivariance) L ρ e N hBg).2 h hh 0 contDiffOn_const (isDeckEquivariantField_zero L ρ h)).2.2.2.2.2.2.2.2 h' hh' H hH |>.2.1

theorem solvesOn_fieldGaugeTransform_and_isDeckEquivariantField [Fact DeformationOperatorDeckEquivariance] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace}
    (hBg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N) {h h' : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2))
    {G : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG : IsDeckGaugeIntertwiner L ρ h h' G) {w : RealFourSpace → FieldSpace} (hw : SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) w) (hwe : IsDeckEquivariantField L ρ h w) :
    SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G w) ∧ IsDeckEquivariantField L ρ h' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G w) := by
  have hop := ((Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) N w (orthonormalFrame_isSmoothOn_tube ρ) hBg.contDiffOn_rhs hw.1 hBg.map_groupAction).2.2.2.2.2 G hG.isSmoothUnitaryOn
  exact ⟨hop.2.1 hw, ((((Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame N hBg).2 h hh w hw.1 hwe).2.2.2.2.2.2.2.2 h' hh' G hG).1⟩

end TubeModelComparison
end MonopoleEquations
