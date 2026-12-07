import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PushforwardConvexCombination

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem equationFibreAction_smul_add_smul (w : FibreAlgebra r s V) (c d : ℝ) (y y' : EquationFibre r s V) :
    w.actOnEquation (c • y + d • y') = c • w.actOnEquation y + d • w.actOnEquation y' := by
  simp [FibreAlgebra.actOnEquation]
  rfl

theorem isEquivariantPointwisePerturbation_smul_add_smul {N N' : 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) (hN' : IsEquivariantPointwisePerturbation B (fun _ => N'))
    (c d : ℝ) : IsEquivariantPointwisePerturbation B (fun _ => c • N + d • N') := by
  refine ⟨⟨fun a => ?_, fun t a b x hx v => ?_⟩, fun t a x hx g hg v => ?_⟩
  · have h1 := (hN.isSmoothFibreMapFamily.contDiffOn a).const_smul c
    have h2 := (hN'.isSmoothFibreMapFamily.contDiffOn a).const_smul d
    exact h1.add h2
  · have e1 := hN.isSmoothFibreMapFamily.apply_transition_eq 0 a b x hx v
    have e2 := hN'.isSmoothFibreMapFamily.apply_transition_eq 0 a b x hx v
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul] at e1 e2 ⊢
    rw [e1, e2]
  · have e1 := hN.apply_groupAction_eq 0 a x hx g hg v
    have e2 := hN'.apply_groupAction_eq 0 a x hx g hg v
    simp only [Pi.add_apply, Pi.smul_apply] at e1 e2 ⊢
    rw [e1, e2, equationFibreAction_smul_add_smul]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ)

theorem norm_le_of_isPushforward_of_jetBoundedBy [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact RightHandSideProperties] [Fact FrameChangeActionProperties] (hD : B.HasDiagonalTransitions)
    {R₁ R₂ c : ℝ} {Nz : ℂ → MatterSpace → EquationSpace} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hP : T.IsPushforward R₁ R₂ Nz Xp)
    (hZ : JetBoundedBy 0 (fun _ => c) Nz) (hc : 0 ≤ c) : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, ‖Xp a y v‖ ≤ c := by
  intro a y hy v
  have hps : (𝒜.chart a).symm y ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hy
  have hpy : 𝒜.chart a ((𝒜.chart a).symm y) = y := (𝒜.chart a).right_inv hy
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hD
  by_cases hs : T.radius ((𝒜.chart a).symm y) < ρ
  · have hmem : (𝒜.chart a).symm y ∈ {p | T.radius p < ρ} := hs
    rw [hTop.2.2.2.1 ρ le_rfl] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    have hSp := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hD
    obtain ⟨k, W, hL, hxW⟩ := hSp.1 a x ⟨hx, by rw [Set.mem_preimage, hxe]; exact hps⟩
    have h2 := (hSp.2 a W k hL).2 x hxW univ isOpen_univ (mem_univ _)
    dsimp only at h2
    have hN := h2.2.2.2.2.2.1 Xp hP.isEquivariantPointwise v
    have hu : k x ∈ unitary (SpinGaugeMonoid 2 2) := hL.transition.mem_unitary x hxW
    rw [hP.pullback_eq x hx, hxe, hpy] at hN
    have hq := ((Fact.out : RightHandSideProperties).1 R₁ R₂ Nz hP.radii_bounds.1 hP.perturbation_admissible).2.2.2.2.1 (fun _ => c) hZ x (bifundamentalDoubletFirstRep.positiveAction (k x) v)
    rw [hN, ((Fact.out : FrameChangeActionProperties).1 _ _ hu hu).2.2.2.2.1] at hq
    exact hq
  · rw [hP.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo a y hy v (Or.inr (Or.inr (by linarith [hP.radii_bounds.2, not_lt.1 hs]))), norm_zero]
    exact hc
end

theorem integrableOn_volumeDensity_norm_threeHalvesPow_le [Fact BranchedCoverMetricProperties] (R : ℝ) : IntegrableOn branchedCoverMetric.volumeDensity {u : ℂ | ‖threeHalvesPow u‖ ≤ R} := by
  have hM := (Fact.out : BranchedCoverMetricProperties)
  have hσ : Continuous branchedCoverMetric.logConformalFactor := continuousOn_univ.mp hM.1.contDiffOn_logConformalFactor.continuousOn
  have hP : Continuous branchedCoverMetric.firstFiberWarp := continuousOn_univ.mp hM.1.contDiffOn_firstFiberWarp.continuousOn
  have hQ : Continuous branchedCoverMetric.secondFiberWarp := continuousOn_univ.mp hM.1.contDiffOn_secondFiberWarp.continuousOn
  have hc : Continuous branchedCoverMetric.volumeDensity := by
    unfold WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct
    fun_prop
  have hset : {u : ℂ | ‖threeHalvesPow u‖ ≤ R} = {u : ℂ | ‖u‖ ^ (3 / 2 : ℝ) ≤ R} := by
    ext u; simp only [Set.mem_ofPred_eq, (hM.2.1 u).1]
  have hK : IsCompact {u : ℂ | ‖threeHalvesPow u‖ ≤ R} := by
    rw [hset]
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le (continuous_norm.rpow_const (fun _ => Or.inr (by norm_num))) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max 1 R)).subset ?_
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu
      rw [Metric.mem_closedBall, dist_zero_right]
      rcases le_or_gt ‖u‖ 1 with h | h
      · exact h.trans (le_max_left _ _)
      · exact ((Real.self_le_rpow_of_one_le h.le (by norm_num)).trans hu).trans (le_max_right _ _)
  exact hc.continuousOn.integrableOn_compact hK

theorem volumeDensity_nonneg [Fact BranchedCoverMetricProperties] (u : ℂ) : 0 ≤ branchedCoverMetric.volumeDensity u := by
  have hM := (Fact.out : BranchedCoverMetricProperties)
  have := hM.1.fiberWarps_pos u (mem_univ _)
  unfold WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg this.1.le this.2.le)

theorem abs_add_abs_sq_le (a b : ℝ) : (|a| + |b|) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

end PushforwardConvexCombination
end MonopoleEquations
