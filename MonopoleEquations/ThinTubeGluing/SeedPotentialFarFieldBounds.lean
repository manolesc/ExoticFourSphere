import MonopoleEquations.ThinTubeGluing.SeedPotentialSmoothPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter Complex
noncomputable section
namespace MonopoleEquations
namespace RotatedPowerFrameChange
open PlanarFieldEquations DeckPeriodicTubeSolutions FieldPullbackCovariance

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

theorem pullbackGaugeTerm_eq_zero_of_cutoff_eq_one [Fact TubeChartPullbackViaAnyLift] [Fact CoverCoordinateDeckProperties] [Fact ExactTubeSeedProperties] (n : RepresentationSpace → RankTwoGaugeAlgebra) {S : ConformalStructureData B} {Ω : Set X}
    {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ) (hok : S.Admissible Ω)
    (hH : ∀ x ∈ tube ρ, (S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) ∧ (threeHalvesRadius x ≤ 1 → S.cutoff (T.coveringMap x) = 0))
    (lam : X → ℝ) {x : RealFourSpace} (hx : x ∈ tube ρ) (hl : lam (T.coveringMap x) = 1) : T.pullbackPerturbation (S.pinnedPerturbation n 1 lam) x = 0 := by
  have h𝒜 : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  set a := 𝒜.chartIndex (T.coveringMap x) with ha_def
  have ha : T.coveringMap x ∈ (𝒜.chart a).source := h𝒜.mem_chart_chartIndex_source _
  set y := 𝒜.chart a (T.coveringMap x) with hy_def
  have hly : 𝒜.localize lam a y = 1 := by
    show lam ((𝒜.chart a).symm (𝒜.chart a (T.coveringMap x))) = 1
    rw [(𝒜.chart a).left_inv ha, hl]
  have hρy : 𝒜.localize S.cutoff a y = S.cutoff (T.coveringMap x) := by
    show S.cutoff ((𝒜.chart a).symm (𝒜.chart a (T.coveringMap x))) = _
    rw [(𝒜.chart a).left_inv ha]
  have hfc := localize_eventuallyEq_const (hH x hx).1 ha
  have hcase : S.cutoff (T.coveringMap x) = 0 ∨ ((S.metric.frame a).connectionFormJKPart y = 0 ∧ quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) y = unitSelfDualI) := by
    by_cases hs : 1 < threeHalvesRadius x
    · exact Or.inr (connectionFormJKPart_eq_zero_and_selfDualCurvature_eq T hok hx hs (hH x hx).1 ha)
    · exact Or.inl ((hH x hx).2 (not_lt.1 hs))
  have hF : ∀ v b, curvatureEquationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => 1 * 𝒜.localize S.cutoff a y) (𝒜.localize lam a) b (y, v) = 0 := by
    intro v b
    simp only [curvatureEquationRhs, hly, hρy]
    rcases hcase with h | ⟨-, h⟩ <;> simp [h]
  have hD : ∀ v, chiralEquationRhs (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => 1 * 𝒜.localize S.cutoff a y) (y, v) = 0 := by
    intro v
    have hd0 : ∀ i, (S.metric.frame a).directionalDeriv i (𝒜.localize S.conformalFactor a) y = 0 := fun i => directionalDeriv_eq_zero_of_eventuallyEq_const hfc _ i
    simp only [chiralEquationRhs, hρy, hd0, zero_smul, Finset.sum_const_zero, smul_zero, zero_add]
    rcases hcase with h | ⟨h, -⟩ <;> simp [h]
  have hN0 : ∀ v, S.pinnedPerturbation n 1 lam a y v = 0 := by
    intro v
    show WithLp.toLp 2 (WithLp.toLp 2 fun b => curvatureEquationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a)
      (fun y => 1 * 𝒜.localize S.cutoff a y) (𝒜.localize lam a) b (y, v),
      chiralEquationRhs (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => 1 * 𝒜.localize S.cutoff a y) (y, v)) = 0
    simp only [hF, hD]
    rfl
  funext v
  show equationSymmetryAction (T.chosenLift x x) (S.pinnedPerturbation n 1 lam a y (bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift x x)) v)) = 0
  rw [hN0, map_zero]

theorem connectionFormJKPart_eq_zero_and_density_le_of_far [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] [Fact ExactTubeSeedProperties] {S : ConformalStructureData B} {Ω : Set X}
    {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ) (hok : S.Admissible Ω) {x : RealFourSpace} (hx : x ∈ tube ρ) (hs : 1 < threeHalvesRadius x)
    (hf : S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) {a : Fin 𝒜.numCharts} (ha : T.coveringMap x ∈ (𝒜.chart a).source) :
    (S.metric.frame a).connectionFormJKPart (𝒜.chart a (T.coveringMap x)) = 0 ∧ quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) (𝒜.chart a (T.coveringMap x)) = 0 ∧
      ∀ c, S.metric.IsSmoothConfiguration c → frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x ≤ S.localDefectDensity c a (𝒜.chart a (T.coveringMap x)) ∧
        framedDistSeedOrbit x (T.pullbackConfig c x).snd = distSeedOrbit (c.matterField a (𝒜.chart a (T.coveringMap x))) := by
  have hTS := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hok.hasDiagonalTransitions
  have h𝒜 : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hka := (connectionFormJKPart_eq_zero_and_selfDualCurvature_eq T hok hx hs hf ha).1
  have hta := quarterComplexGradient_eq_zero_of_eventuallyEq_const (localize_eventuallyEq_const hf ha) (S.metric.frame a)
  refine ⟨hka, hta, fun c hc => ⟨?_, ?_⟩⟩
  · have hO := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hok.hasDiagonalTransitions
    have h5 := (((hO.2.2.2.2.1 univ isOpen_univ).2.2.2 c (isSmoothConfigurationOn_univ hc)).2.1 x (show x ∈ tube ρ ∩ T.coveringMap ⁻¹' univ from ⟨hx, trivial⟩)).2.2.2.2.1
    rw [h5]
    set i := 𝒜.chartIndex (T.coveringMap x)
    have hi : T.coveringMap x ∈ (𝒜.chart i).source := h𝒜.mem_chart_chartIndex_source _
    set yi := 𝒜.chart i (T.coveringMap x)
    set ya := 𝒜.chart a (T.coveringMap x)
    show frameDefectDensity (S.metric.frame i) (c.toFields i) yi ≤ _
    have hki := (connectionFormJKPart_eq_zero_and_selfDualCurvature_eq T hok hx hs hf hi).1
    have hti := quarterComplexGradient_eq_zero_of_eventuallyEq_const (localize_eventuallyEq_const hf hi) (S.metric.frame i)
    have hov : yi ∈ 𝒜.overlap i a := ⟨(𝒜.chart i).map_source hi, by
      show (𝒜.chart i).symm (𝒜.chart i (T.coveringMap x)) ∈ (𝒜.chart a).source
      rw [(𝒜.chart i).left_inv hi]; exact ha⟩
    have hUO : yi ∈ 𝒜.chartTargetOver Ω i := ⟨(𝒜.chart i).map_source hi, by
      show (𝒜.chart i).symm (𝒜.chart i (T.coveringMap x)) ∈ Ω
      rw [(𝒜.chart i).left_inv hi]; exact T.mem_of_one_lt_threeHalvesRadius x hx hs⟩
    have hψ : 𝒜.transition i a yi = ya := by
      show 𝒜.chart a ((𝒜.chart i).symm (𝒜.chart i (T.coveringMap x))) = _
      rw [(𝒜.chart i).left_inv hi]
    have hcov := (DiagonalTransitionInvariance.twistedCovariantDeriv_transition_and_norm_eq (@Fact.out TwistedConnectionCovariance _) bifundamentalDoubletFirstRep_isQuaternionicUnitary h𝒜 hok hc i a yi ⟨hov, hUO⟩).2
    have hfM := ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (S.metric.isTransition i a) (hc.isConnection.smooth a)
      (fun y hy => hc.isConnection.eq_transitionPotential i a y hy) yi hov).2.2.2.2.2.1
    have hΦ : c.matterField i yi = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition i a yi) (c.matterField a (𝒜.transition i a yi)) := hc.isSmoothSection.2 i a yi hov
    have hun := (S.metric.isTransition i a).mem_unitary yi hov
    have hn := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_isQuaternionicUnitary hun).1
    have hq := ((WarpedFrameAndMetricProperties.frameChangeActionProperties_holds.1 _ 1 hun (one_mem _)).2.2.2.2.2.2.2.2) 1 3
    rw [hψ] at hcov hfM hΦ
    have hpol : doubletFirstDefect 1 3 (c.matterField a ya) + (‖c.matterField a ya‖ ^ 2 - 3) ^ 2 ≤ seedOrbitPolynomial (c.matterField a ya) := by
      simp only [seedOrbitPolynomial]; nlinarith [sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap (c.matterField a ya) 1‖, sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap (c.matterField a ya) 2‖]
    show ‖covariantDeriv (S.metric.frame i) (bifundamentalDoubletFirstRep.positiveSpinorConnection (S.metric.frame i) (c.potential i)) (c.matterField i) yi‖ ^ 2 + ‖antiSelfDualFieldStrength (S.metric.frame i) (c.potential i) yi‖ ^ 2 +
      doubletFirstDefect 1 3 (c.matterField i yi) + (‖c.matterField i yi‖ ^ 2 - 3) ^ 2 ≤
      ‖twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) ya‖ ^ 2 + seedOrbitPolynomial (c.matterField a ya) + ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) ya‖ ^ 2
    rw [covDeriv_eq_of_connectionFormJKPart_eq_zero hki hti, hcov, hfM, hΦ, hn, hq]
    linarith
  · obtain ⟨k, W, hL, hxW⟩ := hTS.1 a x ⟨hx, ha⟩
    have hcl := (hTS.2 a W k hL).2 x hxW univ isOpen_univ trivial
    rw [hcl.1 c (isSmoothConfigurationOn_univ hc)]
    exact (hcl.2.2.2.2.2.2 hs hok.normalizesImagIOn).2 _
end

end RotatedPowerFrameChange
end MonopoleEquations
