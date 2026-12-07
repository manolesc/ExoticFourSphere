import MonopoleEquations.ThinTubeGluing.SeedTransitionPotentialBranchedFrame
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter Complex
noncomputable section
namespace MonopoleEquations
namespace RotatedPowerFrameChange
open PlanarFieldEquations DeckPeriodicTubeSolutions FieldPullbackCovariance

theorem covDeriv_eq_of_connectionFormJKPart_eq_zero {e : Frame} {f : RealFourSpace → ℝ} {A : GaugePotential 2 2} {Φ : RealFourSpace → RepresentationSpace} {y : RealFourSpace} (hk : e.connectionFormJKPart y = 0)
    (ht : quarterComplexGradient e f y = 0) : covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ y = twistedCovariantDeriv e f A Φ y := by
  have hsp : ∀ j, e.selfDualConnectionForm y j = e.connectionFormICoeff y j • imaginaryUnits 0 := by
    intro j
    have := congrArg (fun w : CotangentTensor ℍ => w j) hk
    simp only [Frame.connectionFormJKPart, PiLp.toLp_apply, PiLp.zero_apply] at this
    exact sub_eq_zero.1 this
  have ht' : ∀ j, quarterComplexGradient e f y j = 0 := fun j => by rw [ht]; rfl
  ext1 j
  simp only [covariantDeriv, twistedCovariantDeriv, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.twistedConnection, PiLp.toLp_apply, ContinuousLinearMap.add_apply, hsp,
    map_smul, ht', add_zero, ContinuousLinearMap.smul_apply]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isSmoothConfigurationOn_univ {M : CompatibleMetric B} {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfiguration c) : M.IsSmoothConfigurationOn univ c :=
  ⟨fun a => (hc.isConnection.smooth a).mono inter_subset_left, fun a => (hc.isSmoothSection.1 a).mono inter_subset_left,
    fun a b x hx => ⟨hc.isConnection.eq_transitionPotential a b x hx.1, hc.isSmoothSection.2 a b x hx.1⟩⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

theorem isSmoothConfigurationOn_seedPotential [Fact SeedAndUnitaryGaugeReduction] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {S : ConformalStructureData B} {Ω : Set X}
    (hok : S.Admissible Ω) :
    S.metric.IsSmoothConfigurationOn Ω (⟨fun a => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a), fun _ _ => firstRepBasePointAtOne⟩ : Configuration 𝒜 2 2 RepresentationSpace) := by
  have h𝒜 : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hSB := @Fact.out SeedAndUnitaryGaugeReduction _
  have hE := (Fact.out : FieldEquationTransitionCovariance)
  refine ⟨fun a => ?_, fun a => contDiffOn_const, fun a b x hx => ⟨?_, ?_⟩⟩
  · have hUO := h𝒜.isOpen_chartImage Ω hok.isOpen a
    exact (hSB (S.metric.frame a) (𝒜.chartTargetOver Ω a) (𝒜.localize S.conformalFactor a)
      (QuasiChartPullback.isSmoothOn_mono (S.metric.frame_isSmoothOn a) hUO inter_subset_left)
      ((h𝒜.isSmooth_localize hok.contMDiff_conformalFactor a).mono inter_subset_left)).2.2.2.1
  · have hU1 : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) := (h𝒜.isOpen_overlap a b).inter (h𝒜.isOpen_chartImage Ω hok.isOpen a)
    have htr := DiagonalTransitionInvariance.isTransition_restrict (S.metric.isTransition a b) hU1 inter_subset_left (h𝒜.isOpen_chartTarget b) subset_rfl
      (fun y hy => (S.metric.isTransition a b).isLocalIsometry.mapsTo hy.1)
    exact DiagonalTransitionInvariance.seedPotential_eq_transitionPotential (@Fact.out TwistedConnectionCovariance _) hSB hE bifundamentalDoubletFirstRep_isQuaternionicUnitary (@Fact.out FirstRepBasePointOrbitMapBijective _) hT htr
      (fun y hy => DiagonalTransitionInvariance.isDiagonalUnitaryTransition_liftedTransition hok hy.1 hy.2)
      ((h𝒜.isSmooth_localize hok.contMDiff_conformalFactor a).mono (fun y hy => h𝒜.overlap_subset a b hy.1))
      (h𝒜.isSmooth_localize hok.contMDiff_conformalFactor b) (fun y hy => (DiagonalTransitionInvariance.localize_transition S.conformalFactor hy.1).symm) x hx
  · exact (DiagonalTransitionInvariance.positiveAction_firstRepBasePointAtOne hE bifundamentalDoubletFirstRep_isQuaternionicUnitary hT (DiagonalTransitionInvariance.isDiagonalUnitaryTransition_liftedTransition hok hx.1 hx.2)).symm

theorem pullbackConfig_seed_eq_toBranchedFrame [Fact TubeChartPullbackViaAnyLift] [Fact CoverCoordinateDeckProperties] [Fact ExactTubeSeedProperties] [Fact SeedAndUnitaryGaugeReduction] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}
    (hT : OrbitTubularNeighborhood δ₀ n) {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ) (hok : S.Admissible Ω)
    {x : RealFourSpace} (hx : x ∈ tube ρ) (hs : 1 < threeHalvesRadius x) (hf : S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) :
    T.pullbackConfig ⟨fun a => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a), fun _ _ => firstRepBasePointAtOne⟩ x = toBranchedFrame baseType hyperbolicProductSeed (planeComplexCoord x) := by
  have hTS := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hok.hasDiagonalTransitions
  have h𝒜 : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have ha : T.coveringMap x ∈ (𝒜.chart (𝒜.chartIndex (T.coveringMap x))).source := h𝒜.mem_chart_chartIndex_source _
  obtain ⟨k, W, hL, hxW⟩ := hTS.1 _ x ⟨hx, ha⟩
  have hpc := ((hTS.2 _ W k hL).2 x hxW Ω hok.isOpen (T.mem_of_one_lt_threeHalvesRadius x hx hs)).1 _ (isSmoothConfigurationOn_seedPotential hT hok)
  obtain ⟨e1, e2⟩ := transitionPotential_seedPotential_eq_of_one_lt_threeHalvesRadius hT T hok hs hf hL hxW
  rw [hpc]
  show WithLp.toLp 2 (transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart (𝒜.chartIndex (T.coveringMap x)) ∘ T.coveringMap) k
    (seedPotential (S.metric.frame (𝒜.chartIndex (T.coveringMap x))) (𝒜.localize S.conformalFactor (𝒜.chartIndex (T.coveringMap x)))) x, bifundamentalDoubletFirstRep.positiveAction (k x) firstRepBasePointAtOne) = _
  rw [e1, e2, toLp_transitionPotential_seed_eq_toBranchedFrame (complexCoord_ne_zero_of_one_lt_threeHalvesRadius hs)]

end
end RotatedPowerFrameChange
end MonopoleEquations
