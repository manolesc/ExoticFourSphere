import MonopoleEquations.ThinTubeGluing.RotatedPowerTransitionFactor
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter Complex
noncomputable section
namespace MonopoleEquations
namespace RotatedPowerFrameChange
open PlanarFieldEquations DeckPeriodicTubeSolutions FieldPullbackCovariance

theorem directionalDeriv_eq_zero_of_eventuallyEq_const {f : RealFourSpace → ℝ} {y : RealFourSpace} {c : ℝ} (h : f =ᶠ[𝓝 y] fun _ => c) (e : Frame) (i : Fin 4) :
    e.directionalDeriv i f y = 0 := by
  simp [Frame.directionalDeriv, h.fderiv_eq]

theorem covariantDeriv_zero_eq_zero_of_eventuallyEq_const {f : RealFourSpace → ℝ} {y : RealFourSpace} {c : ℝ} (h : f =ᶠ[𝓝 y] fun _ => c) (e : Frame) :
    covariantDeriv e (0 : Connection ℝ) f y = 0 := by
  ext1 i; simp [covariantDeriv, covariantDerivAlong, directionalDeriv_eq_zero_of_eventuallyEq_const h]

theorem quarterComplexGradient_eq_zero_of_eventuallyEq_const {f : RealFourSpace → ℝ} {y : RealFourSpace} {c : ℝ} (h : f =ᶠ[𝓝 y] fun _ => c) (e : Frame) :
    quarterComplexGradient e f y = 0 := by
  simp [quarterComplexGradient, Frame.scaledComplexGradient, covariantDeriv_zero_eq_zero_of_eventuallyEq_const h, complexStructure]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem localize_eventuallyEq_const {f : X → ℝ} {p : X} (hf : f =ᶠ[𝓝 p] fun _ => f p) {a : Fin 𝒜.numCharts}
    (ha : p ∈ (𝒜.chart a).source) : 𝒜.localize f a =ᶠ[𝓝 (𝒜.chart a p)] fun _ => f p := by
  have h := ((𝒜.chart a).continuousAt_symm ((𝒜.chart a).map_source ha)).tendsto
  rw [(𝒜.chart a).left_inv ha] at h
  exact h.eventually hf

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

theorem connectionFormJKPart_eq_zero_and_selfDualCurvature_eq [Fact TubeChartPullbackViaAnyLift] [Fact CoverCoordinateDeckProperties] [Fact ExactTubeSeedProperties] {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice}
    {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ) (hok : S.Admissible Ω) {x : RealFourSpace} (hx : x ∈ tube ρ) (hs : 1 < threeHalvesRadius x)
    (hf : S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) {a : Fin 𝒜.numCharts} (ha : T.coveringMap x ∈ (𝒜.chart a).source) :
    (S.metric.frame a).connectionFormJKPart (𝒜.chart a (T.coveringMap x)) = 0 ∧ quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) (𝒜.chart a (T.coveringMap x)) = unitSelfDualI := by
  have hTS := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hok.hasDiagonalTransitions
  obtain ⟨k, W, hL, hxW⟩ := hTS.1 a x ⟨hx, ha⟩
  obtain ⟨U', ψc, kc, hU'o, hz0, Tc, hD, hψc, hloc, -, -⟩ := exists_isTransition_factor_of_one_lt_threeHalvesRadius T hok hs hf hL hxW
  have h𝒜 : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hfa := h𝒜.isSmooth_localize hok.contMDiff_conformalFactor a
  have hSZ := (Fact.out : ExactTubeSeedProperties) (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x))) x) (by rw [norm_complexCoord_fiberwiseExtension_eq_threeHalvesRadius]; exact hs)
  refine ⟨?_, ?_⟩
  · have hW := @Fact.out TwistedConnectionCovariance _
    have wc := hW (P := bifundamentalDoubletFirstRep) (A := transitionPotential (warpedMetric 0).orthonormalFrame ψc kc 0) (A' := 0)
      (f := fun z => 𝒜.localize S.conformalFactor a (ψc z)) (f' := 𝒜.localize S.conformalFactor a) (Ψ := fun _ => 0) (Ψ' := fun _ => 0)
      (1 / 4) bifundamentalDoubletFirstRep_isQuaternionicUnitary Tc (fun z hz => (hD z hz).normalizesImagI) contDiffOn_const hfa contDiffOn_const
      (fun _ _ => rfl) (fun _ _ => rfl) (fun z _ => (map_zero _).symm)
    have h := (wc.2 _ hz0).2.2.1
    rw [hSZ.1, norm_zero, hψc] at h
    exact norm_eq_zero.1 h.symm
  · have h := QuasiChartPullback.norm_quarterTwistSelfDualCurvature_sub_eq_of_isTransition (f := fun _ => S.conformalFactor (T.coveringMap x)) Tc (fun z hz => (hD z hz).normalizesImagI) hfa
      (fun z hz => (hloc z hz).symm) hz0
    rw [(hSZ.2.1 (S.conformalFactor (T.coveringMap x))).1, sub_self, norm_zero, hψc] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 h.symm)

theorem transitionPotential_seedPotential_eq_of_one_lt_threeHalvesRadius [Fact TubeChartPullbackViaAnyLift] [Fact CoverCoordinateDeckProperties] [Fact ExactTubeSeedProperties] [Fact SeedAndUnitaryGaugeReduction] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ) (hok : S.Admissible Ω) {x : RealFourSpace}
    (hs : 1 < threeHalvesRadius x) (hf : S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) {a : Fin 𝒜.numCharts} {k : RealFourSpace → SpinGaugeMonoid 2 2}
    {W : Set RealFourSpace} (hL : T.DiagonalLift a W k) (hxW : x ∈ W) :
    transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart a ∘ T.coveringMap) k (seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) x =
      transitionPotential branchedCoverMetric.orthonormalFrame (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x)))) (diagonalFrameChange (arg (planeComplexCoord x))) (liftedPotential hyperbolicProductSeed) x ∧
    bifundamentalDoubletFirstRep.positiveAction (k x) firstRepBasePointAtOne = bifundamentalDoubletFirstRep.positiveAction (diagonalFrameChange (arg (planeComplexCoord x)) x) firstRepBasePointAtOne := by
  obtain ⟨U', ψc, kc, hU'o, hz0, Tc, hD, hψc, hloc, hA, hk⟩ := exists_isTransition_factor_of_one_lt_threeHalvesRadius T hok hs hf hL hxW
  have h𝒜 : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hfa := h𝒜.isSmooth_localize hok.contMDiff_conformalFactor a
  have hSZ := (Fact.out : ExactTubeSeedProperties) (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x))) x) (by rw [norm_complexCoord_fiberwiseExtension_eq_threeHalvesRadius]; exact hs)
  have hE := (Fact.out : FieldEquationTransitionCovariance)
  have hsc := DiagonalTransitionInvariance.seedPotential_eq_transitionPotential (@Fact.out TwistedConnectionCovariance _) (@Fact.out SeedAndUnitaryGaugeReduction _) hE bifundamentalDoubletFirstRep_isQuaternionicUnitary
    (Fact.out : FirstRepBasePointOrbitMapBijective) hT (f := fun _ => S.conformalFactor (T.coveringMap x)) Tc hD contDiffOn_const hfa
    (fun z hz => (hloc z hz).symm)
  refine ⟨?_, ?_⟩
  · rw [hA]
    apply QuasiChartPullback.transA_apply_eq_of_apply_eq
    rw [← hsc _ hz0, (hSZ.2.1 (S.conformalFactor (T.coveringMap x))).2.2]
    rfl
  · rw [hk, (((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2 _ _).1]
    show bifundamentalDoubletFirstRep.positiveAction (diagonalFrameChange (arg (planeComplexCoord x)) x) (bifundamentalDoubletFirstRep.positiveAction (kc _) firstRepBasePointAtOne) = _
    rw [DiagonalTransitionInvariance.positiveAction_firstRepBasePointAtOne hE bifundamentalDoubletFirstRep_isQuaternionicUnitary hT (hD _ hz0)]
end

end RotatedPowerFrameChange
end MonopoleEquations
