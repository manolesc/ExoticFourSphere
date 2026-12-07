import MonopoleEquations.APrioriEstimates.TwistedConnectionSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace DiagonalTransitionInvariance

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem chart_symm_transition_apply {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := (𝒜.chart b).left_inv hx.2

theorem isDiagonalUnitaryTransition_liftedTransition {S : ConformalStructureData B} {Ω : Set X} (hok : S.Admissible Ω) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) (hxΩ : x ∈ 𝒜.chartTargetOver Ω a) : IsDiagonalUnitaryTransition (B.liftedTransition a b x) :=
  ⟨hok.hasDiagonalTransitions a b x hx, (S.metric.isTransition a b).mem_unitary x hx, hok.normalizesImagIOn a b x ⟨hx, hxΩ⟩⟩

theorem twistedCovariantDeriv_transition_and_norm_eq (hW : TwistedConnectionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (h𝒜 : 𝒜.IsAdmissible) {S : ConformalStructureData B} {Ω : Set X}
    (hok : S.Admissible Ω) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) (a b : Fin 𝒜.numCharts) :
    ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a,
      twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x)
        (bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x)) (twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (c.potential b) (c.matterField b) (𝒜.transition a b x)) ∧
      ‖twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x‖ =
        ‖twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (c.potential b) (c.matterField b) (𝒜.transition a b x)‖ := by
  have hU1 : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) := (h𝒜.isOpen_overlap a b).inter (h𝒜.isOpen_chartImage Ω hok.isOpen a)
  have htr := isTransition_restrict (S.metric.isTransition a b) hU1 inter_subset_left (h𝒜.isOpen_chartTarget b) subset_rfl
    (fun y hy => (S.metric.isTransition a b).isLocalIsometry.mapsTo hy.1)
  have hfb : ContDiffOn ℝ ∞ (𝒜.localize S.conformalFactor b) (𝒜.chartTarget b) := h𝒜.isSmooth_localize hok.contMDiff_conformalFactor b
  have wc := hW (P := bifundamentalDoubletFirstRep) (1 / 4) hV htr (fun y hy => hok.normalizesImagIOn a b y hy) (hc.isConnection.smooth b) hfb
    (hc.isSmoothSection.1 b) (fun y hy => hc.isConnection.eq_transitionPotential a b y hy.1) (fun y hy => (localize_transition S.conformalFactor hy.1).symm)
    (fun y hy => hc.isSmoothSection.2 a b y hy.1)
  intro x hx
  exact ⟨(wc.2 x hx).1, (wc.2 x hx).2.1⟩

theorem continuousOn_twistedCovariantDeriv (hSB : SeedAndUnitaryGaugeReduction) (h𝒜 : 𝒜.IsAdmissible) {S : ConformalStructureData B} {Ω : Set X} (hok : S.Admissible Ω)
    {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) (a : Fin 𝒜.numCharts) :
    ContinuousOn (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a)) (𝒜.chartTarget a) :=
  (contDiffOn_covariantDeriv (S.metric.frame_isSmoothOn a) (contDiffOn_twistedConnection bifundamentalDoubletFirstRep (S.metric.frame_isSmoothOn a) (hc.isConnection.smooth a)
    (hSB (S.metric.frame a) (𝒜.chartTarget a) (𝒜.localize S.conformalFactor a) (S.metric.frame_isSmoothOn a) (h𝒜.isSmooth_localize hok.contMDiff_conformalFactor a)).1)
    (hc.isSmoothSection.1 a)).continuousOn

theorem isContinuous_localized_densities (hW : TwistedConnectionCovariance) (hSB : SeedAndUnitaryGaugeReduction) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hE : FieldEquationTransitionCovariance) (hS : PrincipalSymbolEquivariance)
    (hP : SeedOrbitPolynomialBound) (hMA : HasSmoothOperations) {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] (h𝒜 : 𝒜.IsAdmissible)
    {S : ConformalStructureData B} {Ω : Set X} (hok : S.Admissible Ω) (c : Configuration 𝒜 2 2 RepresentationSpace) (hc : S.metric.IsSmoothConfiguration c) :
    𝒜.IsContinuous (S.antiSelfDualFieldStrengthSq c) ∧ 𝒜.IsContinuous (fun a x => ‖c.matterField a x‖) ∧ ∀ u : X → ℝ, Continuous u →
    tsupport u ⊆ Ω → 𝒜.IsContinuous (fun a x => 𝒜.localize u a x * S.localDefectDensity c a x) ∧
      𝒜.IsContinuous (fun a x => 𝒜.localize u a x * S.sqResidual c a x) ∧
      𝒜.IsContinuous (fun a x => 𝒜.localize u a x * distSeedOrbit (c.matterField a x) ^ 2) ∧
      𝒜.IsContinuous fun a x => 𝒜.localize u a x * ‖twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x‖ ^ 2 := by
  have hsmooth := hMA S.metric firstRepCouplings hV
  have hfM : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x‖ = ‖antiSelfDualFieldStrength (S.metric.frame b) (c.potential b) (𝒜.transition a b x)‖ :=
    fun a b x hx => (hE.fieldStrength_transition (S.metric.isTransition a b) (hc.isConnection.smooth b) (fun y hy => hc.isConnection.eq_transitionPotential a b y hy)
      x hx).2.2.2.2.2.1
  have hfMc : ∀ a, ContinuousOn (fun x => antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x) (𝒜.chartTarget a) :=
    fun a => ((hsmooth.isSmoothSection_antiSelfDualFieldStrength hc.isConnection).1 a).continuousOn
  have hΦ : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ‖c.matterField a x‖ = ‖c.matterField b (𝒜.transition a b x)‖ := fun a b x hx => by
    rw [hc.isSmoothSection.2 a b x hx]; exact norm_positiveAction hE hV ((S.metric.isTransition a b).mem_unitary x hx) _
  have hΦc : ∀ a, ContinuousOn (c.matterField a) (𝒜.chartTarget a) := fun a => (hc.isSmoothSection.1 a).continuousOn
  refine ⟨isContinuous_of_continuousOn_of_transition_eq (fun a => ((hfMc a).norm).pow 2) (fun a b x hx => by
    show ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x‖ ^ 2 = ‖antiSelfDualFieldStrength (S.metric.frame b) (c.potential b) (𝒜.transition a b x)‖ ^ 2; rw [hfM a b x hx]),
    isContinuous_of_continuousOn_of_transition_eq (fun a => (hΦc a).norm) hΦ, fun u hu hs => ?_⟩
  have hcov := twistedCovariantDeriv_transition_and_norm_eq hW hV h𝒜 hok hc
  have hcovc := continuousOn_twistedCovariantDeriv hSB h𝒜 hok hc
  have hsub : ∀ a, 𝒜.chartTargetOver Ω a ⊆ 𝒜.chartTarget a := fun a => inter_subset_left
  have hpolc : ∀ a, ContinuousOn (fun x => seedOrbitPolynomial (c.matterField a x)) (𝒜.chartTarget a) :=
    fun a => hP.2.1.comp_continuousOn (hΦc a)
  have hdUc : ∀ a, ContinuousOn (fun x => distSeedOrbit (c.matterField a x)) (𝒜.chartTarget a) :=
    fun a => (continuous_infDist_pt seedOrbit).comp_continuousOn (hΦc a)
  have hswc : ∀ a, ContinuousOn (fun x => bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x) (𝒜.chartTarget a) :=
    fun a => ((hsmooth.isSmoothSection_curvatureResidual hc).1 a).continuousOn
  have hsymb : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a,
      ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x)‖ =
        ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (c.potential b) (c.matterField b) (𝒜.transition a b x))‖ := by
    intro a b x hx
    have hu := (S.metric.isTransition a b).mem_unitary x hx.1
    rw [(hcov a b x hx).1]
    have := congrArg (fun L => L (twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (c.potential b) (c.matterField b) (𝒜.transition a b x)))
      (hS.symbol_equivariant hV hu).1
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [show SpinGaugeMonoid.frameChange (B.liftedTransition a b) x = leftRightMulCLM (star (B.liftedTransition a b x).1) (star (B.liftedTransition a b x).2.1) from rfl, this]
    exact (hE.norm_action_of_mem_unitary hV hu).2.1 _
  have hsw : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x‖ =
      ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame b) (c.potential b) (c.matterField b) (𝒜.transition a b x)‖ := by
    intro a b x hx
    have hu := (S.metric.isTransition a b).mem_unitary x hx
    have hn := hE.norm_action_of_mem_unitary hV hu
    rw [((hE.chiralOperator_transition hV (S.metric.isTransition a b) (hc.isConnection.smooth b) (hc.isSmoothSection.1 b)
      (fun y hy => hc.isConnection.eq_transitionPotential a b y hy)).1 (fun y hy => hc.isSmoothSection.2 a b y hy) x hx).2 firstRepCouplings]
    exact (hE.selfDualTensorMap_comp (B.liftedTransition a b x).1 1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) (1 : RankTwoGaugeAlgebra →L[ℝ] RankTwoGaugeAlgebra)).2.2.2 hn.2.2.2.1 hn.2.2.1 _
  refine ⟨isContinuous_mul_of_tsupport_subset h𝒜 hu hok.isOpen hs (fun a => ?_) (fun a b x hx => ?_),
    isContinuous_mul_of_tsupport_subset h𝒜 hu hok.isOpen hs (fun a => ?_) (fun a b x hx => ?_),
    isContinuous_mul_of_tsupport_subset h𝒜 hu hok.isOpen hs (fun a => ?_) (fun a b x hx => ?_),
    isContinuous_mul_of_tsupport_subset h𝒜 hu hok.isOpen hs (fun a => ?_) (fun a b x hx => ?_)⟩
  · exact ((((hcovc a).norm.pow 2).add (hpolc a)).add ((hfMc a).norm.pow 2)).mono (hsub a)
  · have hd := isDiagonalUnitaryTransition_liftedTransition hok hx.1 hx.2
    show ‖twistedCovariantDeriv _ _ _ _ x‖ ^ 2 + seedOrbitPolynomial (c.matterField a x) + ‖antiSelfDualFieldStrength _ _ x‖ ^ 2 =
      ‖twistedCovariantDeriv _ _ _ _ (𝒜.transition a b x)‖ ^ 2 + seedOrbitPolynomial (c.matterField b (𝒜.transition a b x)) + ‖antiSelfDualFieldStrength _ _ (𝒜.transition a b x)‖ ^ 2
    rw [(hcov a b x hx).2, hfM a b x hx.1, hc.isSmoothSection.2 a b x hx.1]
    erw [seedOrbitPolynomial_positiveAction hE hV hP hd]
  · exact ((((principalSymbol bifundamentalDoubletFirstRep.symbol).continuous.comp_continuousOn (hcovc a)).norm.pow 2).add
      ((hswc a).norm.pow 2)).mono (hsub a)
  · show ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv _ _ _ _ x)‖ ^ 2 + ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings _ _ _ x‖ ^ 2 =
      ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv _ _ _ _ (𝒜.transition a b x))‖ ^ 2 + ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings _ _ _ (𝒜.transition a b x)‖ ^ 2
    rw [hsymb a b x hx, hsw a b x hx.1]
  · exact ((hdUc a).pow 2).mono (hsub a)
  · have hd := isDiagonalUnitaryTransition_liftedTransition hok hx.1 hx.2
    show distSeedOrbit (c.matterField a x) ^ 2 = distSeedOrbit (c.matterField b (𝒜.transition a b x)) ^ 2
    rw [hc.isSmoothSection.2 a b x hx.1]
    erw [distSeedOrbit_positiveAction hE hV hT hd]
  · exact ((hcovc a).norm.pow 2).mono (hsub a)
  · show ‖twistedCovariantDeriv _ _ _ _ x‖ ^ 2 = ‖twistedCovariantDeriv _ _ _ _ (𝒜.transition a b x)‖ ^ 2
    rw [(hcov a b x hx).2]

end DiagonalTransitionInvariance
end MonopoleEquations
