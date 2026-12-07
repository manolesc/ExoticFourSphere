import MonopoleEquations.ThinTubeGluing.GlobalGaugeTransformation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem gaugeTransform_congr_of_eventuallyEq {e : Frame} {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} {A : GaugePotential 2 2} {y : RealFourSpace} (hg : g =ᶠ[𝓝 y] g') :
    gaugeTransform e g A y = gaugeTransform e g' A y := by
  simp only [gaugeTransform, Frame.directionalDeriv, hg.eq_of_nhds, hg.fderiv_eq]

theorem gaugeTransform_congr_of_potential_apply_eq {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {A A' : GaugePotential 2 2} {y : RealFourSpace} (h : A y = A' y) :
    gaugeTransform e g A y = gaugeTransform e g A' y := by
  simp only [gaugeTransform, h]

theorem gaugeTransform_const_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {e : Frame} {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) (A : GaugePotential 2 2) (y : RealFourSpace) :
    gaugeTransform e (fun _ => γ) A y = A y := by
  refine PiLp.ext fun i => ?_
  simp [gaugeTransform, Frame.directionalDeriv, adjointAction_eq_one_of_mem_ineffectiveKernel hγ]

theorem act_mul_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) (G : GaugeAmbientAlgebra 2 2) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction (γ * G) v = bifundamentalDoubletFirstRep.groupAction G v := by
  rw [groupAction_mul_apply, hγ.2]; rfl

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} {R : ℝ} {yy : Fin 4 → ℝ} {H H' : RealFourSpace → GaugeAmbientAlgebra 2 2} {c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace}
  {V : X → Set X} {A : X → Fin 𝒜.numCharts} {F : X → X → GaugeAmbientAlgebra 2 2}

theorem gaugeTransform_globalGaugeTransformation_eq_on_farZone [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact CoverCoordinateDeckProperties] (h : RealizationPairHypotheses T δ₀ n R yy H H' c₀ c₀')
    (hG : ∀ p, LocalGaugeEquivalence T R H H' c₀ c₀' p (V p) (A p) (F p)) {η : X → X → IneffectiveKernel}
    (hη1 : ∀ i, ∀ p ∈ V i, ∀ᶠ q in 𝓝 p, η i q = η i p)
    (hη : ∀ i j, ∀ p ∈ V i ∩ V j, kernelComparison B A F i j p * η j p = η i p) {a : Fin 𝒜.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒜.chartTargetOver (T.farZone R) a) :
    (S.metric.applyGauge (globalGaugeTransformation B A F η) c₀).potential a y = c₀'.potential a y ∧ (S.metric.applyGauge (globalGaugeTransformation B A F η) c₀).matterField a y = c₀'.matterField a y := by
  have hadm : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  obtain ⟨r, hr, u, hball, hu, hgu⟩ := h.isRealization.seed_on_farZone.locallyGaugeEquivalent_seed a y hy
  obtain ⟨r', hr', u', hball', hu', hgu'⟩ := h.second_isRealization.seed_on_farZone.locallyGaugeEquivalent_seed a y hy
  set r₀ := min r r'
  have hr₀ : 0 < r₀ := lt_min hr hr'
  have hb1 : ball y r₀ ⊆ ball y r := ball_subset_ball (min_le_left _ _)
  have hb2 : ball y r₀ ⊆ ball y r' := ball_subset_ball (min_le_right _ _)
  have hbUO : ball y r₀ ⊆ 𝒜.chartTargetOver (T.farZone R) a := fun z hz => hball (hb1 hz)
  set D : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun y' => star (u' y') * u y'
  have hcontD : ContDiffOn ℝ ∞ D (ball y r₀) := (contDiffOn_star (hu'.contDiffOn.mono hb2)).mul (hu.contDiffOn.mono hb1)
  have hDu : ∀ z ∈ ball y r₀, D z ∈ unitary (GaugeAmbientAlgebra 2 2) := fun z hz =>
    unitary_mul_mem (star_mem_unitary (hu'.mem_unitary z (hb2 hz))) (hu.mem_unitary z (hb1 hz))
  have hDc : ∀ z ∈ ball y r₀, bifundamentalDoubletFirstRep.groupAction (D z) (c₀.matterField a z) = c₀'.matterField a z := by
    intro z hz
    have e : bifundamentalDoubletFirstRep.groupAction (u z) (c₀.matterField a z) = firstRepBasePointAtOne := (hgu z (hb1 hz)).2
    have e' : bifundamentalDoubletFirstRep.groupAction (u' z) (c₀'.matterField a z) = firstRepBasePointAtOne := (hgu' z (hb2 hz)).2
    show bifundamentalDoubletFirstRep.groupAction (star (u' z) * u z) _ = _
    rw [groupAction_mul_apply, e, groupAction_star_apply_of_eq (hu'.mem_unitary z (hb2 hz)) e']
  have hyU : y ∈ 𝒜.chartTarget a := hy.1
  have hgc := contDiffAt_globalGaugeTransformation h hG hη1 hη hyU
  have hrat : ∀ᶠ z in 𝓝 y, globalGaugeTransformation B A F η a z * star (D z) ∈ ineffectiveKernel := by
    set q₀ := (𝒜.chart a).symm y
    have hq₀ : q₀ ∈ V q₀ := (hG q₀).mem
    have hUO : 𝒜.chartTargetOver (V q₀) a ∈ 𝓝 y := (hadm.isOpen_chartImage _ (hG q₀).isOpen a).mem_nhds ⟨hyU, hq₀⟩
    filter_upwards [hUO, isOpen_ball.mem_nhds (mem_ball_self hr₀)] with z hz hzb
    set q := (𝒜.chart a).symm z
    have hqa : q ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hz.1
    have hzq : z = 𝒜.chart a q := ((𝒜.chart a).right_inv hz.1).symm
    have hqo : q ∈ T.farZone R := (hbUO hzb).2
    have hqq : q ∈ (𝒜.chart (A q)).source := (hG q).subset_source (hG q).mem
    have c1 : CarriesMatterField c₀ c₀' a q (globalGaugeTransformation B A F η a z) := by
      have c0 := carriesMatterField_transportGauge S.metric h.isRealization.seed_on_farZone.isConfigurationOver h.second_isRealization.seed_on_farZone.isConfigurationOver hqo hqa hqq ((hG q).carries_of_mem_outer q (hG q).mem hqo)
      unfold CarriesMatterField at c0 ⊢
      rw [hzq, globalGaugeTransformation_chart_apply η hqa, act_mul_of_mem_ineffectiveKernel (star_mem_ineffectiveKernel (η q q).2)]
      exact c0
    have c2 : CarriesMatterField c₀ c₀' a q (D z) := by
      unfold CarriesMatterField; rw [← hzq]; exact hDc z hzb
    have hgu1 : globalGaugeTransformation B A F η a z ∈ unitary (GaugeAmbientAlgebra 2 2) := by
      rw [hzq, globalGaugeTransformation_chart_apply η hqa]
      exact unitary_mul_mem (mem_unitary_of_mem_ineffectiveKernel (star_mem_ineffectiveKernel (η q q).2)) (transportGauge_mem_unitary hqa hqq ((hG q).mem_unitary q (hG q).mem))
    exact mul_star_mem_ineffectiveKernel_of_carriesMatterField h.tube (h.second_isRealization.seed_on_farZone.locallyGaugeEquivalent_seed a) hqo hqa hgu1 (hDu z hzb) c1 c2
  have hcont : ContinuousAt (fun z => globalGaugeTransformation B A F η a z * star (D z)) y :=
    hgc.continuousAt.mul (hcontD.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))).star
  have hy0 := hrat.self_of_nhds
  have hloc : globalGaugeTransformation B A F η a =ᶠ[𝓝 y] fun z => (globalGaugeTransformation B A F η a y * star (D y)) * D z := by
    filter_upwards [hrat, hcont.eventually (Metric.ball_mem_nhds _ two_pos),
      isOpen_ball.mem_nhds (mem_ball_self hr₀)] with z hz hz2 hzb
    have hd : ‖globalGaugeTransformation B A F η a z * star (D z) - globalGaugeTransformation B A F η a y * star (D y)‖ < 2 := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.1 hz2
    rw [← eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two hz hy0 hd, mul_assoc, unitary_star_mul_self (hDu z hzb), mul_one]
  set γ := globalGaugeTransformation B A F η a y * star (D y)
  constructor
  · have hsub : ball y r₀ ⊆ 𝒜.chartTarget a := fun z hz => (hbUO hz).1
    have he : (S.metric.frame a).IsSmoothOn (ball y r₀) :=
      ⟨isOpen_ball, (S.metric.frame_isSmoothOn a).contDiffOn.mono hsub, fun z hz => (S.metric.frame_isSmoothOn a).isInvertible z (hsub hz)⟩
    have hA : ContDiffOn ℝ ∞ (c₀.potential a) (ball y r₀) := (h.isRealization.seed_on_farZone.isConfigurationOver.contDiffOn_potential a).mono hbUO
    have hA' : ContDiffOn ℝ ∞ (c₀'.potential a) (ball y r₀) := (h.second_isRealization.seed_on_farZone.isConfigurationOver.contDiffOn_potential a).mono hbUO
    have hU : IsSmoothUnitaryOn u (ball y r₀) := ⟨hu.contDiffOn.mono hb1, fun z hz => hu.mem_unitary z (hb1 hz)⟩
    have hU' : IsSmoothUnitaryOn u' (ball y r₀) := ⟨hu'.contDiffOn.mono hb2, fun z hz => hu'.mem_unitary z (hb2 hz)⟩
    have hUs' : IsSmoothUnitaryOn (fun z => star (u' z)) (ball y r₀) :=
      ⟨contDiffOn_star hU'.contDiffOn, fun z hz => star_mem_unitary (hU'.mem_unitary z hz)⟩
    have hUD : IsSmoothUnitaryOn D (ball y r₀) := ⟨hcontD, hDu⟩
    have hγ : IsSmoothUnitaryOn (fun _ : RealFourSpace => γ) (ball y r₀) := ⟨contDiffOn_const, fun _ _ => mem_unitary_of_mem_ineffectiveKernel hy0⟩
    have gc1 := (Fact.out : CurvatureGaugeCovariant) 2 2 (S.metric.frame a) (ball y r₀) (c₀.potential a) D he hA hUD
    have gc2 := (Fact.out : CurvatureGaugeCovariant) 2 2 (S.metric.frame a) (ball y r₀) (c₀.potential a) u he hA hU
    have gc3 := (Fact.out : CurvatureGaugeCovariant) 2 2 (S.metric.frame a) (ball y r₀) (c₀'.potential a) u' he hA' hU'
    have hyb : y ∈ ball y r₀ := mem_ball_self hr₀
    have e1 : gaugeTransform (S.metric.frame a) u (c₀.potential a) y = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y := (hgu y (hb1 hyb)).1
    have e2 : gaugeTransform (S.metric.frame a) u' (c₀'.potential a) y = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y := (hgu' y (hb2 hyb)).1
    show gaugeTransform (S.metric.frame a) (globalGaugeTransformation B A F η a) (c₀.potential a) y = c₀'.potential a y
    rw [gaugeTransform_congr_of_eventuallyEq hloc, ← gc1.2.2.2.1 (fun _ => γ) hγ hyb, gaugeTransform_const_of_mem_ineffectiveKernel hy0, ← gc2.2.2.2.1 _ hUs' hyb,
      gaugeTransform_congr_of_potential_apply_eq (e1.trans e2.symm), gc3.2.2.2.2.1 hyb]
  · show bifundamentalDoubletFirstRep.groupAction (globalGaugeTransformation B A F η a y) (c₀.matterField a y) = c₀'.matterField a y
    rw [hloc.eq_of_nhds, act_mul_of_mem_ineffectiveKernel hy0]
    exact hDc y (mem_ball_self hr₀)

end
end RealizationUniqueness
end MonopoleEquations
