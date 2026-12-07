import MonopoleEquations.ThinTubeGluing.GluedKernelCutoffBasic
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GluedKernelCutoff

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X}

theorem chartTargetOver_mono {O O' : Set X} (h : O' ⊆ O) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver O' a ⊆ 𝒜.chartTargetOver O a :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem pairingHypotheses_mono {O O' : Set X} {lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {θ θ' : ℝ} (hF : S.PairingHypotheses Ω O lam Xp θ)
    (hO' : IsOpen O') (hsub : O' ⊆ O) (hθ : θ ≤ θ') : S.PairingHypotheses Ω O' lam Xp θ' := by
  refine ⟨hF.admissible, ⟨hO', hsub.trans hF.isOpen_and_subset.2⟩, hF.contMDiff_and_mem_of_ne_one, hF.admissible_perturbation, fun p hp => hF.cutoff_eq_one_and_one_le p (hsub hp), fun a x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hF.error_le_mul_weight a x (chartTargetOver_mono hsub a hx)
  have hl : 0 ≤ 𝒜.localize lam a x := le_trans zero_le_one (hF.cutoff_eq_one_and_one_le _ (hsub hx.2)).2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hθ hl), fun v => (h2 v).trans hθ⟩

theorem restr_locEq_mono {D : LocalConfiguration 2 2 RepresentationSpace} {U₁ U₂ : Set RealFourSpace} {A : GaugePotential 2 2} {Ψ : RealFourSpace → RepresentationSpace} (hU₁ : IsOpen U₁)
    (hsub : U₁ ⊆ U₂) (h : (D.restrict U₂).IsLocallyGaugeEquivalent A Ψ) : (D.restrict U₁).IsLocallyGaugeEquivalent A Ψ := by
  intro y hy
  obtain ⟨r, hr, g, hb, hg, he⟩ := h y (hsub hy)
  obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.1 hU₁ y hy
  refine ⟨min r r', lt_min hr hr', g, (ball_subset_ball (min_le_right _ _)).trans hb',
    ⟨hg.contDiffOn.mono (ball_subset_ball (min_le_left _ _)), fun x hx => hg.mem_unitary x (ball_subset_ball (min_le_left _ _) hx)⟩,
    fun x hx => he x (ball_subset_ball (min_le_left _ _) hx)⟩

theorem seedHypotheses_mono {O O' : Set X} {c₀ : Configuration 𝒜 2 2 RepresentationSpace} (h : S.IsLocallySeedEquivalent O c₀) (hO' : IsOpen O') (hsub : O' ⊆ O) :
    S.IsLocallySeedEquivalent O' c₀ := by
  have hAt : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  exact ⟨(((Fact.out (p := LocalNotionsUnivIffAndRestrict)) S.metric firstRepCouplings c₀ c₀).2.2.2 O O' hsub).1 h.isConfigurationOver,
    fun a => restr_locEq_mono (hAt.isOpen_chartImage O' hO' a) (chartTargetOver_mono hsub a) (h.locallyGaugeEquivalent_seed a)⟩

theorem uniformClose_mono {O O' : Set X} {c₀ z : Configuration 𝒜 2 2 RepresentationSpace} {θ θ' : ℝ} (h : IsUnitaryGaugeOver c₀ z O θ) (hsub : O' ⊆ O)
    (hθ : θ ≤ θ') : IsUnitaryGaugeOver c₀ z O' θ' := fun a x hx => ⟨(h a x (chartTargetOver_mono hsub a hx)).1, (h a x (chartTargetOver_mono hsub a hx)).2.trans hθ⟩

theorem smoothOver_of_isSmoothSection {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) (O : Set X) : κ.IsSmoothSectionOn O u :=
  ⟨fun a => (hu.1 a).mono fun _ hx => hx.1, fun a b x hx => hu.2 a b x hx.1⟩

theorem globalize_localize_mul (hAt : 𝒜.IsAdmissible) (f : X → ℝ) (g : 𝒜.LocalFamily ℝ) (p : X) :
    𝒜.globalize (fun a x => 𝒜.localize f a x * g a x) p = f p * 𝒜.globalize g p := by
  simp only [FiniteAtlas.globalize, FiniteAtlas.localize, Function.comp]
  rw [(𝒜.chart _).left_inv (hAt.mem_chart_chartIndex_source p)]
end

theorem integral_sq_norm_le_of_linearizedEquations_eq_zero [Fact FarZoneL2Estimate] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartIntegralFormula] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] :
    ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ θA > 0, ∀ R : ℝ, 6 ≤ R → ∃ C, 0 ≤ C ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
        [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B)
        (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
      ∀ e y zU θ₀ J' θ lam Xp H c₀ z, θ₀ ≤ θA → R + 1 < ρ →
      T.IsGluedSolution n lam Xp θ₀ R J' θ e y zU H c₀ z → ∀ w : 𝒜.LocalFamily FieldSpace, B.configCocycle.IsSmoothSection w →
      (∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone R) a, IsSlice (c₀.matterField a x) (w a x).snd ∧
        periodicLinearizedEquations (S.metric.frame a) ((S.pinnedPerturbation n 1 lam + Xp) a) (z.toFields a) (w a) x = 0) →
      S.metric.frameGeometry.integral (fun a x => ‖w a x‖ ^ 2) ≤ C * L.area * L.normalizedIntegral 0 (R + 1) (fun x => ‖T.pullbackField w x‖ ^ 2) := by
  intro δ₀ n hT
  obtain ⟨θA, hθA, K, hK, hA⟩ := (Fact.out : FarZoneL2Estimate) δ₀ n hT
  refine ⟨θA, hθA, fun R hR => ?_⟩
  obtain ⟨CF, hCF0, hCF⟩ := exists_abs_deriv_cutoffPastRadius_le R
  refine ⟨1 + K * CF ^ 2, by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T e y zU θ₀ J' θ lam Xp H c₀ z hθ hρ hG w hw hslc
  have hd := hG.isAdapted.admissible.hasDiagonalTransitions
  have hAt : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hMA : S.metric.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) S.metric.frameGeometry
  haveI := hMA.isFiniteMeasure_volume
  have hKV := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) B
  have hTop := (Fact.out (p := TubeChartRadiusProperties)) X 𝒜 B S.metric Ω L ρ T hd
  have hscont : Continuous T.radius := hTop.2.2.1
  have hρ0 : 0 ≤ ρ := by linarith
  have hs0 : ∀ p, 0 ≤ T.radius p := fun p => (hTop.2.1 p).2 hρ0
  obtain ⟨hχsm, hdχ⟩ := hTop.2.2.2.2.2.2 (cutoffPastRadius R) (R + 1) 0 (contDiff_cutoffPastRadius R) hρ
    (fun t ht => by rw [cutoffPastRadius_eq_zero (by linarith), cutoffPastRadius_eq_zero (by linarith)])
    (fun t ht => by rw [cutoffPastRadius_eq_one (by linarith), cutoffPastRadius_eq_one (by linarith)])
  set χ : X → ℝ := cutoffPastRadius R ∘ T.radius with hχ
  have hχc : Continuous χ := (contDiff_cutoffPastRadius R).continuous.comp hscont
  have hOo : IsOpen (T.farZone R) := isOpen_lt continuous_const hscont
  have hOsub : T.farZone R ⊆ T.farZone (R - 1) := fun p hp => by show R - 1 < T.radius p; have : R < T.radius p := hp; linarith
  have hcl : IsClosed {p : X | R + 1 / 4 ≤ T.radius p} := isClosed_le continuous_const hscont
  have hsub1 : Function.support χ ⊆ {p | R + 1 / 4 ≤ T.radius p} := fun p hp => by
    by_contra hlt
    exact hp (cutoffPastRadius_eq_zero (le_of_lt (not_le.1 hlt)))
  have hsupp : tsupport χ ⊆ T.farZone R := (closure_minimal hsub1 hcl).trans fun p hp => by
    show R < T.radius p; have : R + 1 / 4 ≤ T.radius p := hp; linarith
  have hLA := hA X 𝒜 B S Ω (T.farZone R) lam Xp c₀ z w (pairingHypotheses_mono hG.pairingHypotheses hOo hOsub hθ)
    (seedHypotheses_mono hG.isRealization.seed_on_farZone hOo hOsub) hG.isPerturbedSolution (uniformClose_mono hG.unitaryGauge hOsub hθ)
    (fun a x hx => (hG.norm_sub_le a x (chartTargetOver_mono hOsub a hx)).trans hθ) (smoothOver_of_isSmoothSection hw _) (Or.inr hslc) χ hχsm hsupp
  set u : X → ℝ := 𝒜.globalize (fun a x => ‖w a x‖ ^ 2) with hu
  have hcf := isContinuous_norm_sq_of_isSmoothSection hKV.1 hw
  have hucont : Continuous u := hAt.continuous_globalize hcf
  have huint : Integrable u S.metric.frameGeometry.frameVolumeMeasure := hMA.integrable_globalize hcf
  have hu0 : ∀ p, 0 ≤ u p := fun p => by simp only [hu, FiniteAtlas.globalize]; positivity
  set E : Set X := {p | 0 ≤ T.radius p ∧ T.radius p < R + 1} with hEdef
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_const hscont.measurable).inter (measurableSet_lt hscont.measurable measurable_const)
  have hEint : Integrable (E.indicator u) S.metric.frameGeometry.frameVolumeMeasure := huint.indicator hE
  have hB : S.weightedIntegral (fun p => χ p ^ 2) (fun a x => ‖w a x‖ ^ 2) = ∫ p, χ p ^ 2 * u p ∂S.metric.frameGeometry.frameVolumeMeasure := by
    show ∫ p, 𝒜.globalize _ p ∂S.metric.frameGeometry.frameVolumeMeasure = _
    congr 1; funext p; exact globalize_localize_mul hAt (fun p => χ p ^ 2) _ p
  have hC : S.metric.frameGeometry.integral (fun a x => ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(w a x).snd‖ ^ 2) ≤
      ∫ p, CF ^ 2 * E.indicator u p ∂S.metric.frameGeometry.frameVolumeMeasure := by
    refine integral_mono_of_nonneg (ae_of_all _ fun p => by simp only [FiniteAtlas.globalize]; positivity)
      (hEint.const_mul _) (ae_of_all _ fun p => ?_)
    simp only [FiniteAtlas.globalize]
    have hx : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart _).map_source (hAt.mem_chart_chartIndex_source p)
    have h1 := hdχ (𝒜.chartIndex p) _ hx
    rw [(𝒜.chart _).left_inv (hAt.mem_chart_chartIndex_source p)] at h1
    have h2 := norm_directSum_snd_le (w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p))
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp]
      have h3 : ‖covariantDeriv (S.metric.frame (𝒜.chartIndex p)) (0 : Connection ℝ) (𝒜.localize χ (𝒜.chartIndex p)) (𝒜.chart (𝒜.chartIndex p) p)‖ ≤ CF :=
        h1.trans (hCF _)
      simp only [hu, FiniteAtlas.globalize]
      gcongr
    · rw [Set.indicator_of_notMem hp, mul_zero]
      have hge : R + 1 ≤ T.radius p := by
        by_contra hlt; push_neg at hlt; exact hp ⟨hs0 p, hlt⟩
      rw [deriv_cutoffPastRadius_eq_zero (Or.inr (by linarith)), abs_zero] at h1
      have : ‖covariantDeriv (S.metric.frame (𝒜.chartIndex p)) (0 : Connection ℝ) (𝒜.localize χ (𝒜.chartIndex p)) (𝒜.chart (𝒜.chartIndex p) p)‖ = 0 :=
        le_antisymm h1 (norm_nonneg _)
      rw [this]; simp
  have hχ01 : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1 := fun p => ⟨cutoffPastRadius_nonneg _ _, cutoffPastRadius_le_one _ _⟩
  have hχ2 : ∀ p, 0 ≤ χ p ^ 2 ∧ χ p ^ 2 ≤ 1 := fun p =>
    ⟨by positivity, by have := hχ01 p; nlinarith⟩
  have hχuint : Integrable (fun p => χ p ^ 2 * u p) S.metric.frameGeometry.frameVolumeMeasure :=
    huint.mono' ((hχc.pow 2).mul hucont).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ2 p).1 (hu0 p))]
      nlinarith [(hχ2 p).2, hu0 p])
  have h1χuint : Integrable (fun p => (1 - χ p ^ 2) * u p) S.metric.frameGeometry.frameVolumeMeasure :=
    huint.mono' ((continuous_const.sub (hχc.pow 2)).mul hucont).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [(hχ2 p).2]) (hu0 p))]
      nlinarith [(hχ2 p).1, hu0 p])
  have hE1 : ∫ p, u p ∂S.metric.frameGeometry.frameVolumeMeasure = ∫ p, (1 - χ p ^ 2) * u p ∂S.metric.frameGeometry.frameVolumeMeasure + ∫ p, χ p ^ 2 * u p ∂S.metric.frameGeometry.frameVolumeMeasure := by
    rw [← integral_add h1χuint hχuint]; congr 1; funext p; ring
  have hF : ∫ p, (1 - χ p ^ 2) * u p ∂S.metric.frameGeometry.frameVolumeMeasure ≤ ∫ p, E.indicator u p ∂S.metric.frameGeometry.frameVolumeMeasure := by
    refine integral_mono h1χuint hEint fun p => ?_
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp]; nlinarith [(hχ2 p).1, hu0 p]
    · rw [Set.indicator_of_notMem hp]
      have hge : R + 1 ≤ T.radius p := by
        by_contra hlt; push_neg at hlt; exact hp ⟨hs0 p, hlt⟩
      have : χ p = 1 := cutoffPastRadius_eq_one (by linarith)
      rw [this]; simp
  obtain ⟨hh0, -, -, -, hYc, -⟩ := (Fact.out (p := TubeChartPullbackOperatorProperties)) X 𝒜 B S.metric Ω L ρ T hd
  have hU : tube ρ ∩ T.coveringMap ⁻¹' univ = tube ρ := by simp
  obtain ⟨-, hpX, -, -⟩ := hYc univ isOpen_univ
  simp only [hU] at hpX
  obtain ⟨-, hpXpt⟩ := hpX w ((isSmoothSectionOn_univ_iff _ _).2 hw)
  have hG' : ∫ p, E.indicator u p ∂S.metric.frameGeometry.frameVolumeMeasure = L.area * L.normalizedIntegral 0 (R + 1) (fun x => ‖T.pullbackField w x‖ ^ 2) := by
    rw [integral_indicator hE]
    obtain ⟨-, hI⟩ := (Fact.out (p := TubeChartIntegralFormula)) X 𝒜 B S.metric Ω L ρ T hd u 0 (R + 1) hρ hucont.continuousOn
    rw [hI]
    congr 1
    refine normalizedIntegral_congr L fun x _ hx => ?_
    rw [(hpXpt x (lt_trans hx hρ)).2.2.1, Real.norm_eq_abs, sq_abs]; rfl
  have hD : ∫ p, χ p ^ 2 * u p ∂S.metric.frameGeometry.frameVolumeMeasure ≤ K * ∫ p, CF ^ 2 * E.indicator u p ∂S.metric.frameGeometry.frameVolumeMeasure := by
    rw [← hB]; exact hLA.trans (mul_le_mul_of_nonneg_left hC hK.le)
  calc S.metric.frameGeometry.integral (fun a x => ‖w a x‖ ^ 2) = ∫ p, u p ∂S.metric.frameGeometry.frameVolumeMeasure := rfl
    _ = ∫ p, (1 - χ p ^ 2) * u p ∂S.metric.frameGeometry.frameVolumeMeasure + ∫ p, χ p ^ 2 * u p ∂S.metric.frameGeometry.frameVolumeMeasure := hE1
    _ ≤ ∫ p, E.indicator u p ∂S.metric.frameGeometry.frameVolumeMeasure + K * ∫ p, CF ^ 2 * E.indicator u p ∂S.metric.frameGeometry.frameVolumeMeasure := add_le_add hF hD
    _ = (1 + K * CF ^ 2) * ∫ p, E.indicator u p ∂S.metric.frameGeometry.frameVolumeMeasure := by rw [integral_const_mul]; ring
    _ = (1 + K * CF ^ 2) * L.area * L.normalizedIntegral 0 (R + 1) (fun x => ‖T.pullbackField w x‖ ^ 2) := by rw [hG']; ring

end GluedKernelCutoff
end MonopoleEquations
