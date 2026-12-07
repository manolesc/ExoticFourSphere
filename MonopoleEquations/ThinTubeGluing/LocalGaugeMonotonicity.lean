import MonopoleEquations.ThinTubeGluing.FieldGaugeTransformPushforward
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationAndChargeInstances
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem chartTargetOver_mono {O O' : Set X} (h : O' ⊆ O) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver O' a ⊆ 𝒜.chartTargetOver O a :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem far_of_subset_of_le {S : ConformalStructureData B} {Ω O O' : Set X} {lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {θ θ' : ℝ}
    (h : S.PairingHypotheses Ω O lam Xp θ) (hO : O' ⊆ O) (hO' : IsOpen O') (hθ : θ ≤ θ') : S.PairingHypotheses Ω O' lam Xp θ' := by
  refine ⟨h.admissible, ⟨hO', hO.trans h.isOpen_and_subset.2⟩, h.contMDiff_and_mem_of_ne_one, h.admissible_perturbation, fun p hp => h.cutoff_eq_one_and_one_le p (hO hp), fun a x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h.error_le_mul_weight a x (chartTargetOver_mono hO a hx)
  have hl : 1 ≤ 𝒜.localize lam a x := (h.cutoff_eq_one_and_one_le _ (hO hx.2)).2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hθ (by linarith)), fun v => (h2 v).trans hθ⟩

theorem isLocallySeedEquivalent_mono {S : ConformalStructureData B} {O O' : Set X} {c₀ : Configuration 𝒜 2 2 RepresentationSpace} (h : S.IsLocallySeedEquivalent O c₀) (hO : O' ⊆ O)
    (hO' : IsOpen O') : S.IsLocallySeedEquivalent O' c₀ := by
  refine ⟨(((@Fact.out LocalNotionsUnivIffAndRestrict inferInstance) S.metric firstRepCouplings c₀ c₀).2.2.2 O O' hO).1 h.isConfigurationOver, fun a y hy => ?_⟩
  obtain ⟨r, hr, g, hb, hu, hz⟩ := h.locallyGaugeEquivalent_seed a y (chartTargetOver_mono hO a hy)
  obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.1 ((finiteAtlas_chartProperties 𝒜).isOpen_chartImage O' hO' a) y hy
  refine ⟨min r r', lt_min hr hr', g, (ball_subset_ball (min_le_right _ _)).trans hb',
    ⟨hu.contDiffOn.mono (ball_subset_ball (min_le_left _ _)), fun z hz' => hu.mem_unitary z (ball_subset_ball (min_le_left _ _) hz')⟩,
    fun z hz' => hz z (ball_subset_ball (min_le_left _ _) hz')⟩

theorem isUnitaryGaugeOver_mono {c₀ c : Configuration 𝒜 2 2 RepresentationSpace} {O O' : Set X} {θ θ' : ℝ} (h : IsUnitaryGaugeOver c₀ c O θ) (hO : O' ⊆ O)
    (hθ : θ ≤ θ') : IsUnitaryGaugeOver c₀ c O' θ' := fun a x hx =>
  ⟨(h a x (chartTargetOver_mono hO a hx)).1, (h a x (chartTargetOver_mono hO a hx)).2.trans hθ⟩

theorem gaugeTransform_apply_of_eventuallyEq_one {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {A : GaugePotential 2 2} {y : RealFourSpace} (hg : g =ᶠ[𝓝 y] fun _ => 1) :
    gaugeTransform e g A y = A y := by
  have hd : fderiv ℝ g y = 0 := by rw [hg.fderiv_eq]; simp
  have h1 : g y = 1 := hg.eq_of_nhds
  simp only [gaugeTransform, Frame.directionalDeriv, hd, h1, ContinuousLinearMap.zero_apply, zero_mul, map_zero, sub_zero,
    InfinitesimalGaugeAlgebra.adjointAction_one, ContinuousLinearMap.one_apply]

theorem gaugeTransform_eq_of_eq_one_on {M : CompatibleMetric B} {gX : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)} {c : Configuration 𝒜 2 2 RepresentationSpace} {O : Set X} (hO : IsOpen O)
    (hone : ∀ a, ∀ y ∈ 𝒜.chartTargetOver O a, gX a y = 1) :
    ∀ a, ∀ y ∈ 𝒜.chartTargetOver O a, (M.applyGauge gX c).potential a y = c.potential a y ∧ (M.applyGauge gX c).matterField a y = c.matterField a y := by
  intro a y hy
  have hUO : IsOpen (𝒜.chartTargetOver O a) := (finiteAtlas_chartProperties 𝒜).isOpen_chartImage O hO a
  have hev : gX a =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [hUO.mem_nhds hy] with z hz
    exact hone a z hz
  refine ⟨gaugeTransform_apply_of_eventuallyEq_one hev, ?_⟩
  show bifundamentalDoubletFirstRep.groupAction (gX a y) (c.matterField a y) = c.matterField a y
  rw [hone a y hy, bifundamentalDoubletFirstRep_valid.groupAction_one]; rfl

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by show f a x * g a x = f b _ * g b _; rw [hf.1 a b x hx, hg.1 a b x hx],
    fun a => (hf.2 a).mul (hg.2 a)⟩

theorem orthonormalFrameMetric_measureProperties (G : OrthonormalFrameMetric 𝒜) : G.IntegralProperties := (@Fact.out IntegralPropertiesHold inferInstance) G

theorem integral_eq_zero_of_forall_eq_zero (G : OrthonormalFrameMetric 𝒜) {f : 𝒜.LocalFamily ℝ} (hf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = 0) : G.integral f = 0 := by
  rw [(orthonormalFrameMetric_measureProperties G).integral_congr (g := fun _ _ => 0) (fun a x hx => hf a x hx)]
  simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]

end

end TubeModelComparison
end MonopoleEquations
