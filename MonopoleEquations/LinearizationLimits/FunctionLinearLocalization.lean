import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FunctionLinearTensoriality

theorem exists_contDiff_hasCompactSupport_eventually_eq_one {U : Set RealFourSpace} {x : RealFourSpace} (hU : U ∈ 𝓝 x) : ∃ b : RealFourSpace → ℝ, ContDiff ℝ ∞ b ∧
    HasCompactSupport b ∧ tsupport b ⊆ U ∧ ∀ᶠ y in 𝓝 x, b y = 1 := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  let f : ContDiffBump x := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, ?_⟩
  · rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hεU
  · filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < ε / 4 by linarith)] with y hy
    exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

theorem contDiff_smul_of_tsupport_subset {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set RealFourSpace}
    (hU : IsOpen U) {b : RealFourSpace → ℝ} {h : RealFourSpace → F} (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ U)
    (hh : ContDiffOn ℝ ∞ h U) : ContDiff ℝ ∞ fun y => b y • h y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hb.contDiffAt.smul (hh.contDiffAt (hU.mem_nhds hy))
  · have h0 : y ∉ tsupport b := fun h' => hy (hs h')
    rw [notMem_tsupport_iff_eventuallyEq] at h0
    refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with z hz
    simp [hz]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem trivial_isOrthogonalCocycle : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle where
  contDiffOn _ _ := contDiffOn_const
  norm_apply_eq _ _ _ _ v := by simp [TransitionCocycle.trivial]
  apply_self_eq_one _ _ _ := rfl
  mul_comp_eq _ _ _ _ _ := by simp [TransitionCocycle.trivial]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem mem_smoothSections_iff {u : 𝒜.LocalFamily W} : u ∈ κ.smoothSections ↔ κ.IsSmoothSection u ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u a x = 0 := Iff.rfl

theorem extendByZero_mem_smoothSections (hE : ExtensionByZeroProperties) (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {g : RealFourSpace → W} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ 𝒜.chartTarget a) :
    κ.extendByZero a g ∈ κ.smoothSections ∧ ∀ x ∈ 𝒜.chartTarget a, κ.extendByZero a g a x = g x :=
  (hE X 𝒜 W κ hκ a (tsupport g) hc hs).1 g hg subset_rfl

omit [FiniteDimensional ℝ W] in
theorem exists_contMDiff_localize_eq_extendByZero (hA : AtlasPropertiesHold) (hE : ExtensionByZeroProperties) (a : Fin 𝒜.numCharts) {g : RealFourSpace → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ 𝒜.chartTarget a) : ∃ f : X → ℝ,
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ c, ∀ z ∈ 𝒜.chartTarget c, 𝒜.localize f c z = (TransitionCocycle.trivial 𝒜 ℝ).extendByZero a g c z := by
  obtain ⟨hF, -⟩ := extendByZero_mem_smoothSections hE (trivial_isOrthogonalCocycle (𝒜 := 𝒜)) a hg hc hs
  have hF' := (mem_smoothSections_iff.1 hF).1
  have hfun : 𝒜.IsCompatible ((TransitionCocycle.trivial 𝒜 ℝ).extendByZero a g) := fun c d z hz => by
    have := hF'.2 c d z hz
    simpa [TransitionCocycle.trivial] using this
  refine ⟨𝒜.globalize ((TransitionCocycle.trivial 𝒜 ℝ).extendByZero a g), (hA 𝒜).contMDiff_globalize hfun hF'.1, fun c z hz => ?_⟩
  exact (hA 𝒜).globalize_chart_symm hfun c z hz

theorem exists_mem_smoothSections_eventually_eq (hA : AtlasPropertiesHold) (hE : ExtensionByZeroProperties) (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (w : W) : ∃ u ∈ κ.smoothSections, ∀ᶠ y in 𝓝 x, u a y = w := by
  have hUo := (hA 𝒜).isOpen_chartTarget a
  obtain ⟨b, hb, hbc, hbs, hb1⟩ := exists_contDiff_hasCompactSupport_eventually_eq_one (hUo.mem_nhds hx)
  have hg : ContDiff ℝ ∞ (fun y => b y • w) := hb.smul contDiff_const
  have hc : HasCompactSupport (fun y => b y • w) := hbc.smul_right
  have hs : tsupport (fun y => b y • w) ⊆ 𝒜.chartTarget a :=
    (tsupport_smul_subset_left b (fun _ => w)).trans hbs
  obtain ⟨h1, h2⟩ := extendByZero_mem_smoothSections hE hκ a hg hc hs
  refine ⟨_, h1, ?_⟩
  filter_upwards [hb1, hUo.mem_nhds hx] with y hy1 hyU
  rw [h2 y hyU, hy1, one_smul]

omit [FiniteDimensional ℝ W] in
theorem exists_contMDiff_localize_eventually_eq_linear (hA : AtlasPropertiesHold) (hE : ExtensionByZeroProperties) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (L : RealFourSpace →L[ℝ] ℝ) : ∃ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ᶠ y in 𝓝 x, 𝒜.localize f a y = L (y - x) := by
  have hUo := (hA 𝒜).isOpen_chartTarget a
  obtain ⟨b, hb, hbc, hbs, hb1⟩ := exists_contDiff_hasCompactSupport_eventually_eq_one (hUo.mem_nhds hx)
  have hg : ContDiff ℝ ∞ (fun y => b y * L (y - x)) :=
    hb.mul (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hc : HasCompactSupport (fun y => b y * L (y - x)) := hbc.mul_right
  have hs : tsupport (fun y => b y * L (y - x)) ⊆ 𝒜.chartTarget a :=
    (tsupport_mul_subset_left (f := b)).trans hbs
  obtain ⟨f, hf, hfl⟩ := exists_contMDiff_localize_eq_extendByZero hA hE a hg hc hs
  have h2 := (extendByZero_mem_smoothSections hE (trivial_isOrthogonalCocycle (𝒜 := 𝒜)) a hg hc hs).2
  refine ⟨f, hf, ?_⟩
  filter_upwards [hb1, hUo.mem_nhds hx] with y hy1 hyU
  rw [hfl a y hyU, h2 y hyU, hy1, one_mul]

theorem localize_smul_mem_smoothSections (hA : AtlasPropertiesHold) {f : X → ℝ}
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {u : 𝒜.LocalFamily W} (hu : u ∈ κ.smoothSections) :
    (fun a x => 𝒜.localize f a x • u a x) ∈ κ.smoothSections := by
  obtain ⟨⟨hs, hi⟩, hj⟩ := mem_smoothSections_iff.1 hu
  refine mem_smoothSections_iff.2 ⟨⟨fun a => ((hA 𝒜).isSmooth_localize hf a).smul (hs a), fun a b x hx => ?_⟩,
    fun a x hx => by simp [hj a x hx]⟩
  show 𝒜.localize f a x • u a x = κ a b x (𝒜.localize f b (𝒜.transition a b x) • u b (𝒜.transition a b x))
  rw [hi a b x hx, map_smul, (hA 𝒜).isCompatible_localize f a b x hx]

end

end FunctionLinearTensoriality
end MonopoleEquations
