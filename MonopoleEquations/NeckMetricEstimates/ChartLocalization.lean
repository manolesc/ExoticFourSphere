import MonopoleEquations.NeckMetricEstimates.ChartLocalizationCovariantDeriv
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ChartLocalizationBounds

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem eventually_mem_ball_and_mem_of_isOpen {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜} {Ω : Set X} {ψ : RealFourSpace → X} {e : Frame}
    {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hL : G.IsLocalIsometry Ω (ball 0 1) ψ e O) {S : Set X} (hS : IsOpen S)
    (hp : ψ 0 ∈ S) : ∀ᶠ y in 𝓝 (0 : RealFourSpace), y ∈ ball (0 : RealFourSpace) 1 ∧ ψ y ∈ S := by
  have h1 : ball (0 : RealFourSpace) 1 ∈ 𝓝 (0 : RealFourSpace) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have h2 := (hL.continuousOn.continuousAt h1).preimage_mem_nhds (hS.mem_nhds hp)
  filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1, hy2⟩

theorem contDiffOn_localize [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) {g : X → ℝ}
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) : ContDiffOn ℝ ∞ (𝒜.localize g a) (𝒜.chartTarget a) :=
  contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)))

theorem comp_eventuallyEq_localize_comp_chart {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜} {Ω : Set X} {ψ : RealFourSpace → X} {e : Frame}
    {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hL : G.IsLocalIsometry Ω (ball 0 1) ψ e O) (a : Fin 𝒜.numCharts)
    (hp : ψ 0 ∈ (𝒜.chart a).source) (g : X → ℝ) :
    g ∘ ψ =ᶠ[𝓝 (0 : RealFourSpace)] 𝒜.localize g a ∘ (𝒜.chart a ∘ ψ) := by
  filter_upwards [eventually_mem_ball_and_mem_of_isOpen hL (𝒜.chart a).open_source hp] with y hy
  simp [FiniteAtlas.localize, (𝒜.chart a).left_inv hy.2]

theorem norm_covariantDeriv_localize_eq [IsManifold (𝓡 4) ∞ X] [Fact CurvatureQuantitiesIsometryInvariant] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜} {Ω : Set X}
    {ψ : RealFourSpace → X} {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hL : G.IsLocalIsometry Ω (ball 0 1) ψ e O)
    (a : Fin 𝒜.numCharts) (hp : ψ 0 ∈ (𝒜.chart a).source) {g : X → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) :
    ‖covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize g a) (𝒜.chart a (ψ 0))‖ = ‖covariantDeriv e (0 : Connection ℝ) (g ∘ ψ) 0‖ := by
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 ∩ ψ ⁻¹' (𝒜.chart a).source := ⟨mem_ball_self one_pos, hp⟩
  have key := ((@Fact.out CurvatureQuantitiesIsometryInvariant _) (hL.isLocalIsometry_chart a) (contDiffOn_localize 𝒜 a hg) 0 h0).1
  rw [covariantDeriv_zero_congr (comp_eventuallyEq_localize_comp_chart hL a hp g), key]
  rfl

theorem isApproxParallelComplexStructureAt_localize [IsManifold (𝓡 4) ∞ X] [Fact CurvatureQuantitiesIsometryInvariant] [Fact CurvatureConditionIsLocal] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜}
    {Ω : Set X} {ψ : RealFourSpace → X} {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (hL : G.IsLocalIsometry Ω (ball 0 1) ψ e O) (hΩ : IsOpen Ω) (a : Fin 𝒜.numCharts) (hp : ψ 0 ∈ (𝒜.chart a).source ∩ Ω)
    {f : X → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {ε : ℝ} (hkv : e.IsApproxParallelComplexStructureAt (f ∘ ψ) ε 0) :
    (G.frame a).IsApproxParallelComplexStructureAt (𝒜.localize f a) ε (𝒜.chart a (ψ 0)) := by
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 ∩ ψ ⁻¹' (𝒜.chart a).source := ⟨mem_ball_self one_pos, hp.1⟩
  have hev := eventually_mem_ball_and_mem_of_isOpen hL ((𝒜.chart a).open_source.inter hΩ) hp
  have hO : ∀ᶠ y in 𝓝 (0 : RealFourSpace), IsOrientedOrthogonalNormalizingIf (O a y) True := hev.mono fun y hy =>
    ⟨(hL.isLocalIsometry_chart a).norm_frameChange_apply y ⟨hy.1, hy.2.1⟩, hL.det_pos a y ⟨hy.1, hy.2.1⟩, fun _ => hL.normalizesComplexStructure a y ⟨hy.1, hy.2⟩⟩
  obtain ⟨e1, e2, e3⟩ := ((@Fact.out CurvatureQuantitiesIsometryInvariant _) (hL.isLocalIsometry_chart a) (contDiffOn_localize 𝒜 a hf) 0 h0).2.2 hO
  obtain ⟨k1, k2, k3⟩ :=
    ((@Fact.out CurvatureConditionIsLocal _) ε (EventuallyEq.refl _ e) (comp_eventuallyEq_localize_comp_chart hL a hp.1 f)).mp hkv
  refine ⟨?_, ?_, ?_⟩
  · have := e1 ▸ k1; exact this
  · have := e2 ▸ k2; exact this
  · have := e3 ▸ k3; exact this

end ChartLocalizationBounds
end MonopoleEquations
