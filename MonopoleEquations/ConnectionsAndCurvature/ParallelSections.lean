import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace ParallelSection

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem eventually_eq_of_directionalDeriv_eq_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e : Frame} {U : Set RealFourSpace}
    (he : e.IsSmoothOn U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (h0 : ∀ x ∈ U, ∀ i, e.directionalDeriv i f x = 0) {x : RealFourSpace} (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp he.isOpen x hx
  have hd : DifferentiableOn ℝ f (Metric.ball x r) := fun y hy =>
    (he.differentiableAt hf (hball hy)).differentiableWithinAt
  have hz : ∀ y ∈ Metric.ball x r, fderivWithin ℝ f (Metric.ball x r) y = 0 := by
    intro y hy
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
    ext v
    rw [Frame.IsSmoothOn.fderiv_eq_sum_directionalDeriv he (hball hy) f v]
    simp [h0 y (hball hy)]
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact (convex_ball x r).is_const_of_fderivWithin_eq_zero hd hz hy (Metric.mem_ball_self hr)

theorem exists_const_of_directionalDeriv_eq_zero {𝒜 : FiniteAtlas X} [ConnectedSpace X] (G : OrthonormalFrameMetric 𝒜) {A : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (f : 𝒜.LocalFamily A) (hF : 𝒜.IsCompatible f) (hS : 𝒜.IsSmooth f)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, (G.frame a).directionalDeriv i (f a) x = 0) :
    ∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = c := by
  have hg : ∀ a, ∀ p ∈ (𝒜.chart a).source, 𝒜.globalize f p = f a (𝒜.chart a p) := by
    intro a p hp
    have hb : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
    have hov : 𝒜.chart a p ∈ 𝒜.overlap a (𝒜.chartIndex p) := by
      refine ⟨(𝒜.chart a).map_source hp, ?_⟩
      simp only [Set.mem_preimage, (𝒜.chart a).left_inv hp]; exact hb
    have := hF a (𝒜.chartIndex p) _ hov
    rw [this]; simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart a).left_inv hp]; rfl
  have hlc : IsLocallyConstant (𝒜.globalize f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
    have hx : 𝒜.chart a p ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source ha
    have h1 := eventually_eq_of_directionalDeriv_eq_zero (G.frame_isSmoothOn a) (hS a) (h0 a) hx
    have h2 : ∀ᶠ q in 𝓝 p, f a (𝒜.chart a q) = f a (𝒜.chart a p) :=
      ((𝒜.chart a).continuousAt ha).eventually h1
    filter_upwards [h2, (𝒜.chart a).open_source.mem_nhds ha] with q hq hqs
    rw [hg a q hqs, hg a p ha, hq]
  obtain ⟨p0⟩ := (inferInstance : Nonempty X)
  refine ⟨𝒜.globalize f p0, fun a x hx => ?_⟩
  have hs : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx
  rw [← hlc.apply_eq_of_preconnectedSpace ((𝒜.chart a).symm x) p0, hg a _ hs, (𝒜.chart a).right_inv hx]

end ParallelSection
end MonopoleEquations

namespace MonopoleEquations
namespace ParallelSection
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem secondCovariantDeriv_eq_zero_of_covariantDeriv_eq_zero {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W} (hU : IsOpen U)
    (h : ∀ x ∈ U, covariantDeriv e Γ u x = 0) {x : RealFourSpace} (hx : x ∈ U) : iteratedCovariantDerivTwo e Γ u x = 0 := by
  have hev : covariantDeriv e Γ u =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => h y hy
  have := covariantDeriv_congr (e := e) (Γ := Γ.cotangentTensor e) hev
  unfold iteratedCovariantDerivTwo
  rw [this.eq_of_nhds]
  ext i j
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem norm_const_and_curvature_apply_eq_zero {𝒜 : FiniteAtlas X} [ConnectedSpace X] (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W)
    (Γ : Fin 𝒜.numCharts → Connection W) (hκ : κ.IsOrthogonalCocycle) (hΓ : κ.IsMetricConnection G Γ) (u : 𝒜.LocalFamily W) (hu : κ.IsSmoothSection u)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (G.frame a) (Γ a) (u a) x = 0) [Fact CurvatureIdentities] :
    (∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u a x‖ = c) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, curvature (G.frame a) (Γ a) x i j (u a x) = 0 := by
  constructor
  · obtain ⟨c, hc⟩ := exists_const_of_directionalDeriv_eq_zero G (fun a x => ⟪u a x, u a x⟫)
      (fun a b x hx => by
        simp only
        rw [hu.2 a b x hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hκ.norm_apply_eq a b x hx])
      (fun a => (hu.1 a).inner ℝ (hu.1 a))
      (fun a x hx i => by
        have hd := (G.frame_isSmoothOn a).differentiableAt (hu.1 a) hx
        rw [directionalDeriv_inner_of_isMetricOn ((hΓ.isMetricOn a)) hx hd hd i]
        have hi : covariantDerivAlong (G.frame a) (Γ a) i (u a) x = 0 := by
          have := congrArg (fun w : CotangentTensor W => w i) (h0 a x hx)
          simpa [covariantDeriv] using this
        simp [hi])
    refine ⟨Real.sqrt c, fun a x hx => ?_⟩
    rw [← hc a x hx, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  · intro a x hx i j
    rw [← (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature (G.frame_isSmoothOn a) (hΓ.isMetricOn a).contDiffOn (hu.1 a) x hx i j,
      secondCovariantDeriv_eq_zero_of_covariantDeriv_eq_zero (G.frame_isSmoothOn a).isOpen (h0 a) hx]
    simp

end ParallelSection

theorem parallelSectionProperties [Fact CurvatureIdentities] : ParallelSectionProperties := by
  intro X _ _ _ _ _ _ 𝒜 G W _ _ _ κ Γ hκ hΓ
  exact ⟨fun f hF hS h0 => ParallelSection.exists_const_of_directionalDeriv_eq_zero G f hF hS h0,
    fun u hu h0 => ParallelSection.norm_const_and_curvature_apply_eq_zero G κ Γ hκ hΓ u hu h0⟩

instance instFactParallelSectionProperties [Fact CurvatureIdentities] : Fact ParallelSectionProperties := ⟨parallelSectionProperties⟩

end MonopoleEquations
