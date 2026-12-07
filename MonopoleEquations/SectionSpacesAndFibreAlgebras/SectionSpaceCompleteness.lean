import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionSpaceCompleteness

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem jetNormSq_zero (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq]

theorem jetNormSq_congr {f g : RealFourSpace → A} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    jetNormSq k f x = jetNormSq k g x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h j).eq_of_nhds]

theorem integralJetNormSq_nonneg (L : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq L k f :=
  integral_nonneg fun _ => jetNormSq_nonneg k f _

theorem integralJetNormSq_le_mul_volume {L : Set RealFourSpace} (hL : IsCompact L) {k : ℕ} {f : RealFourSpace → A} {c : ℝ}
    (h : ∀ x ∈ L, jetNormSq k f x ≤ c) : integralJetNormSq L k f ≤ c * volume.real L := by
  have := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure RealFourSpace)) (s := L)
    (f := jetNormSq k f) (C := c) hL.measure_lt_top
    (fun x hx => by rw [Real.norm_of_nonneg (jetNormSq_nonneg k f x)]; exact h x hx)
  exact (le_abs_self _).trans (by simpa [integralJetNormSq] using this)
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem compactShrinking_jetNormSq_nonneg (K : CompactShrinking 𝒜) (k : ℕ) (u : 𝒜.LocalFamily W) : 0 ≤ K.jetNormSq k u :=
  Finset.sum_nonneg fun _ _ => integralJetNormSq_nonneg _ _ _

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem indicatorTarget_mem_smoothSections {κ : TransitionCocycle 𝒜 W} (u : ℕ → κ.smoothSections) (g : 𝒜.LocalFamily W)
    (hg : ∀ a, ContDiffOn ℝ ∞ (g a) (𝒜.chartTarget a))
    (hp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Tendsto (fun n => (u n).1 a x) atTop (𝓝 (g a x))) :
    𝒜.indicatorTarget g ∈ κ.smoothSections := by
  refine ⟨⟨fun a => (hg a).congr fun x hx => Set.indicator_of_mem hx _, fun a b x hx => ?_⟩,
    fun a x hx => Set.indicator_of_notMem hx _⟩
  have hxa : x ∈ 𝒜.chartTarget a := hx.1
  have hy := transition_mem_chartTarget hx
  have h1 := hp a x hxa
  have h2 : Tendsto (fun n => (u n).1 a x) atTop (𝓝 (κ a b x (g b (𝒜.transition a b x)))) := by
    have := ((κ a b x).continuous.tendsto _).comp (hp b _ hy)
    refine this.congr fun n => ?_
    exact ((u n).2.1.2 a b x hx).symm
  have h3 := tendsto_nhds_unique h1 h2
  simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hxa, Set.indicator_of_mem hy]
  exact h3

theorem tendsto_apply_of_jetNormSq_zero_sub {f : ℕ → RealFourSpace → W} {g : RealFourSpace → W} {x : RealFourSpace}
    (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, jetNormSq 0 (f n - g) x < ε) :
    Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [jetNormSq_zero] at this
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le this

theorem tendsto_integralJetNormSq_sub {f : ℕ → RealFourSpace → W} {g g' : RealFourSpace → W} {L U : Set RealFourSpace} {k : ℕ} (hL : IsCompact L)
    (hLU : L ⊆ U) (hU : IsOpen U) (hgg : Set.EqOn g g' U)
    (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ L, jetNormSq k (f n - g) x < ε) :
    Tendsto (fun n => integralJetNormSq L k (f n - g')) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set V := volume.real L with hV
  have hVnonneg : 0 ≤ V := measureReal_nonneg
  have hη : 0 < ε / (2 * (V + 1)) := by positivity
  obtain ⟨N, hN⟩ := h _ hη
  refine ⟨N, fun n hn => ?_⟩
  have hb : ∀ x ∈ L, jetNormSq k (f n - g') x ≤ ε / (2 * (V + 1)) := fun x hx => by
    have he : f n - g' =ᶠ[𝓝 x] f n - g := by
      filter_upwards [hU.mem_nhds (hLU hx)] with y hy
      simp [hgg hy]
    rw [jetNormSq_congr he]
    exact (hN n hn x hx).le
  have h1 := integralJetNormSq_le_mul_volume hL hb
  have h0 := integralJetNormSq_nonneg L k (f n - g')
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine h1.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_jetNormSq_sub_lt (hc : ChartJetNormBound) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ)
    (K : CompactShrinking 𝒜) {u : ℕ → κ.smoothSections} (hu : ∀ k, σ.IsFundamentalSeq k u) (a : Fin 𝒜.numCharts) (L : Set RealFourSpace) (k : ℕ)
    (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ L, jetNormSq k ((u m).1 a - (u n).1 a) x < ε := by
  obtain ⟨C, hC⟩ := hc X 𝒜 W κ hκ K a L k hL hLU
  obtain ⟨C', hC', hb⟩ := hσ K (k + 4)
  have hD : 0 < (|C| + 1) * C' := by positivity
  obtain ⟨N, hN⟩ := hu (k + 4) (√(ε / ((|C| + 1) * C'))) (Real.sqrt_pos.2 (by positivity))
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have h1 := hN m hm n hn
  have hip : σ.innerForm (k + 4) (u m - u n) (u m - u n) < ε / ((|C| + 1) * C') :=
    (Real.sqrt_lt_sqrt_iff ((σ.inner_zero_self_nonneg _).trans (σ.inner_zero_le _ _))).1 h1
  have h2 := (hC (u m - u n)).2 x hx
  have h3 := (hb (u m - u n)).2
  have h4 := compactShrinking_jetNormSq_nonneg K (k + 4) (u m - u n).1
  have h5 : C * K.jetNormSq (k + 4) (u m - u n).1 ≤ (|C| + 1) * K.jetNormSq (k + 4) (u m - u n).1 :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) h4
  have h6 : (|C| + 1) * K.jetNormSq (k + 4) (u m - u n).1 ≤
      (|C| + 1) * (C' * σ.innerForm (k + 4) (u m - u n) (u m - u n)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h7 : ((|C| + 1) * C') * σ.innerForm (k + 4) (u m - u n) (u m - u n) < ε := by
    rw [lt_div_iff₀ hD] at hip
    linarith
  have h8 : jetNormSq k ((u m).1 a - (u n).1 a) x = jetNormSq k ((u m - u n).1 a) x := rfl
  rw [h8]
  nlinarith
end
end SectionSpaceCompleteness

open SectionSpaceCompleteness in
theorem coordinateScaleComplete [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] [Fact SmoothFunctionsComplete] : CoordinateScaleComplete := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ σ hσ u hu
  obtain ⟨-, ⟨K⟩, -, -⟩ := (Fact.out : AtlasShrinkingExists) X 𝒜
  have hlim : ∀ a, ∃ g : RealFourSpace → W, ContDiffOn ℝ ∞ g (𝒜.chartTarget a) ∧ ∀ L k, IsCompact L → L ⊆ 𝒜.chartTarget a →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ L, jetNormSq k ((u n).1 a - g) x < ε := fun a =>
    (Fact.out : SmoothFunctionsComplete) W (𝒜.chartTarget a) (fun n => (u n).1 a) (isOpen_chartTarget a) (fun n => (u n).2.1.1 a)
      fun L k hL hLU ε hε => exists_jetNormSq_sub_lt Fact.out hκ hσ K hu a L k hL hLU ε hε
  choose g hg hgl using hlim
  have hp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Tendsto (fun n => (u n).1 a x) atTop (𝓝 (g a x)) := fun a x hx =>
    tendsto_apply_of_jetNormSq_zero_sub (f := fun n => (u n).1 a) fun ε hε => by
      obtain ⟨N, hN⟩ := hgl a {x} 0 isCompact_singleton (Set.singleton_subset_iff.2 hx) ε hε
      exact ⟨N, fun n hn => hN n hn x rfl⟩
  refine ⟨⟨𝒜.indicatorTarget g, indicatorTarget_mem_smoothSections u g hg hp⟩, fun k => ?_⟩
  obtain ⟨C, -, hC⟩ := hσ K k
  have hfn : ∀ a, Tendsto (fun n => integralJetNormSq (K.compactPiece a) k ((u n).1 a - 𝒜.indicatorTarget g a)) atTop (𝓝 0) := fun a =>
    tendsto_integralJetNormSq_sub (f := fun n => (u n).1 a) (K.isCompact a) (K.subset_chartTarget a) (isOpen_chartTarget a)
      (fun x hx => (Set.indicator_of_mem hx _).symm) (hgl a _ k (K.isCompact a) (K.subset_chartTarget a))
  have hsum : Tendsto (fun n => C * ∑ a, integralJetNormSq (K.compactPiece a) k ((u n).1 a - 𝒜.indicatorTarget g a)) atTop (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun a _ => hfn a).const_mul C
    simpa using this
  have hip : Tendsto (fun n => σ.innerForm k (u n - ⟨𝒜.indicatorTarget g, indicatorTarget_mem_smoothSections u g hg hp⟩)
      (u n - ⟨𝒜.indicatorTarget g, indicatorTarget_mem_smoothSections u g hg hp⟩)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => (σ.inner_zero_self_nonneg _).trans (σ.inner_zero_le k _)) fun n => (hC _).1
  have := (Real.continuous_sqrt.tendsto 0).comp hip
  simpa [InnerProductScale.levelNorm, Function.comp_def] using this

instance instFactCompletion [Fact AtlasShrinkingExists] [Fact ChartJetNormBound]
    [Fact SmoothFunctionsComplete] : Fact CoordinateScaleComplete := ⟨coordinateScaleComplete⟩
end MonopoleEquations
