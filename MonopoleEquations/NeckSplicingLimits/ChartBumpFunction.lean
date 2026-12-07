import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BumpLocalizedIntegral

def piecewiseLinearBump (y : RealFourSpace) (δ : ℝ) (x : RealFourSpace) : ℝ := min 1 (max 0 (2 - 2 * dist x y / δ))

theorem continuous_piecewiseLinearBump (y : RealFourSpace) (δ : ℝ) : Continuous (piecewiseLinearBump y δ) := by
  unfold piecewiseLinearBump
  exact continuous_const.min (continuous_const.max (continuous_const.sub
    ((continuous_const.mul (continuous_id.dist continuous_const)).div_const δ)))

theorem piecewiseLinearBump_nonneg (y : RealFourSpace) (δ : ℝ) (x : RealFourSpace) : 0 ≤ piecewiseLinearBump y δ x :=
  le_min zero_le_one (le_max_left _ _)

theorem piecewiseLinearBump_le_one (y : RealFourSpace) (δ : ℝ) (x : RealFourSpace) : piecewiseLinearBump y δ x ≤ 1 := min_le_left _ _

theorem piecewiseLinearBump_eq_one {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ) {x : RealFourSpace} (hx : dist x y ≤ δ / 2) :
    piecewiseLinearBump y δ x = 1 := by
  unfold piecewiseLinearBump
  have h : 2 * dist x y / δ ≤ 1 := by rw [div_le_one hδ]; linarith
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem piecewiseLinearBump_eq_zero {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ) {x : RealFourSpace} (hx : δ ≤ dist x y) :
    piecewiseLinearBump y δ x = 0 := by
  unfold piecewiseLinearBump
  have h : 2 ≤ 2 * dist x y / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

variable {X : Type} [TopologicalSpace X]

def chartBump (φ : OpenPartialHomeomorph X RealFourSpace) (y : RealFourSpace) (δ : ℝ) : X → ℝ :=
  φ.source.indicator fun p => piecewiseLinearBump y δ (φ p)

theorem chartBump_symm (φ : OpenPartialHomeomorph X RealFourSpace) (y : RealFourSpace) (δ : ℝ) {x : RealFourSpace} (hx : x ∈ φ.target) :
    chartBump φ y δ (φ.symm x) = piecewiseLinearBump y δ x := by
  unfold chartBump; rw [indicator_of_mem (φ.map_target hx), φ.right_inv hx]

theorem mem_source_and_mem_ball_of_chartBump_ne_zero {φ : OpenPartialHomeomorph X RealFourSpace} {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ) {p : X}
    (hp : chartBump φ y δ p ≠ 0) : p ∈ φ.source ∧ φ p ∈ ball y δ := by
  unfold chartBump at hp
  by_cases hs : p ∈ φ.source
  · rw [indicator_of_mem hs] at hp
    refine ⟨hs, ?_⟩
    rw [mem_ball]; by_contra h; exact hp (piecewiseLinearBump_eq_zero hδ (not_lt.1 h))
  · rw [indicator_of_notMem hs] at hp; exact absurd rfl hp

theorem chartBump_nonneg (φ : OpenPartialHomeomorph X RealFourSpace) (y : RealFourSpace) (δ : ℝ) (p : X) : 0 ≤ chartBump φ y δ p := by
  unfold chartBump; by_cases hs : p ∈ φ.source
  · rw [indicator_of_mem hs]; exact piecewiseLinearBump_nonneg _ _ _
  · rw [indicator_of_notMem hs]

theorem chartBump_le_one (φ : OpenPartialHomeomorph X RealFourSpace) (y : RealFourSpace) (δ : ℝ) (p : X) : chartBump φ y δ p ≤ 1 := by
  unfold chartBump; by_cases hs : p ∈ φ.source
  · rw [indicator_of_mem hs]; exact piecewiseLinearBump_le_one _ _ _
  · rw [indicator_of_notMem hs]; exact zero_le_one

theorem chartBump_eq_one_of_mem_ball {φ : OpenPartialHomeomorph X RealFourSpace} {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ) {p : X}
    (hp : p ∈ φ.source) (hb : φ p ∈ ball y (δ / 2)) : chartBump φ y δ p = 1 := by
  unfold chartBump; rw [indicator_of_mem hp]; exact piecewiseLinearBump_eq_one hδ (mem_ball.1 hb).le

theorem tsupport_chartBump_subset [T2Space X] (φ : OpenPartialHomeomorph X RealFourSpace) {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall y δ ⊆ φ.target) : tsupport (chartBump φ y δ) ⊆ φ.symm '' closedBall y δ := by
  have hc : IsCompact (φ.symm '' closedBall y δ) :=
    (isCompact_closedBall y δ).image_of_continuousOn (φ.continuousOn_symm.mono hB)
  refine closure_minimal ?_ hc.isClosed
  intro p hp
  obtain ⟨hs, hb⟩ := mem_source_and_mem_ball_of_chartBump_ne_zero hδ hp
  exact ⟨φ p, ball_subset_closedBall hb, φ.left_inv hs⟩

theorem continuous_chartBump [T2Space X] (φ : OpenPartialHomeomorph X RealFourSpace) {y : RealFourSpace} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall y δ ⊆ φ.target) : Continuous (chartBump φ y δ) := by
  refine continuous_of_tsupport fun p hp => ?_
  obtain ⟨x, hx, rfl⟩ := tsupport_chartBump_subset φ hδ hB hp
  have hs : φ.symm x ∈ φ.source := φ.map_target (hB hx)
  have he : chartBump φ y δ =ᶠ[𝓝 (φ.symm x)] fun p => piecewiseLinearBump y δ (φ p) :=
    Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hs) fun p hp => indicator_of_mem hp _
  exact ((continuous_piecewiseLinearBump y δ).continuousAt.comp (φ.continuousAt hs)).congr he.symm

theorem eventually_abs_globalize_sub_lt_of_isCompact [T2Space X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} (hA : 𝒜.IsAdmissible) {ι : Type} {l : Filter ι}
    (S : Finset X) {f : ι → 𝒜.LocalFamily ℝ} {f' : 𝒜.LocalFamily ℝ}
    (hfn : ∀ᶠ n in l, 𝒜.IsCompatible (f n)) (hf' : 𝒜.IsCompatible f')
    (hu : ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn (fun n => f n a) (f' a) l K)
    {K : Set X} (hK : IsCompact K) (hKS : ∀ q ∈ S, q ∉ K) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ p ∈ K, |𝒜.globalize (f n) p - 𝒜.globalize f' p| < ε := by
  intro ε hε
  obtain ⟨Kc, hKc, hcov⟩ := hA.exists_compact_shrinking
  have hL : ∀ a, IsCompact (Kc a ∩ (𝒜.chart a).symm ⁻¹' K) := fun a =>
    (hKc a).1.of_isClosed_subset (((𝒜.chart a).continuousOn_symm.mono (hKc a).2).preimage_isClosed_of_isClosed
      (hKc a).1.isClosed hK.isClosed) inter_subset_left
  have hLS : ∀ a, Kc a ∩ (𝒜.chart a).symm ⁻¹' K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a := fun a x hx =>
    ⟨(hKc a).2 hx.1, fun hS => hKS _ hS hx.2⟩
  have hev : ∀ᶠ n in l, ∀ a, ∀ x ∈ Kc a ∩ (𝒜.chart a).symm ⁻¹' K, dist (f' a x) (f n a x) < ε :=
    eventually_all.2 fun a => Metric.tendstoUniformlyOn_iff.1 (hu a _ (hLS a) (hL a)) ε hε
  filter_upwards [hev, hfn] with n hn hfn' p hp
  obtain ⟨a, hs, hi⟩ := hcov p
  rw [hA.globalize_eq_apply_chart hfn' a p hs, hA.globalize_eq_apply_chart hf' a p hs, abs_sub_comm, ← Real.dist_eq]
  exact hn a _ ⟨interior_subset hi, by simp only [mem_preimage, (𝒜.chart a).left_inv hs]; exact hp⟩

theorem tendsto_setIntegral_of_uniform_approx {ι : Type} {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {g : ι → RealFourSpace → ℝ}
    {g' : RealFourSpace → ℝ} (hg : ∀ᶠ n in l, ContinuousOn (g n) K) (hg' : ContinuousOn g' K)
    (hu : ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ K, |g n x - g' x| ≤ ε) :
    Tendsto (fun n => ∫ x in K, g n x) l (𝓝 (∫ x in K, g' x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set V := volume.real K
  have hV : 0 ≤ V := measureReal_nonneg
  filter_upwards [hg, hu (ε / (2 * (V + 1))) (by positivity)] with n hgn hun
  have hKf : volume K < ⊤ := hK.measure_lt_top
  rw [Real.dist_eq, ← integral_sub (hgn.integrableOn_compact hK) (hg'.integrableOn_compact hK)]
  have e := norm_setIntegral_le_of_norm_le_const hKf (f := fun x => g n x - g' x)
    (C := ε / (2 * (V + 1))) fun x hx => by rw [Real.norm_eq_abs]; exact hun x hx
  rw [Real.norm_eq_abs] at e
  have k : ε / (2 * (V + 1)) * V ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

end BumpLocalizedIntegral
end MonopoleEquations
