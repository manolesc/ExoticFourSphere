import MonopoleEquations.BubbleTreeModels.SegmentParallelTransport
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_homeomorph_eq_affine_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) (b : RealFourSpace) :
    ∃ Φ : RealFourSpace ≃ₜ RealFourSpace, ∀ z, Φ z = b + L z := by
  obtain ⟨E, rfl⟩ := hL
  exact ⟨E.toHomeomorph.trans (Homeomorph.addLeft b), fun z => rfl⟩

theorem integrable_integral_comp_affine_of_hasCompactSupport {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) (b : RealFourSpace) {G : RealFourSpace → ℝ} (hG : Continuous G)
    (hGc : HasCompactSupport G) : Integrable (fun z => G (b + L z)) ∧
      ∫ z, G (b + L z) = |(L.det)⁻¹| * ∫ u, G u := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_eq_affine_of_isInvertible hL b
  obtain ⟨E, rfl⟩ := hL
  refine ⟨?_, integral_comp_affine_eq E b G⟩
  have : (fun z => G (b + (E : RealFourSpace →L[ℝ] RealFourSpace) z)) = G ∘ Φ := by funext z; simp [hΦ]
  rw [this]
  exact (hG.comp Φ.continuous).integrable_of_hasCompactSupport (hGc.comp_homeomorph Φ)

theorem eventually_isInvertible_of_tendsto {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (h₀ : L₀.IsInvertible) (h : Tendsto L l (𝓝 L₀)) : ∀ᶠ n in l, (L n).IsInvertible := by
  obtain ⟨E, rfl⟩ := h₀
  filter_upwards [h E.nhds] with n hn
  obtain ⟨E', hE'⟩ := hn
  exact ⟨E', hE'⟩

theorem tendsto_apply_of_tendsto_baseSpace {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} {x : ι → RealFourSpace}
    {x₀ : RealFourSpace} (h : Tendsto L l (𝓝 L₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => L n (x n)) l (𝓝 (L₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := RealFourSpace) (F := RealFourSpace)).continuous.tendsto (L₀, x₀)).comp
    (h.prodMk_nhds hx)

theorem tendsto_apply_of_tendsto_representationSpace {ι : Type} {l : Filter ι} {L : ι → V →L[ℝ] V} {L₀ : V →L[ℝ] V} {x : ι → V}
    {x₀ : V} (h : Tendsto L l (𝓝 L₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => L n (x n)) l (𝓝 (L₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.tendsto (L₀, x₀)).comp
    (h.prodMk_nhds hx)

theorem eventually_forall_mem_dist_affine_lt {ι : Type} {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {b : ι → RealFourSpace} {b₀ : RealFourSpace}
    (hb : Tendsto b l (𝓝 b₀)) {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hL : Tendsto L l (𝓝 L₀))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, ∀ z ∈ K, dist (b n + L n z) (b₀ + L₀ z) < ε := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have h1 : ∀ᶠ n in l, dist (b n) b₀ < ε / 2 := Metric.tendsto_nhds.1 hb _ (by linarith)
  have h2 : ∀ᶠ n in l, dist (L n) L₀ < ε / 2 / (max R 0 + 1) :=
    Metric.tendsto_nhds.1 hL _ (by positivity)
  filter_upwards [h1, h2] with n hn1 hn2 z hz
  rw [dist_eq_norm] at hn1 hn2 ⊢
  have e : b n + L n z - (b₀ + L₀ z) = (b n - b₀) + (L n - L₀) z := by
    simp only [ContinuousLinearMap.sub_apply]; abel
  rw [e]
  have h3 : ‖(L n - L₀) z‖ ≤ ‖L n - L₀‖ * (max R 0) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ((hR z hz).trans (le_max_left _ _))
      (norm_nonneg _))
  have h4 : ‖L n - L₀‖ * max R 0 ≤ ε / 2 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < max R 0 + 1)).1 hn2
    nlinarith [norm_nonneg (L n - L₀)]
  calc ‖b n - b₀ + (L n - L₀) z‖ ≤ ‖b n - b₀‖ + ‖(L n - L₀) z‖ := norm_add_le _ _
    _ < ε := by linarith

end SampleFunctionalConvergence
end MonopoleEquations
