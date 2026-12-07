import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformConvergenceOnCompacts

theorem eventually_norm_sub_lt_on_compact_of_tendsto {ι Θ E : Type} [TopologicalSpace Θ] [NormedAddCommGroup E] (l : Ultrafilter ι)
    (K' S : Set Θ) (f : ι → Θ → E) (f₀ : Θ → E) (hK' : IsCompact K') (hsub : K' ⊆ S)
    (hf₀ : ContinuousOn f₀ S)
    (hconv : ∀ (θ : ι → Θ) (θ₀ : Θ), θ₀ ∈ S → (∀ n, θ n ∈ S) → Tendsto θ l (𝓝 θ₀) →
      Tendsto (fun n => f n (θ n)) l (𝓝 (f₀ θ₀)))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in (l : Filter ι), ∀ θ ∈ K', ‖f n θ - f₀ θ‖ < ε := by
  classical
  rcases K'.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact Filter.Eventually.of_forall fun n θ hθ => by simp [h0] at hθ
  by_contra h
  have hb : ∀ᶠ n in (l : Filter ι), ¬ ∀ θ ∈ K', ‖f n θ - f₀ θ‖ < ε := Ultrafilter.eventually_not.2 h
  let θ : ι → Θ := fun n =>
    if h : ∃ θ ∈ K', ε ≤ ‖f n θ - f₀ θ‖ then h.choose else x₀
  have hθK : ∀ n, θ n ∈ K' := by
    intro n
    simp only [θ]
    split_ifs with h
    · exact h.choose_spec.1
    · exact hx₀
  have hle : ((l.map θ : Ultrafilter Θ) : Filter Θ) ≤ 𝓟 K' := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact Filter.univ_mem' hθK
  obtain ⟨θ₀, hθ₀, hlim⟩ := hK'.ultrafilter_le_nhds (l.map θ) hle
  have ht : Tendsto θ l (𝓝 θ₀) := by
    rw [Ultrafilter.coe_map] at hlim; exact hlim
  have h1 := hconv θ θ₀ (hsub hθ₀) (fun n => hsub (hθK n)) ht
  have h2 : Tendsto (fun n => f₀ (θ n)) l (𝓝 (f₀ θ₀)) :=
    (hf₀ θ₀ (hsub hθ₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, Filter.Eventually.of_forall fun n => hsub (hθK n)⟩)
  have h3 : Tendsto (fun n => f n (θ n) - f₀ (θ n)) l (𝓝 0) := by
    simpa using h1.sub h2
  have h4 : ∀ᶠ n in (l : Filter ι), ‖f n (θ n) - f₀ (θ n)‖ < ε := by
    have := (tendsto_norm_zero.comp h3).eventually (gt_mem_nhds hε)
    simpa using this
  obtain ⟨n, hn1, hn2⟩ := (h4.and hb).exists
  have hex : ∃ θ ∈ K', ε ≤ ‖f n θ - f₀ θ‖ := by
    push Not at hn2; exact hn2
  have : ε ≤ ‖f n (θ n) - f₀ (θ n)‖ := by
    simp only [θ, dif_pos hex]; exact hex.choose_spec.2
  linarith

theorem exists_isCompact_subset_inter_measure_diff_lt {Θ : Type} [TopologicalSpace Θ] [T2Space Θ] [SecondCountableTopology Θ]
    [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasureOnCompacts μ] (K G : Set Θ) (hK : IsCompact K) (hG : IsOpen G)
    (hKG : μ (K \ G) = 0) {δ : ENNReal} (hδ : δ ≠ 0) :
    ∃ K', K' ⊆ K ∩ G ∧ IsCompact K' ∧ μ (K \ K') < δ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hm : MeasurableSet (K ∩ G) := hKm.inter hG.measurableSet
  have hfin : (μ.restrict K) (K ∩ G) ≠ ⊤ := by
    rw [Measure.restrict_apply hm]; exact (measure_mono inter_subset_left).trans_lt
      (measure_mono inter_subset_left |>.trans_lt hK.measure_lt_top) |>.ne
  obtain ⟨K', hK'sub, hK'c, hlt⟩ := hm.exists_isCompact_sdiff_lt hfin hδ
  refine ⟨K', hK'sub, hK'c, ?_⟩
  have hK'm : MeasurableSet K' := hK'c.isClosed.measurableSet
  rw [Measure.restrict_apply (hm.diff hK'm)] at hlt
  calc μ (K \ K') ≤ μ ((K ∩ G) \ K' ∩ K ∪ K \ G) := by
        apply measure_mono
        intro x hx
        by_cases hxG : x ∈ G
        · exact Or.inl ⟨⟨⟨hx.1, hxG⟩, hx.2⟩, hx.1⟩
        · exact Or.inr ⟨hx.1, hxG⟩
    _ ≤ μ ((K ∩ G) \ K' ∩ K) + μ (K \ G) := measure_union_le _ _
    _ < δ := by rw [hKG, add_zero]; exact hlt

end UniformConvergenceOnCompacts
end MonopoleEquations
