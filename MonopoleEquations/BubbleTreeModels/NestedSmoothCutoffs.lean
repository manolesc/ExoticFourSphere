import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothCutoffsAndInvariantMeasures

theorem exists_contDiff_eq_zero_iff_mem_eq_one_iff_mem {s t : Set RealFourSpace} (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : RealFourSpace → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, x ∈ s ↔ f x = 0) ∧
      (∀ x, x ∈ t ↔ f x = 1) := by
  obtain ⟨f, hf, hr, h0, h1⟩ :=
    exists_contMDiff_zero_iff_one_iff_of_isClosed 𝓘(ℝ, RealFourSpace) (n := ⊤) hs ht hd
  refine ⟨f, contMDiff_iff_contDiff.mp hf, fun x => ?_, h0, h1⟩
  exact hr (mem_range_self x)

theorem exists_nested_contDiff_cutoffs {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ρ rt : RealFourSpace → ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ rt ∧ HasCompactSupport rt ∧ tsupport rt ⊆ U ∧
      (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1 ∧ 0 ≤ rt x ∧ rt x ≤ 1) ∧ (∀ᶠ x in 𝓝ˢ (tsupport ρ), rt x = 1) ∧
      ∀ x ∈ K, ρ x = 1 := by
  obtain ⟨δ', hδ', hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  set δ := δ' / 3 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ, hρ, hρb, hρ0, hρ1⟩ := exists_contDiff_eq_zero_iff_mem_eq_one_iff_mem (s := (thickening δ K)ᶜ) (t := cthickening (δ / 2) K)
    isOpen_thickening.isClosed_compl isClosed_cthickening
    (disjoint_compl_left_iff_subset.mpr (cthickening_subset_thickening' hδ (by linarith) K))
  obtain ⟨rt, hrt, hrtb, hrt0, hrt1⟩ := exists_contDiff_eq_zero_iff_mem_eq_one_iff_mem (s := (thickening (2 * δ) K)ᶜ)
    (t := cthickening (3 / 2 * δ) K) isOpen_thickening.isClosed_compl isClosed_cthickening
    (disjoint_compl_left_iff_subset.mpr (cthickening_subset_thickening' (by positivity) (by linarith) K))
  have hsuppρ : tsupport ρ ⊆ cthickening δ K := by
    refine (closure_mono ?_).trans (closure_thickening_subset_cthickening _ _)
    intro x hx
    by_contra h
    exact hx ((hρ0 x).mp h)
  have hsupprt : tsupport rt ⊆ cthickening (2 * δ) K := by
    refine (closure_mono ?_).trans (closure_thickening_subset_cthickening _ _)
    intro x hx
    by_contra h
    exact hx ((hrt0 x).mp h)
  have hU' : cthickening (2 * δ) K ⊆ U := (cthickening_mono (by linarith) K).trans hsub
  refine ⟨ρ, rt, hρ, hrt, ?_, hsupprt.trans hU', fun x => ⟨(hρb x).1, (hρb x).2, (hrtb x).1, (hrtb x).2⟩,
    ?_, fun x hx => (hρ1 x).mp (self_subset_cthickening K hx)⟩
  · exact (hK.cthickening (r := 2 * δ)).of_isClosed_subset (isClosed_tsupport _) hsupprt
  · have hop : thickening (3 / 2 * δ) K ∈ 𝓝ˢ (tsupport ρ) :=
      isOpen_thickening.mem_nhdsSet.mpr
        (hsuppρ.trans (cthickening_subset_thickening' (by positivity) (by linarith) K))
    filter_upwards [hop] with x hx
    exact (hrt1 x).mp (thickening_subset_cthickening _ _ hx)

end SmoothCutoffsAndInvariantMeasures
end MonopoleEquations
