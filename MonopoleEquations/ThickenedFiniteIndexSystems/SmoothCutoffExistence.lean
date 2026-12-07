import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothCutoffExistence

theorem exists_pos_mem_of_norm_snd_le {E F : Type} [TopologicalSpace E] [NormedAddCommGroup F] (C Q : Set (E × F))
    (hC : IsCompact C) (hQ : IsOpen Q) (h0 : ∀ p ∈ C, p.2 = 0 → p ∈ Q) :
    ∃ ε > 0, ∀ p ∈ C, ‖p.2‖ ≤ ε → p ∈ Q := by
  rcases (C \ Q).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun p hp _ => ?_⟩
    by_contra hq
    have : p ∈ C \ Q := ⟨hp, hq⟩
    rw [he] at this
    exact this
  · have hK : IsCompact (C \ Q) := hC.diff hQ
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne
      (continuous_norm.comp continuous_snd).continuousOn
    have hpos : 0 < ‖p₀.2‖ := by
      rcases (norm_nonneg p₀.2).lt_or_eq with h | h
      · exact h
      · exact absurd (h0 p₀ hp₀.1 (norm_eq_zero.1 h.symm)) hp₀.2
    refine ⟨‖p₀.2‖ / 2, by positivity, fun p hp hle => ?_⟩
    by_contra hq
    have := hmin ⟨hp, hq⟩
    have h2 : ‖p₀.2‖ ≤ ‖p.2‖ := this
    linarith

theorem exists_smooth_cutoff [Fact ExistsSmoothPartitionOfUnity] {r : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] (K : FibredBundleSection r Y)
    (C V : Set Y) (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ (χ : Y → ℝ) (U : Set Y), (K.IsSmoothFamily fun _ => χ) ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ V ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ IsOpen U ∧ C ⊆ U ∧ ∀ y ∈ U, χ y = 1 := by
  obtain ⟨n, p, χs, hχs, hle, hev⟩ := (Fact.out : ExistsSmoothPartitionOfUnity) r Y K C (fun _ => V) hC
    (fun y hy => hV.mem_nhds (hCV hy))
  obtain ⟨U, hUo, hCU, hU⟩ := eventually_nhdsSet_iff_exists.1 hev
  have hsub : tsupport (fun y => ∑ j, χs j y) ⊆ ⋃ j, tsupport (χs j) := by
    refine closure_minimal ?_ (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
    intro y hy
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    apply hy
    exact Finset.sum_eq_zero fun j _ => image_eq_zero_of_notMem_tsupport (hn j)
  refine ⟨fun y => ∑ j, χs j y, U, ?_, ?_, ?_, ?_, hUo, hCU, hU⟩
  · intro i
    have : ((fun y => ∑ j, χs j y) ∘ (K.chart i).symm) = fun v => ∑ j, (χs j ∘ (K.chart i).symm) v := rfl
    rw [this]
    exact ContDiffOn.sum fun j _ => (hχs j).2.2.2.2 i
  · exact (isCompact_iUnion fun j => (hχs j).2.1).of_isClosed_subset (isClosed_tsupport _) hsub
  · exact hsub.trans (iUnion_subset fun j => (hχs j).2.2.1)
  · exact fun y => ⟨Finset.sum_nonneg fun j _ => (hχs j).2.2.2.1 y, hle y⟩

end SmoothCutoffExistence
end MonopoleEquations
