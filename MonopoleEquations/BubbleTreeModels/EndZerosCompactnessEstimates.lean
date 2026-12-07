import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EndZerosCompactness

theorem exists_finset_biUnion_mem_of_ultrafilter {Y ι : Type*} (F : Filter Y) (W : ι → Set Y)
    (h : ∀ 𝒰 : Ultrafilter Y, ↑𝒰 ≤ F → ∃ i, W i ∈ 𝒰) : ∃ s : Finset ι, (⋃ i ∈ s, W i) ∈ F := by
  classical
  by_contra hne
  push Not at hne
  set G : Finset ι → Filter Y := fun s => F ⊓ 𝓟 (⋃ i ∈ s, W i)ᶜ with hGdef
  have hG : ∀ s, (G s).NeBot := fun s =>
    Filter.neBot_iff.2 fun h => hne s (Filter.mem_iff_inf_principal_compl.2 h)
  have hmono : ∀ s t : Finset ι, s ⊆ t → G t ≤ G s := fun s t hst =>
    inf_le_inf_left _ (principal_mono.2 (compl_subset_compl.2
      (biUnion_subset_biUnion_left (Finset.coe_subset.2 hst))))
  have hd : Directed (· ≥ ·) G := fun s t =>
    ⟨s ∪ t, hmono _ _ Finset.subset_union_left, hmono _ _ Finset.subset_union_right⟩
  have : Nonempty (Finset ι) := ⟨∅⟩
  have hne' : (⨅ s, G s).NeBot := iInf_neBot_of_directed' hd hG
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter Y, (𝒰 : Filter Y) ≤ ⨅ s, G s :=
    ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
  have hF : (𝒰 : Filter Y) ≤ F := h𝒰.trans ((iInf_le _ ∅).trans inf_le_left)
  obtain ⟨i, hi⟩ := h 𝒰 hF
  have h1 : (W i)ᶜ ∈ G {i} := mem_inf_of_right (mem_principal.2
    (compl_subset_compl.2 (subset_biUnion_of_mem (u := fun j => W j)
      (Finset.mem_coe.2 (Finset.mem_singleton_self i)))))
  have h3 : (𝒰 : Filter Y) ≤ G {i} := h𝒰.trans (iInf_le G {i})
  have h2 : (W i)ᶜ ∈ (𝒰 : Filter Y) := Filter.le_def.mp h3 _ h1
  exact (Ultrafilter.compl_mem_iff_notMem.1 h2) hi

theorem exists_smooth_bump_eq_one_on_Icc (η : ℝ) (h0 : 0 < η) (h1 : η < 1 / 2) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ χ 0 = 0 ∧ χ 1 = 0 ∧ ∀ x ∈ Icc η (1 - η), χ x = 1 := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - η, 1 / 2, by linarith, by linarith⟩
  have hs : ∀ x : ℝ, 1 / 2 ≤ dist x (1 / 2) → f x = 0 := fun x hx => by
    have : x ∉ Function.support f := by rw [f.support_eq]; simpa [f] using hx
    simpa using this
  refine ⟨f, f.contDiff, fun x => ⟨f.nonneg, f.le_one⟩, hs 0 ?_, hs 1 ?_, fun x hx => ?_⟩
  · rw [Real.dist_eq]; norm_num [abs_of_neg]
  · rw [Real.dist_eq]; norm_num [abs_of_pos]
  · apply f.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_sub_le_iff]
    exact ⟨by simp only [f]; linarith [hx.2], by simp only [f]; linarith [hx.1]⟩

theorem exists_uniform_dist_le_mul_of_finite {X Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {ι : Type*} [Finite ι]
    (F : Filter X) (f : ι → X → Z) (h : ∀ i, ∃ K, ∃ U ∈ F, LipschitzOnWith K (f i) U) :
    ∃ K, ∃ U ∈ F, ∀ i, LipschitzOnWith K (f i) U := by
  choose K U hU hL using h
  cases nonempty_fintype ι
  refine ⟨∑ i, K i, ⋂ i, U i, iInter_mem.2 hU, fun i => ((hL i).mono (iInter_subset _ i)).weaken ?_⟩
  exact Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i)

theorem exists_dist_comp_le_mul_of_contDiffOn {X E F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set X} {z : X} (hz : z ∈ A) {c : X → E}
    (hc : ∃ L, ∃ U ∈ 𝓝[A] z, LipschitzOnWith L c U) {b : E → F} {V : Set E} (hV : IsOpen V)
    (hcz : c z ∈ V) (hb : ContDiffOn ℝ ∞ b V) : ∃ K, ∃ U ∈ 𝓝[A] z, LipschitzOnWith K (b ∘ c) U := by
  obtain ⟨L, U, hU, hLc⟩ := hc
  have hb1 : ContDiffAt ℝ 1 b (c z) :=
    (hb.contDiffAt (hV.mem_nhds hcz)).of_le (by exact_mod_cast le_top)
  obtain ⟨K, t, ht, hK⟩ := hb1.exists_lipschitzOnWith
  have hcw : ContinuousWithinAt c A z :=
    (hLc.continuousOn z (mem_of_mem_nhdsWithin hz hU)).mono_of_mem_nhdsWithin hU
  exact ⟨K * L, U ∩ c ⁻¹' t, inter_mem hU (hcw ht), hK.comp (hLc.mono inter_subset_left)
    fun x hx => hx.2⟩

theorem continuousWithinAt_of_dist_le_mul {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] {A : Set X} {z : X}
    (hz : z ∈ A) {c : X → E} (hc : ∃ L, ∃ U ∈ 𝓝[A] z, LipschitzOnWith L c U) :
    ContinuousWithinAt c A z := by
  obtain ⟨L, U, hU, hLc⟩ := hc
  exact (hLc.continuousOn z (mem_of_mem_nhdsWithin hz hU)).mono_of_mem_nhdsWithin hU

theorem exists_notMem_sum_abs_lt_of_volume_eq_zero {J : Type} [Fintype J] (B : Set (EuclideanSpace ℝ J)) (hB : volume B = 0)
    (m : ℝ) (hm : 0 < m) : ∃ w : EuclideanSpace ℝ J, w ∉ B ∧ ∑ j, |w j| < m := by
  have hr : 0 < m / (Fintype.card J + 1) := div_pos hm (by positivity)
  have hpos := Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ J) hr
  have : ¬ ball (0 : EuclideanSpace ℝ J) (m / (Fintype.card J + 1)) ⊆ B := fun h =>
    hpos.ne' (measure_mono_null h hB)
  obtain ⟨w, hw, hwB⟩ := not_subset.1 this
  refine ⟨w, hwB, ?_⟩
  rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hw
  calc ∑ j, |w j| ≤ ∑ _j : J, ‖w‖ := Finset.sum_le_sum fun j _ => by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
    _ = Fintype.card J * ‖w‖ := by simp
    _ ≤ (Fintype.card J + 1) * ‖w‖ := by nlinarith [norm_nonneg w]
    _ < m := by linarith

end EndZerosCompactness
end MonopoleEquations
