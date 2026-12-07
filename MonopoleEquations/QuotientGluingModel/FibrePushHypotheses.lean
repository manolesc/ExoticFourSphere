import MonopoleEquations.QuotientGluingModel.TruncatedHeightMonotone
open Set FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FibrePushMonotone
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

theorem cappedTubeHeight_le_two (D : TubeFace) (u : ComplexTwoSpace) : g.cappedTubeHeight D u ≤ 2 := by
  unfold GluingData.cappedTubeHeight; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem scaledLogNorm_le_truncatedHeight (D : TubeFace) (p : ComplexTwoSpace) : g.scaledLogNorm p.1 ≤ g.truncatedHeight D p := by
  unfold GluingData.truncatedHeight
  have : 0 ≤ ∑ j, endSlope D j * max 0 (-500 - g.neighborOffset D j p.2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (endSlope_nonneg D j) (le_max_left _ _)
  linarith

structure PushHypotheses (g : GluingData) : Prop where
  depth_pos : 0 < g.depth
  cappedTubeHeight_spec : ∀ D, (∀ p ∈ g.normalizedTubeDomain D, g.cappedTubeHeight D (g.normalizedTubeChart D p) = min (g.truncatedHeight D p) 2) ∧
    (∀ u, u ∉ tube g.params D → g.cappedTubeHeight D u = 2) ∧ ContinuousOn (g.cappedTubeHeight D) genericLocus
  fibrePushProperties : g.FibrePushProperties
  fromNormalizedProperties : g.FromNormalizedProperties
  normalizedTubeChartProperties : g.NormalizedTubeChartProperties
  tubeNeighborProperties : g.TubeNeighborProperties

theorem exists_normalizedTubeChart_eq_of_cappedTubeHeight_lt_two (hE : PushHypotheses g) {D : TubeFace} {u : ComplexTwoSpace} (hu : g.cappedTubeHeight D u < 2) :
    ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = u ∧ g.truncatedHeight D q = g.cappedTubeHeight D u := by
  by_cases hT : u ∈ tube g.params D
  · rw [← hE.normalizedTubeChartProperties.image_normalizedTubeChart D] at hT
    obtain ⟨q, hq, rfl⟩ := hT
    refine ⟨q, hq, rfl, ?_⟩
    rw [(hE.cappedTubeHeight_spec D).1 q hq] at hu ⊢
    exact (min_eq_left (le_of_lt (by
      by_contra h; push Not at h; rw [min_eq_right h] at hu; exact lt_irrefl _ hu))).symm
  · rw [(hE.cappedTubeHeight_spec D).2.1 u hT] at hu; exact absurd hu (lt_irrefl _)

theorem cappedTubeHeight_sub_le_cappedTubeHeight_fibrePush (hE : PushHypotheses g) (D D' : TubeFace) (hDD : D ≠ D') (a s : ℝ) (u : ComplexTwoSpace) (ha : a ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ genericLocus) :
    g.cappedTubeHeight D' u - (if D = .horizontalNegDeck ∧ D' = .horizontalNeg then max 0 (a - g.cappedTubeHeight D u) else 0) ≤
      g.cappedTubeHeight D' (g.fibrePush D a s u) := by
  have hX : 0 ≤ (if D = .horizontalNegDeck ∧ D' = .horizontalNeg then max 0 (a - g.cappedTubeHeight D u) else 0) := by
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  by_cases hfix : a ≤ g.cappedTubeHeight D u
  · rw [hE.fibrePushProperties.push_eq_self_of_eq_zero_or_le D a s u ha (Or.inr hfix)]; linarith
  push Not at hfix
  have h : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u := by
    by_contra h
    have : u ∉ tube g.params D := by
      rw [← hE.normalizedTubeChartProperties.image_normalizedTubeChart D]; rintro ⟨p, hp, hpu⟩; exact h ⟨p, hp, hpu⟩
    rw [(hE.cappedTubeHeight_spec D).2.1 u this] at hfix; linarith
  set p := h.choose with hpdef
  have hp : p ∈ g.normalizedTubeDomain D := h.choose_spec.1
  have hpu : g.normalizedTubeChart D p = u := h.choose_spec.2
  have hrp : g.cappedTubeHeight D u = min (g.truncatedHeight D p) 2 := by rw [← hpu]; exact (hE.cappedTubeHeight_spec D).1 p hp
  have hht : g.truncatedHeight D p < a := by
    rw [hrp] at hfix
    rcases le_total (g.truncatedHeight D p) 2 with h2 | h2
    · rwa [min_eq_left h2] at hfix
    · rw [min_eq_right h2] at hfix; linarith
  set Δ := max 0 (a - g.truncatedHeight D p) with hΔdef
  have hΔ : Δ = a - g.truncatedHeight D p := max_eq_right (by linarith)
  have hrD : g.cappedTubeHeight D u = g.truncatedHeight D p := by rw [hrp]; exact min_eq_left (by linarith)
  have hp1 : p.1 ≠ 0 := hE.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain D p hp
  let P : ℝ → ComplexTwoSpace := fun s => (p.1 * ((Real.exp (g.heightUnit * (s * Δ)) : ℝ) : ℂ), p.2)
  have hpush : ∀ s, g.fibrePush D a s u = g.normalizedTubeChart D (P s) := fun s => by
    unfold GluingData.fibrePush; rw [dif_pos h]
  have hlrP : ∀ s, g.scaledLogNorm (P s).1 = g.scaledLogNorm p.1 + s * Δ := fun s => scaledLogNorm_mul_exp g hE.depth_pos p.1 hp1 _
  have hhtP : ∀ s, g.truncatedHeight D (P s) = g.truncatedHeight D p + s * Δ := fun s => by
    unfold GluingData.truncatedHeight; rw [hlrP]; ring
  have hPdom : ∀ s ∈ Icc (0 : ℝ) 1, P s ∈ g.normalizedTubeDomain D := fun s hs => by
    refine hE.fibrePushProperties.mem_normalizedTubeDomain_of_height_le D (P s) ?_ hp.1 hp.2.1 ?_
    · exact mul_ne_zero hp1 (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    · rw [hhtP]; nlinarith [hs.1, hs.2]
  set f : ℝ → ℝ := fun s => g.cappedTubeHeight D' (g.fibrePush D a s u) with hfdef
  have hf : ContinuousOn f (Icc 0 1) := by
    have hc := hE.fibrePushProperties.continuousOn_push D
    have h1 : ContinuousOn (fun s : ℝ => g.fibrePush D a s u) (Icc 0 1) :=
      hc.comp (f := fun s : ℝ => (a, s, u)) (Continuous.continuousOn (by fun_prop))
        (fun s hs => ⟨ha, hs, hu⟩)
    exact (hE.cappedTubeHeight_spec D').2.2.comp h1 (fun s hs => hE.fibrePushProperties.push_mem_genericLocus D a s u ha hs hu)
  have hf0 : f 0 = g.cappedTubeHeight D' u := by
    simp only [hfdef]; rw [hE.fibrePushProperties.push_eq_self_of_eq_zero_or_le D a 0 u ha (Or.inl rfl)]
  have hpair : ∀ s1 s2, 0 ≤ s1 → s1 ≤ s2 → s2 ≤ 1 → f s1 < 2 → f s2 < 2 →
      f s1 - (if D = .horizontalNegDeck ∧ D' = .horizontalNeg then (s2 - s1) * Δ else 0) ≤ f s2 := by
    intro s1 s2 h0 h12 h21 hf1 hf2
    obtain ⟨q1, hq1, hqe1, hqh1⟩ := exists_normalizedTubeChart_eq_of_cappedTubeHeight_lt_two hE hf1
    obtain ⟨q2, hq2, hqe2, hqh2⟩ := exists_normalizedTubeChart_eq_of_cappedTubeHeight_lt_two hE hf2
    rw [hpush] at hqe1 hqe2
    have := truncatedHeight_mono_of_normalizedTubeChart_eq hE.normalizedTubeChartProperties hE.tubeNeighborProperties hDD (hPdom s1 ⟨h0, h12.trans h21⟩) (hPdom s2 ⟨h0.trans h12, h21⟩) hq1 hq2
      hqe1.symm hqe2.symm rfl (by rw [hlrP, hlrP]; nlinarith [le_max_left 0 (a - g.truncatedHeight D p)])
    rw [hlrP, hlrP] at this
    simp only [hfdef, ← hqh1, ← hqh2]
    convert this using 2
    split_ifs <;> ring
  have hΔ0 : 0 ≤ Δ := le_max_left _ _
  set W : ℝ := if D = .horizontalNegDeck ∧ D' = .horizontalNeg then s * Δ else 0 with hWdef
  have hW0 : 0 ≤ W := by
    simp only [hWdef]; split_ifs
    · exact mul_nonneg hs.1 hΔ0
    · exact le_rfl
  have hWX : W ≤ (if D = .horizontalNegDeck ∧ D' = .horizontalNeg then max 0 (a - g.cappedTubeHeight D u) else 0) := by
    simp only [hWdef]; split_ifs
    · rw [hrD, ← hΔdef]; nlinarith [hs.2, hs.1, hΔ0]
    · exact le_rfl
  suffices hmain : f 0 ≤ f s + W by rw [← hf0]; linarith
  by_contra hc
  push Not at hc
  have hsub := intermediate_value_Icc' hs.1 (hf.mono (Icc_subset_Icc le_rfl hs.2))
  obtain ⟨s1, hs1, hfs1⟩ := hsub (show (f 0 + f s + W) / 2 ∈ Icc (f s) (f 0) from
    ⟨by linarith, by linarith⟩)
  have hf0le : f 0 ≤ 2 := by rw [hf0]; exact cappedTubeHeight_le_two _ _
  have := hpair s1 s hs1.1 hs1.2 hs.2 (by rw [hfs1]; linarith) (by linarith)
  rw [hfs1] at this
  have hle : (if D = .horizontalNegDeck ∧ D' = .horizontalNeg then (s - s1) * Δ else 0) ≤ W := by
    simp only [hWdef]; split_ifs
    · nlinarith [hs1.1, hΔ0]
    · exact le_rfl
  linarith

end MonopoleEquations.FibrePushMonotone
