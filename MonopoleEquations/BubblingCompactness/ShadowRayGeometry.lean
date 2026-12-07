import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ShadowRayGeometry

def affinePlaneThrough (a u v : RealFourSpace) : Set RealFourSpace := {x | ∃ s t : ℝ, x = a + s • u + t • v}

theorem volume_affinePlaneThrough_eq_zero (a u v : RealFourSpace) : (volume : Measure RealFourSpace) (affinePlaneThrough a u v) = 0 := by
  classical
  let W : Submodule ℝ RealFourSpace := Submodule.span ℝ (({u, v} : Finset RealFourSpace) : Set RealFourSpace)
  have hW : W ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ W ≤ ({u, v} : Finset RealFourSpace).card :=
      finrank_span_finset_le_card _
    have h2 : ({u, v} : Finset RealFourSpace).card ≤ 2 := Finset.card_le_two
    rw [h, finrank_top] at h1
    have h3 : Module.finrank ℝ RealFourSpace = 4 := by simp
    omega
  have hA : AffineSubspace.mk' a W ≠ ⊤ := by
    intro h
    apply hW
    have := congrArg AffineSubspace.direction h
    simpa using this
  have hsub : affinePlaneThrough a u v ⊆ (AffineSubspace.mk' a W : Set RealFourSpace) := by
    rintro x ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    have hu : u ∈ W := Submodule.subset_span (by simp)
    have hv : v ∈ W := Submodule.subset_span (by simp)
    have : a + s • u + t • v -ᵥ a = s • u + t • v := by
      simp [vsub_eq_sub, add_assoc]
    rw [this]
    exact W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv)
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace _ _ hA)

theorem dense_compl_of_volume_eq_zero {N : Set RealFourSpace} (h : (volume : Measure RealFourSpace) N = 0) : Dense Nᶜ :=
  Measure.dense_of_ae (μ := (volume : Measure RealFourSpace)) (p := fun x => x ∈ Nᶜ) (compl_mem_ae_iff.2 h)

theorem exists_mem_not_mem_of_volume_eq_zero {U N : Set RealFourSpace} (hU : IsOpen U) (hne : U.Nonempty)
    (h : (volume : Measure RealFourSpace) N = 0) : ∃ x ∈ U, x ∉ N := by
  obtain ⟨x, hx, hxN⟩ := (dense_compl_of_volume_eq_zero h).inter_open_nonempty U hU hne
  exact ⟨x, hx, hxN⟩

theorem shadowRays_eq_biUnion (q : RealFourSpace) (S : Set RealFourSpace) : shadowRays q S = ⋃ p ∈ S, shadowRays q {p} := by
  ext y
  simp only [shadowRays, mem_ofPred_eq, mem_iUnion, mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨p, hp, σ, hσ, h⟩
    exact ⟨p, hp, p, rfl, σ, hσ, h⟩
  · rintro ⟨p, hp, _, rfl, σ, hσ, h⟩
    exact ⟨_, hp, σ, hσ, h⟩

theorem isClosed_shadowRays_singleton (q p : RealFourSpace) : IsClosed (shadowRays q {p}) := by
  set v : RealFourSpace := p - q with hv
  have hset : shadowRays q {p} =
      {y | y = p + (inner ℝ v (y - p) / inner ℝ v v) • v} ∩ {y | 0 ≤ inner ℝ v (y - p)} := by
    ext y
    constructor
    · rintro ⟨r, hr, σ, hσ, h⟩
      rw [mem_singleton_iff] at hr
      rw [hr] at h
      have hy : y - p = σ • v := by rw [h]; simp [hv]
      refine ⟨?_, ?_⟩
      · by_cases h0 : v = 0
        · simp only [mem_ofPred_eq]
          rw [h, ← hv, h0]; simp
        · have hvv : inner ℝ v v ≠ 0 := by simpa using h0
          simp only [mem_ofPred_eq]
          rw [hy, inner_smul_right, mul_div_assoc, div_self hvv, mul_one, ← hv] at *
          exact h
      · simp only [mem_ofPred_eq]
        rw [hy, inner_smul_right]
        exact mul_nonneg hσ real_inner_self_nonneg
    · rintro ⟨h1, h2⟩
      exact ⟨p, rfl, _, div_nonneg h2 real_inner_self_nonneg, h1⟩
  rw [hset]
  refine IsClosed.inter (isClosed_eq continuous_id ?_) (isClosed_le continuous_const ?_)
  · fun_prop (disch := skip)
  · fun_prop

theorem isClosed_shadowRays_of_finite (q : RealFourSpace) {S : Set RealFourSpace} (hS : S.Finite) : IsClosed (shadowRays q S) := by
  rw [shadowRays_eq_biUnion]
  exact hS.isClosed_biUnion fun p _ => isClosed_shadowRays_singleton q p

theorem volume_shadowRays_eq_zero (q : RealFourSpace) {S : Set RealFourSpace} (hS : S.Finite) : (volume : Measure RealFourSpace) (shadowRays q S) = 0 := by
  have hsub : shadowRays q S ⊆ ⋃ p ∈ S, affinePlaneThrough p (p - q) 0 := by
    rintro y ⟨p, hp, σ, -, h⟩
    exact mem_biUnion hp ⟨σ, 0, by simpa using h⟩
  refine measure_mono_null hsub ?_
  exact (measure_biUnion_null_iff hS.countable).2 fun p _ => volume_affinePlaneThrough_eq_zero _ _ _

theorem starConvex_diff_shadowRays {U S : Set RealFourSpace} (hc : Convex ℝ U) {q : RealFourSpace} (hq : q ∈ U) (hqS : q ∉ S) :
    StarConvex ℝ q (U \ shadowRays q S) := by
  rintro y ⟨hyU, hyR⟩ a b ha hb hab
  refine ⟨hc hq hyU ha hb hab, ?_⟩
  rintro ⟨p, hp, σ, hσ, he⟩
  have ha' : a = 1 - b := by linarith
  subst ha'
  by_cases hb0 : b = 0
  · subst hb0
    apply hqS
    have h1 : (1 + σ) • (q - p) = 0 := by
      linear_combination (norm := module) he
    have h2 : q - p = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · linarith
      · exact h
    rw [sub_eq_zero.1 h2]
    exact hp
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hb1 : b ≤ 1 := by linarith
    apply hyR
    refine ⟨p, hp, (1 + σ) / b - 1, ?_, ?_⟩
    · rw [sub_nonneg, le_div_iff₀ hbpos]
      linarith
    · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (b⁻¹) • he

theorem isGenericCenter_of_not_mem_affinePlaneThrough {q : RealFourSpace} {S : Set RealFourSpace} (hl : ∀ p ∈ S, ∀ p' ∈ S, q ∉ affinePlaneThrough p (p' - p) 0) :
    IsGenericCenter q S := by
  refine ⟨fun hq => hl q hq q hq ⟨0, 0, by simp⟩, ?_⟩
  intro p hp p' hp' hne
  rw [Set.disjoint_left]
  rintro y ⟨r, hr, σ, hσ, h1⟩ ⟨r', hr', σ', hσ', h2⟩
  rw [mem_singleton_iff] at hr hr'
  rw [hr] at h1
  rw [hr'] at h2
  have h : p + σ • (p - q) = p' + σ' • (p' - q) := h1.symm.trans h2
  by_cases hs : σ = σ'
  · subst hs
    apply hne
    have h3 : (1 + σ) • (p - p') = 0 := by
      linear_combination (norm := module) h
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact sub_eq_zero.1 h4
  · have hd : σ - σ' ≠ 0 := sub_ne_zero.2 hs
    refine hl p hp p' hp' ⟨-(1 + σ') / (σ - σ'), 0, ?_⟩
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (-(σ - σ')⁻¹) • h

theorem shadowRays_inter_shadowRays_eq {q q' : RealFourSpace} {S : Set RealFourSpace}
    (hl : ∀ p ∈ S, ∀ p' ∈ S, q' ∉ affinePlaneThrough q (p - q) (p' - q)) : shadowRays q S ∩ shadowRays q' S = S := by
  refine Subset.antisymm ?_ fun p hp => ⟨⟨p, hp, 0, le_rfl, by simp⟩, ⟨p, hp, 0, le_rfl, by simp⟩⟩
  rintro y ⟨⟨p, hp, σ, hσ, h1⟩, ⟨p', hp', σ', hσ', h2⟩⟩
  by_cases h0 : σ' = 0
  · subst h0
    rw [h2]
    simpa using hp'
  · exfalso
    have h : p + σ • (p - q) = p' + σ' • (p' - q') := h1.symm.trans h2
    refine hl p hp p' hp' ⟨-(1 + σ) / σ', (1 + σ') / σ', ?_⟩
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (σ'⁻¹) • h

end ShadowRayGeometry

open ShadowRayGeometry in
theorem shadowRaysGeometry : ShadowRaysGeometry := by
  intro U S hU hc hne hS
  refine ⟨fun q => ⟨isClosed_shadowRays_of_finite q hS, dense_compl_of_volume_eq_zero (volume_shadowRays_eq_zero q hS), ?_,
    fun hq hqS => starConvex_diff_shadowRays hc hq hqS⟩, ?_⟩
  · exact fun p hp => ⟨p, hp, 0, le_rfl, by simp⟩
  · have hN : (volume : Measure RealFourSpace) (⋃ p ∈ S, ⋃ p' ∈ S, affinePlaneThrough p (p' - p) 0) = 0 :=
      (measure_biUnion_null_iff hS.countable).2 fun p _ =>
        (measure_biUnion_null_iff hS.countable).2 fun p' _ => volume_affinePlaneThrough_eq_zero _ _ _
    obtain ⟨q, hqU, hq⟩ := exists_mem_not_mem_of_volume_eq_zero hU hne hN
    have hN' : (volume : Measure RealFourSpace) ((⋃ p ∈ S, ⋃ p' ∈ S, affinePlaneThrough p (p' - p) 0) ∪
        ⋃ p ∈ S, ⋃ p' ∈ S, affinePlaneThrough q (p - q) (p' - q)) = 0 :=
      measure_union_null hN ((measure_biUnion_null_iff hS.countable).2 fun p _ =>
        (measure_biUnion_null_iff hS.countable).2 fun p' _ => volume_affinePlaneThrough_eq_zero _ _ _)
    obtain ⟨q', hqU', hq'⟩ := exists_mem_not_mem_of_volume_eq_zero hU hne hN'
    rw [mem_union, not_or] at hq'
    refine ⟨q, hqU, q', hqU', ?_, ?_, ?_, ?_⟩
    · exact isGenericCenter_of_not_mem_affinePlaneThrough fun p hp p' hp' h => hq (mem_biUnion hp (mem_biUnion hp' h))
    · exact isGenericCenter_of_not_mem_affinePlaneThrough fun p hp p' hp' h => hq'.1 (mem_biUnion hp (mem_biUnion hp' h))
    · exact shadowRays_inter_shadowRays_eq fun p hp p' hp' h => hq'.2 (mem_biUnion hp (mem_biUnion hp' h))
    · exact dense_compl_of_volume_eq_zero (measure_union_null (volume_shadowRays_eq_zero q hS) (volume_shadowRays_eq_zero q' hS))

instance instFactShadowRaysGeometry : Fact ShadowRaysGeometry := ⟨shadowRaysGeometry⟩

end MonopoleEquations
