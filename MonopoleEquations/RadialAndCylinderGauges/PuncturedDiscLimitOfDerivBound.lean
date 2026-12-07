import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology
open Metric Filter
noncomputable section
namespace MonopoleEquations
namespace PuncturedDiscSmoothExtension
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma zero_not_mem_segment_of_re_mul_conj_nonneg {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 ≤ (a * (starRingEnd ℂ) b).re) :
    (0 : ℂ) ∉ segment ℝ a b := by
  rintro ⟨s, t, hs, ht, hst, h0⟩
  have e : (s • a + t • b) * (starRingEnd ℂ) b =
      (s : ℂ) * (a * (starRingEnd ℂ) b) + (t : ℂ) * (Complex.normSq b : ℂ) := by
    rw [Complex.real_smul, Complex.real_smul, ← Complex.mul_conj]; ring
  rw [h0, zero_mul] at e
  have e2 := congrArg Complex.re e
  simp only [Complex.zero_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at e2
  have hb2 : 0 < Complex.normSq b := Complex.normSq_pos.2 hb
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · subst ht0
    have : s = 1 := by linarith
    subst this
    apply ha; simpa using h0
  · nlinarith [mul_nonneg hs h, mul_pos ht0 hb2]

lemma mem_puncturedDisc_iff (δ : ℝ) (y : ℂ) : y ∈ puncturedDisc δ ↔ ‖y‖ < δ ∧ y ≠ 0 := by
  simp [puncturedDisc, mem_ball, dist_zero_right]

lemma norm_sub_le_of_norm_fderiv_le_of_re_mul_conj_nonneg (g : ℂ → A) {δ ε : ℝ}
    (H : ∀ y ∈ puncturedDisc δ, DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ ε) {a b : ℂ}
    (ha : a ∈ puncturedDisc δ) (hb : b ∈ puncturedDisc δ) (h : 0 ≤ (a * (starRingEnd ℂ) b).re) :
    ‖g a - g b‖ ≤ ε * ‖a - b‖ := by
  have hsub : segment ℝ a b ⊆ puncturedDisc δ := by
    intro y hy
    refine ⟨(convex_ball (0 : ℂ) δ).segment_subset ha.1 hb.1 hy, ?_⟩
    rintro rfl
    exact zero_not_mem_segment_of_re_mul_conj_nonneg ha.2 hb.2 h hy
  exact (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (H y (hsub hy)).1) (fun y hy => (H y (hsub hy)).2)
    (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)

lemma norm_sub_le_three_mul_of_norm_fderiv_le (g : ℂ → A) {δ ε : ℝ} (hε : 0 ≤ ε)
    (H : ∀ y ∈ puncturedDisc δ, DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ ε) {a b : ℂ}
    (ha : a ∈ puncturedDisc δ) (hb : b ∈ puncturedDisc δ) :
    ‖g a - g b‖ ≤ 3 * ε * (‖a‖ + ‖b‖) := by
  have hab : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  by_cases h : 0 ≤ (a * (starRingEnd ℂ) b).re
  · have := norm_sub_le_of_norm_fderiv_le_of_re_mul_conj_nonneg g H ha hb h
    nlinarith [norm_nonneg a, norm_nonneg b]
  · have key : ∀ σ : ℂ, ‖σ‖ = 1 → 0 ≤ ((σ * Complex.I * a) * (starRingEnd ℂ) b).re →
        0 ≤ (a * (starRingEnd ℂ) (σ * Complex.I * a)).re → ‖g a - g b‖ ≤ 3 * ε * (‖a‖ + ‖b‖) := by
      intro σ hσ h1 h2
      have hw : σ * Complex.I * a ∈ puncturedDisc δ := by
        rw [mem_puncturedDisc_iff] at ha ⊢
        refine ⟨by simpa [hσ] using ha.1, ?_⟩
        have : σ ≠ 0 := by intro h0; simp [h0] at hσ
        exact mul_ne_zero (mul_ne_zero this Complex.I_ne_zero) ha.2
      have e1 := norm_sub_le_of_norm_fderiv_le_of_re_mul_conj_nonneg g H ha hw h2
      have e2 := norm_sub_le_of_norm_fderiv_le_of_re_mul_conj_nonneg g H hw hb h1
      have n1 : ‖a - σ * Complex.I * a‖ ≤ 2 * ‖a‖ := by
        have := norm_sub_le a (σ * Complex.I * a); simp [hσ] at this; linarith
      have n2 : ‖σ * Complex.I * a - b‖ ≤ ‖a‖ + ‖b‖ := by
        have := norm_sub_le (σ * Complex.I * a) b; simpa [hσ] using this
      calc ‖g a - g b‖ ≤ ‖g a - g (σ * Complex.I * a)‖ + ‖g (σ * Complex.I * a) - g b‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε * (2 * ‖a‖) + ε * (‖a‖ + ‖b‖) := by
            gcongr
            · exact e1.trans (mul_le_mul_of_nonneg_left n1 hε)
            · exact e2.trans (mul_le_mul_of_nonneg_left n2 hε)
        _ ≤ 3 * ε * (‖a‖ + ‖b‖) := by nlinarith [norm_nonneg a, norm_nonneg b]
    have r2 : ∀ σ : ℂ, σ = 1 ∨ σ = -1 → (a * (starRingEnd ℂ) (σ * Complex.I * a)).re = 0 := by
      rintro σ (rfl | rfl) <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    by_cases him : (a * (starRingEnd ℂ) b).im ≤ 0
    · refine key 1 (by simp) ?_ (by rw [r2 1 (Or.inl rfl)])
      have : ((1 * Complex.I * a) * (starRingEnd ℂ) b).re = -(a * (starRingEnd ℂ) b).im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [this]; linarith
    · refine key (-1) (by simp) ?_ (by rw [r2 (-1) (Or.inr rfl)])
      have : ((-1 * Complex.I * a) * (starRingEnd ℂ) b).re = (a * (starRingEnd ℂ) b).im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [this]; linarith

lemma puncturedDisc_mem_nhdsWithin_zero {δ : ℝ} (hδ : 0 < δ) : puncturedDisc δ ∈ 𝓝[≠] (0 : ℂ) :=
  sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hδ) {0}

lemma exists_tendsto_nhdsWithin_zero_of_norm_fderiv_le [CompleteSpace A] (g : ℂ → A) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (H : ∀ y ∈ puncturedDisc δ, DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ ε) :
    ∃ c, Tendsto g (𝓝[≠] 0) (𝓝 c) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun η hη => ?_⟩
  set r := min δ (η / (6 * (ε + 1))) with hr
  have hr0 : 0 < r := lt_min hδ (by positivity)
  have hrη : 6 * (ε + 1) * r ≤ η := by
    have : r ≤ η / (6 * (ε + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨g '' puncturedDisc r, mem_map.2 (mem_of_superset (puncturedDisc_mem_nhdsWithin_zero hr0)
    (Set.subset_preimage_image g _)), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have Hr : ∀ y ∈ puncturedDisc r, DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ ε := fun y hy =>
    H y ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
  have := norm_sub_le_three_mul_of_norm_fderiv_le g hε Hr ha hb
  rw [dist_eq_norm]
  have hna : ‖a‖ < r := ((mem_puncturedDisc_iff r a).1 ha).1
  have hnb : ‖b‖ < r := ((mem_puncturedDisc_iff r b).1 hb).1
  nlinarith [norm_nonneg a, norm_nonneg b]

end PuncturedDiscSmoothExtension
end MonopoleEquations
