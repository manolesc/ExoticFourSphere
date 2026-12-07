import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps

open Set unitInterval

namespace FourManifoldQuotient
namespace FoldJumpHolonomy

noncomputable def tubePoint (ε : ℝ) (w : ℂ) (θ : ℝ) : ℂ × Circle × ℝ := (w, Circle.exp θ, ε)

theorem sq_norm_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem one_add_conj_ne_zero (w : ℂ) (hw : w ≠ -1) : 1 + (starRingEnd ℂ) w ≠ 0 := by
  intro h
  apply hw
  have : (starRingEnd ℂ) w = -1 := by linear_combination h
  have := congrArg (starRingEnd ℂ) this
  simpa using this

theorem conjFractionalLinear_im (w : ℂ) :
    (conjFractionalLinear w).im = 4 * w.im / Complex.normSq (1 + (starRingEnd ℂ) w) := by
  simp only [conjFractionalLinear, Complex.div_im]
  simp
  ring

theorem conjFractionalLinear_im_nonneg {w : ℂ} (h : 0 ≤ w.im) : 0 ≤ (conjFractionalLinear w).im := by
  rw [conjFractionalLinear_im]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem conjFractionalLinear_im_nonpos {w : ℂ} (h : w.im ≤ 0) : (conjFractionalLinear w).im ≤ 0 := by
  rw [conjFractionalLinear_im]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem conjFractionalLinear_im_neg {w : ℂ} (h : w.im < 0) : (conjFractionalLinear w).im < 0 := by
  rw [conjFractionalLinear_im]
  have hne : 1 + (starRingEnd ℂ) w ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hne)

theorem conjFractionalLinear_add_one {w : ℂ} (hw : w ≠ -1) : conjFractionalLinear w + 1 = 4 / (1 + (starRingEnd ℂ) w) := by
  have := one_add_conj_ne_zero w hw
  rw [conjFractionalLinear]; field_simp; ring

theorem norm_conjFractionalLinear_add_one {w : ℂ} (hw : w ≠ -1) : ‖conjFractionalLinear w + 1‖ = 4 / ‖w + 1‖ := by
  rw [conjFractionalLinear_add_one hw, norm_div]
  have : (1 + (starRingEnd ℂ) w) = (starRingEnd ℂ) (w + 1) := by simp [add_comm]
  rw [this, Complex.norm_conj]; simp

theorem ne_neg_one_of_norm_add_one_pos {w : ℂ} (h : 0 < ‖w + 1‖) : w ≠ -1 := by
  rintro rfl; simp at h

theorem norm_conjFractionalLinear_le_nine {w : ℂ} (h : 1 / 2 ≤ ‖w + 1‖) : ‖conjFractionalLinear w‖ ≤ 9 := by
  have hw : w ≠ -1 := ne_neg_one_of_norm_add_one_pos (by linarith)
  have h1 : ‖conjFractionalLinear w + 1‖ ≤ 8 := by
    rw [norm_conjFractionalLinear_add_one hw, div_le_iff₀ (by linarith)]; linarith
  have h2 : ‖conjFractionalLinear w‖ ≤ ‖conjFractionalLinear w + 1‖ + ‖(1 : ℂ)‖ := by
    have := norm_sub_le (conjFractionalLinear w + 1) 1
    simpa using this
  simp at h2; linarith

theorem conjFractionalLinear_ne_one {w : ℂ} (hw : w ≠ 1) : conjFractionalLinear w ≠ 1 := by
  intro h
  by_cases h0 : 1 + (starRingEnd ℂ) w = 0
  · simp [conjFractionalLinear, h0] at h
  · rw [conjFractionalLinear, div_eq_iff h0] at h
    apply hw
    have : (starRingEnd ℂ) w = 1 := by linear_combination (-1/2 : ℂ) * h
    have := congrArg (starRingEnd ℂ) this
    simpa using this

theorem conjFractionalLinear_ne_neg_one (w : ℂ) : conjFractionalLinear w ≠ -1 := by
  intro h
  by_cases h0 : 1 + (starRingEnd ℂ) w = 0
  · simp [conjFractionalLinear, h0] at h
  · rw [conjFractionalLinear, div_eq_iff h0] at h
    have := congrArg Complex.re h
    simp at this
    linarith

theorem conjFractionalLinear_eq_self_of_norm_add_one_eq_two {w : ℂ} (h : ‖w + 1‖ = 2) : conjFractionalLinear w = w := by
  have hw : w ≠ -1 := ne_neg_one_of_norm_add_one_pos (by rw [h]; norm_num)
  have h0 := one_add_conj_ne_zero w hw
  rw [conjFractionalLinear, div_eq_iff h0]
  have h2 : ‖w + 1‖ ^ 2 = 4 := by rw [h]; norm_num
  rw [sq_norm_eq_re_sq_add_im_sq] at h2
  simp at h2
  apply Complex.ext <;> simp <;> nlinarith

@[simp] theorem conjFractionalLinear_neg_three : conjFractionalLinear (-3) = -3 := by
  rw [conjFractionalLinear, map_neg, map_ofNat]; norm_num

@[simp] theorem conjFractionalLinear_zero : conjFractionalLinear 0 = 3 := by
  rw [conjFractionalLinear]; simp

@[simp] theorem conjFractionalLinear_three : conjFractionalLinear 3 = 0 := by
  rw [conjFractionalLinear, map_ofNat]; norm_num

theorem mem_pantsTube_of_norm_le_nine {w : ℂ} (ϑ : Circle) {ε : ℝ} (hw1 : w ≠ 1) (hw2 : w ≠ -1) (hn : ‖w‖ ≤ 9)
    (hε0 : 0 < ε) (hε : ε < 1 / 10) : (w, ϑ, ε) ∈ pantsTube verticalTubeRadius := by
  refine ⟨hw1, hw2, hε0, ?_⟩
  show ε < 1 / (‖w‖ + 1)
  calc ε < 1 / 10 := hε
    _ ≤ 1 / (‖w‖ + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)

theorem norm_le_four_of_mem_midFaceBaseRegion {w : ℂ} (h : w ∈ midFaceBaseRegion) : ‖w‖ ≤ 4 := h.1

theorem ne_one_of_mem_midFaceBaseRegion {w : ℂ} (h : w ∈ midFaceBaseRegion) : w ≠ 1 := by
  rintro rfl; have := h.2.1; norm_num at this

theorem ne_neg_one_of_mem_midFaceBaseRegion {w : ℂ} (h : w ∈ midFaceBaseRegion) : w ≠ -1 := by
  rintro rfl; have := h.2.2; norm_num at this

theorem ne_neg_one_of_norm_add_one_eq_two {w : ℂ} (h : ‖w + 1‖ = 2) : w ≠ -1 :=
  ne_neg_one_of_norm_add_one_pos (by rw [h]; norm_num)

theorem norm_le_three_of_norm_add_one_eq_two {w : ℂ} (h : ‖w + 1‖ = 2) : ‖w‖ ≤ 3 := by
  have := norm_sub_le (w + 1) 1
  simp at this; linarith

theorem re_lt_one_of_norm_add_one_eq_two {w : ℂ} (h : ‖w + 1‖ = 2) (h1 : w ≠ 1) : w.re < 1 := by
  have h2 : ‖w + 1‖ ^ 2 = 4 := by rw [h]; norm_num
  rw [sq_norm_eq_re_sq_add_im_sq] at h2; simp at h2
  by_contra hc
  have hc' : 1 ≤ w.re := not_lt.mp hc
  apply h1
  have him : w.im = 0 := by nlinarith
  have hre : w.re = 1 := by nlinarith
  exact Complex.ext (by simpa using hre) (by simpa using him)

theorem mem_pantsTube_and_conjFractionalLinear_mem {w : ℂ} (hw : w ∈ midFaceBaseRegion ∨ (‖w + 1‖ = 2 ∧ w ≠ 1)) (ϑ ϑ' : Circle) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 10) :
    (w, ϑ, ε) ∈ pantsTube verticalTubeRadius ∧ (conjFractionalLinear w, ϑ', ε) ∈ pantsTube verticalTubeRadius := by
  rcases hw with hw | ⟨hw, h1⟩
  · refine ⟨mem_pantsTube_of_norm_le_nine ϑ (ne_one_of_mem_midFaceBaseRegion hw) (ne_neg_one_of_mem_midFaceBaseRegion hw) (by linarith [norm_le_four_of_mem_midFaceBaseRegion hw]) hε0 hε,
      mem_pantsTube_of_norm_le_nine ϑ' (conjFractionalLinear_ne_one (ne_one_of_mem_midFaceBaseRegion hw)) (conjFractionalLinear_ne_neg_one w) (norm_conjFractionalLinear_le_nine hw.2.2) hε0 hε⟩
  · rw [conjFractionalLinear_eq_self_of_norm_add_one_eq_two hw]
    have ha := mem_pantsTube_of_norm_le_nine ϑ h1 (ne_neg_one_of_norm_add_one_eq_two hw) (by linarith [norm_le_three_of_norm_add_one_eq_two hw]) hε0 hε
    have hb := mem_pantsTube_of_norm_le_nine ϑ' h1 (ne_neg_one_of_norm_add_one_eq_two hw) (by linarith [norm_le_three_of_norm_add_one_eq_two hw]) hε0 hε
    exact ⟨ha, hb⟩

theorem mem_midFaceBaseRegion_of_sq_bounds {w : ℂ} (h1 : w.re ^ 2 + w.im ^ 2 ≤ 16) (h2 : 1 / 4 ≤ (w.re - 1) ^ 2 + w.im ^ 2)
    (h3 : 1 / 4 ≤ (w.re + 1) ^ 2 + w.im ^ 2) : w ∈ midFaceBaseRegion := by
  have e1 := sq_norm_eq_re_sq_add_im_sq w
  have e2 := sq_norm_eq_re_sq_add_im_sq (w - 1)
  have e3 := sq_norm_eq_re_sq_add_im_sq (w + 1)
  simp at e2 e3
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [norm_nonneg w]
  · nlinarith [norm_nonneg (w - 1)]
  · nlinarith [norm_nonneg (w + 1)]

end FoldJumpHolonomy
end FourManifoldQuotient
