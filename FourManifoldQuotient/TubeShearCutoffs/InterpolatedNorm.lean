import FourManifoldQuotient.TubeShearCutoffs.CutoffNearOne

open Set Complex Filter
open scoped ContDiff Topology

noncomputable section
namespace FourManifoldQuotient
namespace CutoffNearOne

lemma norm_localCoordAtOne_mul_norm_add_one_eq (w : ℂ) (h : ‖w - 1‖ < 1) :
    w + 1 ≠ 0 ∧ ‖localCoordAtOne w‖ * ‖w + 1‖ = 2 * ‖w - 1‖ ∧ 2 - ‖w - 1‖ ≤ ‖w + 1‖ ∧ ‖w + 1‖ ≤ 2 + ‖w - 1‖ := by
  have e : w + 1 = 2 + (w - 1) := by ring
  have h1 : 2 - ‖w - 1‖ ≤ ‖w + 1‖ := by
    rw [e]; have := norm_sub_le (2 + (w - 1)) (w - 1)
    rw [add_sub_cancel_right] at this; norm_num at this; linarith
  have h2 : ‖w + 1‖ ≤ 2 + ‖w - 1‖ := by
    rw [e]; have := norm_add_le (2 : ℂ) (w - 1); simp at this; linarith
  have hne : w + 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1; linarith
  refine ⟨hne, ?_, h1, h2⟩
  rw [localCoordAtOne, norm_div, norm_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)]
  simp

lemma interpolatedNorm_eventuallyEq_cutoffRadius (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (h : 3 / 2 * k.cutoffRadius < ‖w - 1‖) :
    k.interpolatedNorm =ᶠ[𝓝 w] fun _ => k.cutoffRadius := by
  have : ∀ᶠ v in 𝓝 w, 3 / 2 * k.cutoffRadius < ‖v - 1‖ :=
    ((continuous_id.sub continuous_const).norm.tendsto w).eventually_const_lt h
  filter_upwards [this] with v hv
  simp [Parameters.interpolatedNorm, cutoffNearOne_eq_zero_of_le_norm_sub_one k v hc hv.le]

lemma contDiffAt_localCoordAtOne (w : ℂ) (h : w + 1 ≠ 0) : ContDiffAt ℝ ∞ localCoordAtOne w := by
  have : ContDiffAt ℂ ∞ localCoordAtOne w := by
    unfold localCoordAtOne
    exact (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div
      (contDiffAt_id.add contDiffAt_const) h
  exact this.restrict_scalars ℝ

lemma continuous_interpolatedNorm (k : Parameters) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) : Continuous k.interpolatedNorm := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : ‖w - 1‖ < 1
  · have hne := (norm_localCoordAtOne_mul_norm_add_one_eq w hw).1
    have hX : ContinuousAt localCoordAtOne w := (contDiffAt_localCoordAtOne w hne).continuousAt
    have hχ : Continuous k.cutoffNearOne := (contDiff_cutoffNearOne k).continuous
    unfold Parameters.interpolatedNorm
    exact (hχ.continuousAt.mul hX.norm).add ((continuousAt_const.sub hχ.continuousAt).mul continuousAt_const)
  · exact (continuousAt_const (y := k.cutoffRadius)).congr (interpolatedNorm_eventuallyEq_cutoffRadius k w hc (by linarith)).symm

lemma contDiffAt_interpolatedNorm (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) (hw1 : w ≠ 1) :
    ContDiffAt ℝ ∞ k.interpolatedNorm w := by
  by_cases hw : ‖w - 1‖ < 1
  · obtain ⟨hne, hm, -, -⟩ := norm_localCoordAtOne_mul_norm_add_one_eq w hw
    have hX0 : localCoordAtOne w ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_mul] at hm
      have : ‖w - 1‖ = 0 := by linarith
      exact hw1 (sub_eq_zero.1 (norm_eq_zero.1 this))
    have hχ := (contDiff_cutoffNearOne k).contDiffAt (x := w)
    unfold Parameters.interpolatedNorm
    exact (hχ.mul ((contDiffAt_localCoordAtOne w hne).norm ℝ hX0)).add ((contDiffAt_const.sub hχ).mul contDiffAt_const)
  · exact contDiffAt_const.congr_of_eventuallyEq (interpolatedNorm_eventuallyEq_cutoffRadius k w hc (by linarith))

lemma interpolatedNorm_pos (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) (hw1 : w ≠ 1) : 0 < k.interpolatedNorm w := by
  obtain ⟨h0, h1⟩ := cutoffNearOne_mem_Icc k w
  unfold Parameters.interpolatedNorm
  rcases eq_or_ne (k.cutoffNearOne w) 0 with hχ | hχ
  · rw [hχ]; simp; exact hc
  · have hd := norm_sub_one_lt_of_cutoffNearOne_ne_zero k w hc hχ
    obtain ⟨-, hm, hl, -⟩ := norm_localCoordAtOne_mul_norm_add_one_eq w (by linarith)
    have hd0 : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1)
    have hX : 0 < ‖localCoordAtOne w‖ := by
      by_contra hX
      have : ‖localCoordAtOne w‖ = 0 := le_antisymm (not_lt.1 hX) (norm_nonneg _)
      rw [this, zero_mul] at hm; linarith
    have hχp : 0 < k.cutoffNearOne w := lt_of_le_of_ne h0 (Ne.symm hχ)
    have := mul_pos hχp hX
    have : 0 ≤ (1 - k.cutoffNearOne w) * k.cutoffRadius := mul_nonneg (by linarith) hc.le
    linarith

lemma interpolatedNorm_le (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) :
    k.interpolatedNorm w ≤ 2 * k.cutoffRadius ∧ k.interpolatedNorm w ≤ 2 * ‖w - 1‖ := by
  obtain ⟨h0, h1⟩ := cutoffNearOne_mem_Icc k w
  unfold Parameters.interpolatedNorm
  rcases eq_or_ne (k.cutoffNearOne w) 0 with hχ | hχ
  · have := cutoffRadius_lt_norm_sub_one_of_cutoffNearOne_ne_one k w hc (by rw [hχ]; norm_num)
    rw [hχ]; constructor <;> simp <;> linarith
  · have hd := norm_sub_one_lt_of_cutoffNearOne_ne_zero k w hc hχ
    obtain ⟨-, hm, hl, -⟩ := norm_localCoordAtOne_mul_norm_add_one_eq w (by linarith)
    set d := ‖w - 1‖
    set X := ‖localCoordAtOne w‖
    set e := ‖w + 1‖
    have hX0 : 0 ≤ X := norm_nonneg _
    have hd0 : 0 ≤ d := norm_nonneg _
    have hXd : X ≤ 2 * d := by nlinarith
    have hXc : X ≤ 2 * k.cutoffRadius := by nlinarith
    have hc2 : (1 - k.cutoffNearOne w) * k.cutoffRadius ≤ (1 - k.cutoffNearOne w) * (2 * d) := by
      rcases eq_or_ne (k.cutoffNearOne w) 1 with h | h
      · rw [h]; simp
      · have := cutoffRadius_lt_norm_sub_one_of_cutoffNearOne_ne_one k w hc h
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a1 := mul_le_mul_of_nonneg_left hXd h0
    have a2 := mul_le_mul_of_nonneg_left hXc h0
    have a3 : (1 - k.cutoffNearOne w) * k.cutoffRadius ≤ (1 - k.cutoffNearOne w) * (2 * k.cutoffRadius) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    constructor <;> nlinarith

lemma cutoffRadius_div_two_le_interpolatedNorm (k : Parameters) (w : ℂ) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) (h : k.cutoffRadius ≤ ‖w - 1‖) :
    k.cutoffRadius / 2 ≤ k.interpolatedNorm w := by
  obtain ⟨h0, h1⟩ := cutoffNearOne_mem_Icc k w
  unfold Parameters.interpolatedNorm
  rcases eq_or_ne (k.cutoffNearOne w) 0 with hχ | hχ
  · rw [hχ]; simp; linarith
  · have hd := norm_sub_one_lt_of_cutoffNearOne_ne_zero k w hc hχ
    obtain ⟨-, hm, -, hu⟩ := norm_localCoordAtOne_mul_norm_add_one_eq w (by linarith)
    set d := ‖w - 1‖
    set X := ‖localCoordAtOne w‖
    set e := ‖w + 1‖
    have hX0 : 0 ≤ X := norm_nonneg _
    have hXc : k.cutoffRadius / 2 ≤ X := by nlinarith
    have a1 := mul_le_mul_of_nonneg_left hXc h0
    have a2 : (1 - k.cutoffNearOne w) * (k.cutoffRadius / 2) ≤ (1 - k.cutoffNearOne w) * k.cutoffRadius :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

end CutoffNearOne
end FourManifoldQuotient
