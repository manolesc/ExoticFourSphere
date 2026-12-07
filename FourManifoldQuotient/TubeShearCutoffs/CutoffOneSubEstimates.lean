import FourManifoldQuotient.TubeShearCutoffs.CutoffNearOne

open Set Complex Filter
open scoped ContDiff Topology

noncomputable section
namespace FourManifoldQuotient
namespace CutoffNearOne

lemma cutoffOneSub_eq (w : ℂ) : cutoffOneSub w =
    ((1 - smoothCutoff (16 / ‖w‖ ^ 2) : ℝ) : ℂ) - ((1 - smoothCutoff (16 * ‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  simp only [cutoffOneSub, Complex.normSq_eq_norm_sq]

lemma contDiffAt_ofReal_comp {f : ℂ → ℝ} {w : ℂ} (hf : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (fun v => (f v : ℂ)) w :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp w hf

lemma contDiffAt_cutoffOneSub (w : ℂ) (hw : w ≠ 0) : ContDiffAt ℝ ∞ cutoffOneSub w := by
  have e : cutoffOneSub = fun v => ((1 - smoothCutoff (16 / ‖v‖ ^ 2) : ℝ) : ℂ) - ((1 - smoothCutoff (16 * ‖v‖ ^ 2) : ℝ) : ℂ) * v :=
    funext cutoffOneSub_eq
  rw [e]
  have hn : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hs : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖ ^ 2) w := (contDiff_norm_sq ℝ).contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun v : ℂ => 1 - smoothCutoff (16 / ‖v‖ ^ 2)) w :=
    contDiffAt_const.sub (contDiff_smoothCutoff.contDiffAt.comp w (contDiffAt_const.div hs hn))
  have hb : ContDiffAt ℝ ∞ (fun v : ℂ => 1 - smoothCutoff (16 * ‖v‖ ^ 2)) w :=
    contDiffAt_const.sub (contDiff_smoothCutoff.contDiffAt.comp w (contDiffAt_const.mul hs))
  exact (contDiffAt_ofReal_comp ha).sub ((contDiffAt_ofReal_comp hb).mul contDiffAt_id)

lemma cutoffOneSub_eq_one_of_norm_le (w : ℂ) (hw : w ≠ 0) (h : ‖w‖ ≤ 1 / 4) : cutoffOneSub w = 1 := by
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : 2 ≤ 16 / ‖w‖ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : 16 * ‖w‖ ^ 2 ≤ 1 := by nlinarith
  rw [cutoffOneSub_eq, smoothCutoff_eq_zero_of_two_le _ h1, smoothCutoff_eq_one_of_le_one _ h2]; simp

lemma cutoffOneSub_eq_neg_of_le_norm (w : ℂ) (h : 4 ≤ ‖w‖) : cutoffOneSub w = -w := by
  have h1 : 16 / ‖w‖ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h2 : 2 ≤ 16 * ‖w‖ ^ 2 := by nlinarith
  rw [cutoffOneSub_eq, smoothCutoff_eq_one_of_le_one _ h1, smoothCutoff_eq_zero_of_two_le _ h2]; simp

lemma cutoffOneSub_eq_one_sub (w : ℂ) (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) : cutoffOneSub w = 1 - w := by
  have a1 : 2 ≤ 16 / ‖w‖ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have a2 : 2 ≤ 16 * ‖w‖ ^ 2 := by nlinarith
  rw [cutoffOneSub_eq, smoothCutoff_eq_zero_of_two_le _ a1, smoothCutoff_eq_zero_of_two_le _ a2]; simp

lemma exists_cutoffOneSub_eq_one_sub_mul (w : ℂ) (hw : w ≠ 0) (h : ‖w‖ ≤ 1 / 2) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ cutoffOneSub w = 1 - (b : ℂ) * w := by
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : 2 ≤ 16 / ‖w‖ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨c0, c1⟩ := smoothCutoff_mem_Icc (16 * ‖w‖ ^ 2)
  refine ⟨1 - smoothCutoff (16 * ‖w‖ ^ 2), by linarith, by linarith, ?_⟩
  rw [cutoffOneSub_eq, smoothCutoff_eq_zero_of_two_le _ h1]; simp

lemma exists_cutoffOneSub_eq_sub (w : ℂ) (h : 2 ≤ ‖w‖) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ cutoffOneSub w = (a : ℂ) - w := by
  have h2 : 2 ≤ 16 * ‖w‖ ^ 2 := by nlinarith
  obtain ⟨c0, c1⟩ := smoothCutoff_mem_Icc (16 / ‖w‖ ^ 2)
  refine ⟨1 - smoothCutoff (16 / ‖w‖ ^ 2), by linarith, by linarith, ?_⟩
  rw [cutoffOneSub_eq, smoothCutoff_eq_zero_of_two_le _ h2]; simp

lemma norm_ofReal_mul_le (b : ℝ) (w : ℂ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : ‖(b : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg w]

lemma one_sub_norm_le_norm_cutoffOneSub (w : ℂ) (hw : w ≠ 0) (h : ‖w‖ ≤ 1 / 2) : 1 - ‖w‖ ≤ ‖cutoffOneSub w‖ := by
  obtain ⟨b, h0, h1, e⟩ := exists_cutoffOneSub_eq_one_sub_mul w hw h
  rw [e]
  have := norm_sub_norm_le (1 : ℂ) ((b : ℂ) * w)
  have := norm_ofReal_mul_le b w h0 h1
  simp at *; linarith

lemma norm_sub_one_le_norm_cutoffOneSub (w : ℂ) (h : 2 ≤ ‖w‖) : ‖w‖ - 1 ≤ ‖cutoffOneSub w‖ := by
  obtain ⟨a, h0, h1, e⟩ := exists_cutoffOneSub_eq_sub w h
  rw [e, norm_sub_rev]
  have := norm_sub_norm_le w (a : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg h0] at this
  linarith

lemma cutoffOneSub_ne_zero (w : ℂ) (hw : w ≠ 0) (hw1 : w ≠ 1) : cutoffOneSub w ≠ 0 := by
  rcases le_or_gt ‖w‖ (1 / 2) with h | h
  · intro h0; have := one_sub_norm_le_norm_cutoffOneSub w hw h; rw [h0, norm_zero] at this; linarith
  rcases le_or_gt 2 ‖w‖ with h' | h'
  · intro h0; have := norm_sub_one_le_norm_cutoffOneSub w h'; rw [h0, norm_zero] at this; linarith
  rw [cutoffOneSub_eq_one_sub w h.le h'.le]
  exact sub_ne_zero.2 (Ne.symm hw1)

lemma norm_le_four_mul_norm_cutoffOneSub (w : ℂ) (hw : w ≠ 0) (h1 : 1 / 2 ≤ ‖w - 1‖) :
    ‖w‖ ≤ 4 * ‖cutoffOneSub w‖ ∧ ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  constructor
  · rcases le_or_gt ‖w‖ (1 / 2) with h | h
    · have := one_sub_norm_le_norm_cutoffOneSub w hw h; linarith
    rcases le_or_gt 2 ‖w‖ with h' | h'
    · have := norm_sub_one_le_norm_cutoffOneSub w h'; linarith
    rw [cutoffOneSub_eq_one_sub w h.le h'.le, norm_sub_rev]; linarith
  · rw [cutoffOneSub_eq]
    obtain ⟨a0, a1⟩ := smoothCutoff_mem_Icc (16 / ‖w‖ ^ 2)
    obtain ⟨b0, b1⟩ := smoothCutoff_mem_Icc (16 * ‖w‖ ^ 2)
    refine (norm_sub_le _ _).trans ?_
    have := norm_ofReal_mul_le (1 - smoothCutoff (16 * ‖w‖ ^ 2)) w (by linarith) (by linarith)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

end CutoffNearOne
end FourManifoldQuotient
