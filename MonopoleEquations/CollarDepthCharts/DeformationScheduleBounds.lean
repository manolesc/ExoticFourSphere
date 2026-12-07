import MonopoleEquations.CollarDepthCharts.DeformationScheduleSmoothness
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DeformationSchedule
open MonopoleEquations.BubbleGluing

variable (a : DeformationData)

lemma foldValue_mem_Icc (h : a.intermediateDeformationTime ∈ Icc a.deformationTime (a.deformationTime + 1)) (s : ℝ) : a.foldValue s ∈ Icc a.deformationTime (a.deformationTime + 1) := by
  rw [foldValue_eq]
  have h1 := mul_nonneg (sub_nonneg.2 h.1) (staggeredStep_nonneg 2 s)
  have h2 := mul_le_of_le_one_right (sub_nonneg.2 h.1) (staggeredStep_le_one 2 s)
  have h0 : 0 ≤ a.deformationTime + 1 - a.intermediateDeformationTime := by linarith [h.2]
  have h3 := mul_nonneg h0 (staggeredStep_nonneg 5 s)
  have h4 := mul_le_of_le_one_right h0 (staggeredStep_le_one 5 s)
  constructor <;> linarith

lemma deformationSchedule_nonneg (hd : 0 ≤ a.deformationTime) (h : a.intermediateDeformationTime ∈ Icc a.deformationTime (a.deformationTime + 1)) (s : ℝ) : 0 ≤ a.deformationSchedule s := by
  unfold DeformationData.deformationSchedule
  have h1 := mul_nonneg hd (staggeredStep_nonneg 1 s)
  have h2 := mul_nonneg (sub_nonneg.2 h.1) (staggeredStep_nonneg 2 s)
  have h3 := mul_nonneg (show 0 ≤ a.deformationTime + 1 - a.intermediateDeformationTime by linarith [h.2]) (staggeredStep_nonneg 5 s)
  linarith

lemma deformationSchedule_zero : a.deformationSchedule 0 = 0 := by
  unfold DeformationData.deformationSchedule
  rw [staggeredStep_eq_zero_of_le (by norm_num), staggeredStep_eq_zero_of_le (by norm_num), staggeredStep_eq_zero_of_le (by norm_num)]; ring

lemma schedule_mem_Icc (hd : 0 ≤ a.deformationTime) (h : a.intermediateDeformationTime ∈ Icc a.deformationTime (a.deformationTime + 1)) (s t : ℝ) : a.schedule s t ∈ Icc 0 (a.deformationTime + 1) := by
  have e1 : 0 ≤ 1 - staggeredStep 1 s := by linarith [staggeredStep_le_one 1 s]
  have hs := deformationSchedule_nonneg a hd h s
  have p1 := mul_nonneg hs (smoothStep_nonneg (t / a.depth ^ (1 / 5 : ℝ) - 1))
  have p2 := mul_nonneg (mul_nonneg hd e1) (smoothStep_nonneg (2 * Real.log (t / a.depth ^ 3) / Real.log a.depth))
  have q1 := mul_le_of_le_one_right hs (smoothStep_le_one (t / a.depth ^ (1 / 5 : ℝ) - 1))
  have q2 := mul_le_of_le_one_right (mul_nonneg hd e1) (smoothStep_le_one (2 * Real.log (t / a.depth ^ 3) / Real.log a.depth))
  have := (foldValue_mem_Icc a h s).2
  unfold DeformationData.foldValue at this
  unfold DeformationData.schedule DeformationData.lowerScaleCutoff DeformationData.upperScaleCutoff
  constructor <;> linarith

lemma lowerScaleCutoff_eq_zero_of_le (hL : 0 < a.depth) {t : ℝ} (ht : t ≤ a.depth ^ (1 / 5 : ℝ)) : a.lowerScaleCutoff t = 0 := by
  unfold DeformationData.lowerScaleCutoff; apply smoothStep_eq_zero_of_nonpos
  have := div_le_one_of_le₀ ht (Real.rpow_nonneg hL.le _)
  linarith

lemma lowerScaleCutoff_eq_one_of_le (hL : 0 < a.depth) {t : ℝ} (ht : 2 * a.depth ^ (1 / 5 : ℝ) ≤ t) : a.lowerScaleCutoff t = 1 := by
  unfold DeformationData.lowerScaleCutoff; apply smoothStep_eq_one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
  linarith

lemma upperScaleCutoff_eq_one_of_le (hL : 1 < a.depth) {t : ℝ} (ht : a.depth ^ (7 / 2 : ℝ) ≤ t) : a.upperScaleCutoff t = 1 := by
  unfold DeformationData.upperScaleCutoff; apply smoothStep_eq_one_of_one_le
  have hL0 : 0 < a.depth := by linarith
  have hlog : 0 < Real.log a.depth := Real.log_pos hL
  have e : a.depth ^ (7 / 2 : ℝ) = a.depth ^ 3 * a.depth ^ (1 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num, Real.rpow_add hL0,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : a.depth ^ (1 / 2 : ℝ) ≤ t / a.depth ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    rw [e] at ht
    linarith [mul_comm (a.depth ^ (1 / 2 : ℝ)) (a.depth ^ 3)]
  have h2 : Real.log (a.depth ^ (1 / 2 : ℝ)) ≤ Real.log (t / a.depth ^ 3) :=
    Real.log_le_log (Real.rpow_pos_of_pos hL0 _) h1
  rw [Real.log_rpow hL0] at h2
  rw [le_div_iff₀ hlog]
  linarith

lemma two_mul_depth_rpow_le_depth_rpow (hL : 2 ≤ a.depth) : 2 * a.depth ^ (1 / 5 : ℝ) ≤ a.depth ^ (7 / 2 : ℝ) := by
  have hL0 : 0 < a.depth := by linarith
  have e : a.depth ^ (7 / 2 : ℝ) = a.depth ^ (1 / 5 : ℝ) * a.depth ^ (33 / 10 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have h1 : a.depth ^ (1 : ℝ) ≤ a.depth ^ (33 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_one] at h1
  rw [e]
  have h2 := Real.rpow_pos_of_pos hL0 (1 / 5 : ℝ)
  nlinarith

end MonopoleEquations.DeformationSchedule
