import MonopoleEquations.ChartVolumeGradientBounds.ArctanSinhEstimates
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.LiftedChartDomain
open MonopoleEquations.BubbleGluing

theorem abs_lt_and_abs_arsinhTanHalf_le_of_abs_deriv_le {F n : ℝ → ℝ} {l W : ℝ} (hl : 0 < l) (hW : 2 * TubeModelGeometry.arctanSinh 12 / l ≤ W) (hW' : W ≤ π / l)
    (hF : ContinuousOn F (Icc 0 1)) (hn : ∀ t, n t = BubblingData.arsinhTanHalf l (F t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, |F t| < W → ∃ d, HasDerivAt n d t ∧ |d| ≤ 1 / 10 ^ 6)
    (h0 : |F 0| < W) (h0' : |n 0| ≤ 3) : |F 1| < W ∧ |n 1| ≤ 3 + 1 / 10 ^ 6 := by
  set s : Set ℝ := {t | |F t| ≤ 2 * TubeModelGeometry.arctanSinh (3 + t / 10 ^ 6) / l} with hs
  have key : ∀ t ∈ s, t ≤ 1 → |F t| < W ∧ |n t| ≤ 3 + t / 10 ^ 6 := by
    intro t ht ht1
    have h1 : |F t| < W := by
      refine lt_of_le_of_lt ht (lt_of_lt_of_le ?_ hW)
      have : TubeModelGeometry.arctanSinh (3 + t / 10 ^ 6) < TubeModelGeometry.arctanSinh 12 := arctanSinh_strictMono (by linarith)
      gcongr
    refine ⟨h1, abs_le_of_abs_arctanSinh_le ?_⟩
    have h2 := eq_two_mul_arctanSinh_arsinhTanHalf_div hl hW' h1
    rw [← hn] at h2
    have h3 : |F t| = 2 * |TubeModelGeometry.arctanSinh (n t)| / l := by
      conv_lhs => rw [h2]
      rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht' : |F t| ≤ 2 * TubeModelGeometry.arctanSinh (3 + t / 10 ^ 6) / l := ht
    rw [h3, div_le_div_iff_of_pos_right hl] at ht'
    linarith
  have back : ∀ t, |F t| < W → |n t| ≤ 3 + t / 10 ^ 6 → t ∈ s := by
    intro t h1 h2
    have h3 := eq_two_mul_arctanSinh_arsinhTanHalf_div hl hW' h1
    rw [← hn] at h3
    show |F t| ≤ 2 * TubeModelGeometry.arctanSinh (3 + t / 10 ^ 6) / l
    conv_lhs => rw [h3]
    rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_arctanSinh_le h2
    gcongr
  have hcl : IsClosed (s ∩ Icc 0 1) := by
    have : s ∩ Icc 0 1 = {t ∈ Icc (0 : ℝ) 1 | |F t| ≤ 2 * TubeModelGeometry.arctanSinh (3 + t / 10 ^ 6) / l} := by
      ext t; simp only [hs, mem_inter_iff, mem_setOf_eq]; tauto
    rw [this]
    refine isClosed_Icc.isClosed_le hF.abs (Continuous.continuousOn ?_)
    have := continuous_arctanSinh
    fun_prop
  have h1s : (1 : ℝ) ∈ s := by
    refine hcl.mem_of_ge_of_forall_exists_gt (back 0 h0 (by simpa using h0')) zero_le_one ?_
    rintro t ⟨hts, ht0, ht1⟩
    obtain ⟨hin, hnt⟩ := key t hts ht1.le
    have hcw : ContinuousWithinAt F (Icc 0 1) t := hF t ⟨ht0, ht1.le⟩
    have hev : ∀ᶠ r in 𝓝[Icc 0 1] t, |F r| < W :=
      hcw.abs.eventually (Iio_mem_nhds hin)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set u : ℝ := min (t + δ / 2) 1 with hu
    have htu : t < u := lt_min (by linarith) ht1
    have hu1 : u ≤ 1 := min_le_right _ _
    have hstrip : ∀ r ∈ Icc t u, |F r| < W := by
      intro r hr
      refine hball ⟨?_, ⟨ht0.trans hr.1, hr.2.trans hu1⟩⟩
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
      have : u ≤ t + δ / 2 := min_le_left _ _
      linarith [hr.2]
    choose! d hd1 hd2 using hd
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := n) (f' := d) (a := t) (b := u)
      (C := 1 / 10 ^ 6)
      (fun r hr => (hd1 r ⟨ht0.trans hr.1, hr.2.trans hu1⟩ (hstrip r hr)).hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs]
        exact hd2 r ⟨ht0.trans hr.1, hr.2.le.trans hu1⟩ (hstrip r ⟨hr.1, hr.2.le⟩))
      u ⟨htu.le, le_rfl⟩
    rw [Real.norm_eq_abs] at hmv
    refine ⟨u, back u (hstrip u ⟨htu.le, le_rfl⟩) ?_, htu, hu1⟩
    have : |n u| ≤ |n u - n t| + |n t| := by
      have := abs_add_le (n u - n t) (n t); simpa using this
    linarith
  have := key 1 h1s le_rfl
  simpa using this

end MonopoleEquations.LiftedChartDomain
