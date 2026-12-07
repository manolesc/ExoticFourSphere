import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.LiftedChartDomain
open MonopoleEquations.BubbleGluing

theorem exp_one_div_ten_pow_six_le : Real.exp (1 / 10 ^ 6) ≤ 1 + 2 / 10 ^ 6 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 10 ^ 6) (by norm_num) (by norm_num)
  refine h.le.trans ?_
  norm_num

theorem le_exp_mul_of_abs_log_sub_log_le {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |Real.log x - Real.log y| ≤ d) :
    x ≤ Real.exp d * y ∧ y ≤ Real.exp d * x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have : Real.log x ≤ Real.log (Real.exp d * y) := by
      rw [Real.log_mul (Real.exp_pos d).ne' hy.ne', Real.log_exp]; linarith
    exact (Real.log_le_log_iff hx (by positivity)).1 this
  · have : Real.log y ≤ Real.log (Real.exp d * x) := by
      rw [Real.log_mul (Real.exp_pos d).ne' hx.ne', Real.log_exp]; linarith
    exact (Real.log_le_log_iff hy (by positivity)).1 this

theorem le_one_add_mul_of_abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |Real.log x - Real.log y| ≤ 1 / 10 ^ 6) :
    x ≤ (1 + 2 / 10 ^ 6) * y ∧ y ≤ (1 + 2 / 10 ^ 6) * x := by
  obtain ⟨h1, h2⟩ := le_exp_mul_of_abs_log_sub_log_le hx hy h
  exact ⟨h1.trans (by gcongr; exact exp_one_div_ten_pow_six_le), h2.trans (by gcongr; exact exp_one_div_ten_pow_six_le)⟩

theorem arctanSinh_strictMono : StrictMono TubeModelGeometry.arctanSinh := Real.arctan_strictMono.comp Real.sinh_strictMono
theorem arctanSinh_neg (x : ℝ) : TubeModelGeometry.arctanSinh (-x) = -TubeModelGeometry.arctanSinh x := by simp [TubeModelGeometry.arctanSinh]
theorem continuous_arctanSinh : Continuous TubeModelGeometry.arctanSinh := Real.continuous_arctan.comp Real.continuous_sinh

theorem abs_arctanSinh_le {x B : ℝ} (h : |x| ≤ B) : |TubeModelGeometry.arctanSinh x| ≤ TubeModelGeometry.arctanSinh B := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine abs_le.2 ⟨?_, arctanSinh_strictMono.monotone h2⟩
  rw [← arctanSinh_neg]; exact arctanSinh_strictMono.monotone h1

theorem abs_le_of_abs_arctanSinh_le {x B : ℝ} (h : |TubeModelGeometry.arctanSinh x| ≤ TubeModelGeometry.arctanSinh B) : |x| ≤ B := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [← arctanSinh_neg] at h1
  exact abs_le.2 ⟨arctanSinh_strictMono.le_iff_le.1 h1, arctanSinh_strictMono.le_iff_le.1 h2⟩

theorem arctanSinh_arsinhTanHalf {l t : ℝ} (h : |l * t / 2| < π / 2) : TubeModelGeometry.arctanSinh (BubblingData.arsinhTanHalf l t) = l * t / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  simp only [TubeModelGeometry.arctanSinh, BubblingData.arsinhTanHalf, Real.sinh_arsinh]
  exact Real.arctan_tan h1 h2

theorem eq_two_mul_arctanSinh_arsinhTanHalf_div {l W t : ℝ} (hl : 0 < l) (hW : W ≤ π / l) (h : |t| < W) :
    t = 2 * TubeModelGeometry.arctanSinh (BubblingData.arsinhTanHalf l t) / l := by
  have : |l * t / 2| < π / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : l * |t| < l * (π / l) := by gcongr; exact h.trans_le hW
    rw [mul_div_cancel₀ _ hl.ne'] at this
    linarith
  rw [arctanSinh_arsinhTanHalf this]; field_simp

theorem lt_arctanSinh_invTubeRadius_div_two : 1 / 10 ^ 4 < TubeModelGeometry.arctanSinh (TubeModelGeometry.invTubeRadius / 2) := by
  have hc : (1 / 2 : ℝ) ≤ Real.cos (1 / 10 ^ 4) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 1 / 10 ^ 4)
    refine le_trans ?_ this; norm_num
  have hs : Real.sin (1 / 10 ^ 4) ≤ 1 / 10 ^ 4 := Real.sin_le (by norm_num)
  have ht : Real.tan (1 / 10 ^ 4) < Real.sinh (TubeModelGeometry.invTubeRadius / 2) := by
    have h1 : TubeModelGeometry.invTubeRadius / 2 ≤ Real.sinh (TubeModelGeometry.invTubeRadius / 2) := Real.self_le_sinh_iff.2 (by norm_num [TubeModelGeometry.invTubeRadius])
    have h2 : Real.tan (1 / 10 ^ 4) ≤ 2 / 10 ^ 4 := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : (2 / 10 ^ 4 : ℝ) < TubeModelGeometry.invTubeRadius / 2 := by norm_num [TubeModelGeometry.invTubeRadius]
    linarith
  have hp := Real.pi_gt_three
  have := Real.arctan_strictMono ht
  rwa [Real.arctan_tan (by linarith) (by linarith)] at this

theorem neg_log_tan_le_of_neg_log_tan_le {w₀ w₁ : ℝ} (h0 : 0 < w₀) (h0' : w₀ ≤ π / 4) (h1 : 0 < w₁) (h1' : w₁ ≤ 4 / 5)
    (h01 : w₁ ≤ 101 / 100 * w₀) (h : -Real.log (Real.tan w₁) ≤ 3) :
    -Real.log (Real.tan w₀) ≤ 39 / 10 := by
  have hp := Real.pi_gt_three
  have hp' := Real.pi_pos
  have ht1 : 0 < Real.tan w₁ := Real.tan_pos_of_pos_of_lt_pi_div_two h1 (by linarith)
  have he : Real.exp (-3) ≤ Real.tan w₁ := (Real.le_log_iff_exp_le ht1).1 (by linarith)
  have hc : (17 / 25 : ℝ) ≤ Real.cos w₁ := by
    have := Real.one_sub_sq_div_two_le_cos (x := w₁)
    nlinarith
  have hs : Real.sin w₁ ≤ w₁ := Real.sin_le h1.le
  have hw1 : 17 / 25 * Real.exp (-3) ≤ w₁ := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (by linarith)] at he
    have := Real.exp_pos (-3)
    nlinarith
  have ht0 : w₀ < Real.tan w₀ := Real.lt_tan h0 (by linarith)
  have he9 : Real.exp (-(39 / 10)) ≤ 10 / 19 * Real.exp (-3) := by
    have h2 : Real.exp (-(39 / 10)) = Real.exp (-3) * Real.exp (-(9 / 10)) := by
      rw [← Real.exp_add]; norm_num
    have h3 : Real.exp (-(9 / 10)) ≤ 10 / 19 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (9 / 10 : ℝ)
      linarith
    rw [h2]; have := Real.exp_pos (-3); nlinarith
  have hfin : Real.exp (-(39 / 10)) ≤ Real.tan w₀ := by
    have := Real.exp_pos (-3); nlinarith
  have := (Real.le_log_iff_exp_le (h0.trans ht0)).2 hfin
  linarith

end MonopoleEquations.LiftedChartDomain
