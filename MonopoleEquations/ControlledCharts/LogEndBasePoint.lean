import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogEndCoordinateBounds
open MonopoleEquations.BubbleGluing

def logEndBasePoint (D : TubeFace) (j : Fin 3) (l : ℂ) : ℂ := (cornerCoordinates D j (1, Complex.exp l)).2

def logEndBasePointInv (D : TubeFace) (j : Fin 3) (w : ℂ) : ℂ :=
  if isVertical D then ![Complex.log (transitionAtZero w), Complex.log (transitionAtInfinity w), Complex.log (-localCoordAtOne w) / 2] j
  else ![Complex.log w, Complex.log w⁻¹, Complex.log (localCoordAtOne w)] j

theorem cornerCoordinates_snd (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) : (cornerCoordinates D j z).2 = (cornerCoordinates D j (1, z.2)).2 := by
  unfold cornerCoordinates; split_ifs <;> fin_cases j <;> simp

theorem neighborFaceMultiplicity_eq (D : TubeFace) (j : Fin 3) : neighborFaceMultiplicity D j = if isVertical D then ![1, 1, 2] j else ![2, 2, 1] j := by
  cases D <;> fin_cases j <;> simp [neighborFaceMultiplicity, neighborFace, faceMultiplicity, isVertical]

theorem neighborFaceMultiplicity_eq_one_or_two (D : TubeFace) (j : Fin 3) : neighborFaceMultiplicity D j = 1 ∨ neighborFaceMultiplicity D j = 2 := by
  rw [neighborFaceMultiplicity_eq]; split_ifs <;> fin_cases j <;> simp

theorem logNorm_exp (l : ℂ) : logNorm (Complex.exp l) = l.re := by
  simp [logNorm, Complex.norm_exp]

theorem logNorm_inv (z : ℂ) : logNorm z⁻¹ = -logNorm z := by
  simp [logNorm, Real.log_inv]

theorem two_add_ne_zero_of_norm_lt_one {t : ℂ} (ht : ‖t‖ < 1) : (2 : ℂ) + t ≠ 0 := by
  intro h
  have : t = -2 := by linear_combination h
  rw [this] at ht; norm_num at ht

theorem two_sub_ne_zero_of_norm_lt_one {t : ℂ} (ht : ‖t‖ < 1) : (2 : ℂ) - t ≠ 0 := by
  intro h
  have : t = 2 := by linear_combination -h
  rw [this] at ht; norm_num at ht

theorem logEndBasePoint_zero_of_isVertical {D : TubeFace} (hV : isVertical D = true) : logEndBasePoint D 0 = fun l => 2 * Complex.exp l / (2 + Complex.exp l) := by
  funext l; simp [logEndBasePoint, cornerCoordinates, hV]
theorem logEndBasePoint_one_of_isVertical {D : TubeFace} (hV : isVertical D = true) : logEndBasePoint D 1 = fun l => (Complex.exp l)⁻¹ + 1 / 2 := by
  funext l; simp [logEndBasePoint, cornerCoordinates, hV]
theorem logEndBasePoint_two_of_isVertical {D : TubeFace} (hV : isVertical D = true) :
    logEndBasePoint D 2 = fun l => (2 - Complex.exp l ^ 2) / (2 + Complex.exp l ^ 2) := by
  funext l; simp [logEndBasePoint, cornerCoordinates, hV]
theorem logEndBasePoint_zero_of_not_isVertical {D : TubeFace} (hV : isVertical D = false) : logEndBasePoint D 0 = fun l => Complex.exp l := by
  funext l; simp [logEndBasePoint, cornerCoordinates, hV]
theorem logEndBasePoint_one_of_not_isVertical {D : TubeFace} (hV : isVertical D = false) : logEndBasePoint D 1 = fun l => (Complex.exp l)⁻¹ := by
  funext l; simp [logEndBasePoint, cornerCoordinates, hV]
theorem logEndBasePoint_two_of_not_isVertical {D : TubeFace} (hV : isVertical D = false) : logEndBasePoint D 2 = fun l => (2 + Complex.exp l) / (2 - Complex.exp l) := by
  funext l; simp [logEndBasePoint, cornerCoordinates, hV]

theorem transitionAtZero_two_mul_div_two_add {s : ℂ} (h : (2 : ℂ) + s ≠ 0) : transitionAtZero (2 * s / (2 + s)) = s := by
  have e : (2 : ℂ) - 2 * s / (2 + s) = 4 / (2 + s) := by field_simp; ring
  rw [transitionAtZero, e]; field_simp; ring
theorem transitionAtInfinity_inv_add_half {s : ℂ} (h : s ≠ 0) : transitionAtInfinity (s⁻¹ + 1 / 2) = s := by
  have e : (2 : ℂ) * (s⁻¹ + 1 / 2) - 1 = 2 / s := by field_simp; ring
  rw [transitionAtInfinity, e]; field_simp
theorem transitionAtInfinity_inv_add_inv_two {s : ℂ} (h : s ≠ 0) : transitionAtInfinity (s⁻¹ + 2⁻¹) = s := by
  have e := transitionAtInfinity_inv_add_half h; rwa [one_div] at e
theorem localCoordAtOne_two_sub_div_two_add {t : ℂ} (h : (2 : ℂ) + t ≠ 0) : localCoordAtOne ((2 - t) / (2 + t)) = -t := by
  have e1 : (2 - t) / (2 + t) - 1 = -2 * t / (2 + t) := by field_simp; ring
  have e2 : (2 - t) / (2 + t) + 1 = 4 / (2 + t) := by field_simp; ring
  rw [localCoordAtOne, e1, e2]; field_simp; ring
theorem localCoordAtOne_two_add_div_two_sub {s : ℂ} (h : (2 : ℂ) - s ≠ 0) : localCoordAtOne ((2 + s) / (2 - s)) = s := by
  have e1 : (2 + s) / (2 - s) - 1 = 2 * s / (2 - s) := by field_simp; ring
  have e2 : (2 + s) / (2 - s) + 1 = 4 / (2 - s) := by field_simp; ring
  rw [localCoordAtOne, e1, e2]; field_simp; ring
theorem two_mul_transitionAtZero_div_two_add {w : ℂ} (h : (2 : ℂ) - w ≠ 0) : 2 * transitionAtZero w / (2 + transitionAtZero w) = w := by
  have e : (2 : ℂ) + transitionAtZero w = 4 / (2 - w) := by rw [transitionAtZero]; field_simp; ring
  rw [e, transitionAtZero]; field_simp; ring
theorem inv_transitionAtInfinity_add_inv_two {w : ℂ} (h : (2 : ℂ) * w - 1 ≠ 0) : (transitionAtInfinity w)⁻¹ + 2⁻¹ = w := by
  rw [transitionAtInfinity]; field_simp; ring
theorem two_add_localCoordAtOne_div_two_sub {w : ℂ} (h : w + 1 ≠ 0) : (2 + localCoordAtOne w) / (2 - localCoordAtOne w) = w := by
  have e1 : (2 : ℂ) + localCoordAtOne w = 4 * w / (w + 1) := by rw [localCoordAtOne]; field_simp; ring
  have e2 : (2 : ℂ) - localCoordAtOne w = 4 / (w + 1) := by rw [localCoordAtOne]; field_simp; ring
  rw [e1, e2]; field_simp
theorem logNorm_zero : logNorm 0 = 0 := by simp [logNorm]
theorem logNorm_neg_exp_sq (l : ℂ) : logNorm (-(Complex.exp l ^ 2)) = 2 * l.re := by
  simp [logNorm, norm_neg, norm_pow, Real.log_pow, Complex.norm_exp]

theorem eq_zero_or_eq_one_or_eq_two (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

theorem logEndBasePoint_ne_zero_ne_one_analyticAt_endDepth_eq (D : TubeFace) (j : Fin 3) (l : ℂ) (hl : l.re < -1) :
    logEndBasePoint D j l ≠ 0 ∧ logEndBasePoint D j l ≠ 1 ∧ AnalyticAt ℂ (logEndBasePoint D j) l ∧ endDepth D j (logEndBasePoint D j l) = -(neighborFaceMultiplicity D j * l.re) := by
  have hs0 : Complex.exp l ≠ 0 := Complex.exp_ne_zero l
  have hsn : ‖Complex.exp l‖ < 1 / 2 := by
    rw [Complex.norm_exp]
    calc Real.exp l.re < Real.exp (-1) := Real.exp_lt_exp.2 hl
      _ < 1 / 2 := Real.exp_neg_one_lt_half
  have hs1 : ‖Complex.exp l‖ < 1 := by linarith
  have hsq : ‖Complex.exp l ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp l)]
  have hA : AnalyticAt ℂ Complex.exp l := analyticAt_cexp
  have hn1 : Complex.exp l ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
  have hn2 : Complex.exp l ≠ 2 := by intro h; rw [h] at hs1; norm_num at hs1
  rw [neighborFaceMultiplicity_eq]
  rcases eq_zero_or_eq_one_or_eq_two j with rfl | rfl | rfl <;> cases hV : isVertical D
  · rw [logEndBasePoint_zero_of_not_isVertical hV]; refine ⟨hs0, hn1, hA, ?_⟩
    simp [endDepth, hV, logNorm_exp]
  · rw [logEndBasePoint_zero_of_isVertical hV]
    have h2 := two_add_ne_zero_of_norm_lt_one hs1
    refine ⟨by simp [hs0, h2], ?_, (analyticAt_const.mul hA).div (analyticAt_const.add hA) h2, ?_⟩
    · intro h; rw [div_eq_one_iff_eq h2] at h; exact hn2 (by linear_combination h)
    · simp only [endDepth, hV, if_true]; simp [transitionAtZero_two_mul_div_two_add h2, logNorm_exp]
  · rw [logEndBasePoint_one_of_not_isVertical hV]; refine ⟨by simp [hs0], ?_, hA.inv hs0, ?_⟩
    · intro h; exact hn1 (by simpa using congrArg (·⁻¹) h)
    · simp [endDepth, hV, logNorm_inv, logNorm_exp]
  · rw [logEndBasePoint_one_of_isVertical hV]
    refine ⟨?_, ?_, (hA.inv hs0).add analyticAt_const, ?_⟩
    · intro h
      have : Complex.exp l = -2 := by
        field_simp at h; first | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
      rw [this] at hs1; norm_num at hs1
    · intro h
      have : Complex.exp l = 2 := by
        field_simp at h; first | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
      exact hn2 this
    · simp only [endDepth, hV, if_true]; simp [transitionAtInfinity_inv_add_inv_two hs0, logNorm_exp]
  · rw [logEndBasePoint_two_of_not_isVertical hV]
    have h2 := two_sub_ne_zero_of_norm_lt_one hs1
    have h2' := two_add_ne_zero_of_norm_lt_one hs1
    refine ⟨by simp [h2', h2], ?_, (analyticAt_const.add hA).div (analyticAt_const.sub hA) h2, ?_⟩
    · intro h; rw [div_eq_one_iff_eq h2] at h; exact hs0 (by linear_combination h / 2)
    · simp only [endDepth, hV]; simp [localCoordAtOne_two_add_div_two_sub h2, logNorm_exp]
  · rw [logEndBasePoint_two_of_isVertical hV]
    have h2 := two_add_ne_zero_of_norm_lt_one hsq
    have h2' := two_sub_ne_zero_of_norm_lt_one hsq
    refine ⟨by simp [h2', h2], ?_, (analyticAt_const.sub (hA.pow 2)).div (analyticAt_const.add (hA.pow 2)) h2, ?_⟩
    · intro h; rw [div_eq_one_iff_eq h2] at h
      have : Complex.exp l ^ 2 = 0 := by linear_combination -h / 2
      exact hs0 (pow_eq_zero_iff (by norm_num) |>.1 this)
    · simp only [endDepth, hV, if_true]; simp [localCoordAtOne_two_sub_div_two_add h2, logNorm_neg_exp_sq]

theorem exp_log_div_two_sq {z : ℂ} (hz : z ≠ 0) : Complex.exp (Complex.log z / 2) ^ 2 = z := by
  rw [← Complex.exp_nat_mul]; push_cast
  rw [show (2 : ℂ) * (Complex.log z / 2) = Complex.log z by ring, Complex.exp_log hz]

theorem logEndBasePoint_logEndBasePointInv_and_re_im (D : TubeFace) (j : Fin 3) (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hb : 0 < endDepth D j w) :
    logEndBasePoint D j (logEndBasePointInv D j w) = w ∧ (logEndBasePointInv D j w).re = -(endDepth D j w / neighborFaceMultiplicity D j) ∧ |(logEndBasePointInv D j w).im| ≤ π := by
  rw [neighborFaceMultiplicity_eq]
  rcases eq_zero_or_eq_one_or_eq_two j with rfl | rfl | rfl <;> cases hV : isVertical D <;> simp [endDepth, hV] at hb
  · rw [logEndBasePoint_zero_of_not_isVertical hV]
    simp only [logEndBasePointInv, hV, endDepth]
    simp [Complex.exp_log hw0, Complex.log_re, Complex.log_im, logNorm, Complex.abs_arg_le_pi]; ring
  · have hv : transitionAtZero w ≠ 0 := by intro h; rw [h, logNorm_zero] at hb; simp at hb
    have h2 : (2 : ℂ) - w ≠ 0 := by intro h; apply hv; simp [transitionAtZero, h]
    rw [logEndBasePoint_zero_of_isVertical hV]
    simp only [logEndBasePointInv, hV, endDepth]
    simp [Complex.exp_log hv, two_mul_transitionAtZero_div_two_add h2, Complex.log_re, Complex.log_im, logNorm, Complex.abs_arg_le_pi]
  · rw [logEndBasePoint_one_of_not_isVertical hV]
    simp only [logEndBasePointInv, hV, endDepth]
    simp [Complex.exp_log (inv_ne_zero hw0), Complex.log_re, Complex.log_im, logNorm, Complex.abs_arg_le_pi,
      Real.log_inv]
  · have hv : transitionAtInfinity w ≠ 0 := by intro h; rw [h, logNorm_zero] at hb; simp at hb
    have h2 : (2 : ℂ) * w - 1 ≠ 0 := by intro h; apply hv; simp [transitionAtInfinity, h]
    rw [logEndBasePoint_one_of_isVertical hV]
    simp only [logEndBasePointInv, hV, endDepth]
    simp [Complex.exp_log hv, inv_transitionAtInfinity_add_inv_two h2, Complex.log_re, Complex.log_im, logNorm, Complex.abs_arg_le_pi]
  · have hv : localCoordAtOne w ≠ 0 := by intro h; rw [h, logNorm_zero] at hb; simp at hb
    have h2 : w + 1 ≠ 0 := by intro h; apply hv; simp [localCoordAtOne, h]
    rw [logEndBasePoint_two_of_not_isVertical hV]
    simp only [logEndBasePointInv, hV, endDepth]
    simp [Complex.exp_log hv, two_add_localCoordAtOne_div_two_sub h2, Complex.log_re, Complex.log_im, logNorm, Complex.abs_arg_le_pi]
  · have hv : localCoordAtOne w ≠ 0 := by intro h; rw [h, logNorm_zero] at hb; simp at hb
    have h2 : w + 1 ≠ 0 := by intro h; apply hv; simp [localCoordAtOne, h]
    rw [logEndBasePoint_two_of_isVertical hV]
    simp only [logEndBasePointInv, hV, endDepth]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, if_true]
      rw [exp_log_div_two_sq (neg_ne_zero.2 hv), show (2 : ℂ) - -localCoordAtOne w = 2 + localCoordAtOne w by ring,
        show (2 : ℂ) + -localCoordAtOne w = 2 - localCoordAtOne w by ring]
      exact two_add_localCoordAtOne_div_two_sub h2
    · simp [Complex.log_re, logNorm]; ring
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, if_true]
      have := Complex.abs_arg_le_pi (-localCoordAtOne w)
      rw [Complex.div_ofNat_im, Complex.log_im, abs_div]
      norm_num; linarith [Real.pi_pos]

end MonopoleEquations.LogEndCoordinateBounds
