import MonopoleEquations.ExponentialDecay.LogRadialCutoffDefinitions
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LogarithmicCutoffEstimates
open PlanarFieldEquations

variable {L : ℝ}

theorem logRadialCoord_eq (hL : L ≠ 0) (z : ℂ) : logRadialCoord L z = 2 + Real.log ‖z‖ / L := by
  rw [logRadialCoord, reImNormSq_eq, Real.log_pow]; push_cast; field_simp

theorem logRadialCoord_neg_of_norm_lt (hL : 0 < L) {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < Real.exp (-2 * L)) : logRadialCoord L z < 0 := by
  rw [logRadialCoord_eq hL.ne']
  have h1 : Real.log ‖z‖ < -2 * L := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).2 h
  have h2 : Real.log ‖z‖ / L < -2 := by rw [div_lt_iff₀ hL]; linarith
  linarith

theorem one_lt_logRadialCoord_of_lt_norm (hL : 0 < L) {z : ℂ} (h : Real.exp (-L) < ‖z‖) : 1 < logRadialCoord L z := by
  rw [logRadialCoord_eq hL.ne']
  have h1 : -L < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h)).2 h
  have h2 : -1 < Real.log ‖z‖ / L := by rw [lt_div_iff₀ hL]; linarith
  linarith

theorem logRadialCutoff_eq_zero_of_norm_lt (hL : 0 < L) {z : ℂ} (h : ‖z‖ < Real.exp (-2 * L)) : logRadialCutoff L z = 0 := by
  by_cases hz : z = 0
  · simp [logRadialCutoff, hz]
  · simp only [logRadialCutoff, hz, if_false]; exact Real.smoothTransition.zero_of_nonpos (logRadialCoord_neg_of_norm_lt hL hz h).le

theorem logRadialCutoff_eq_one_of_lt_norm (hL : 0 < L) {z : ℂ} (h : Real.exp (-L) < ‖z‖) : logRadialCutoff L z = 1 := by
  have hz : z ≠ 0 := by
    rintro rfl; simp at h; linarith [Real.exp_pos (-L)]
  simp only [logRadialCutoff, hz, if_false]; exact Real.smoothTransition.one_of_one_le (one_lt_logRadialCoord_of_lt_norm hL h).le

theorem logRadialCutoff_eventuallyEq_zero (hL : 0 < L) : logRadialCutoff L =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
  Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * L))) fun z hz => logRadialCutoff_eq_zero_of_norm_lt hL (by simpa using hz)

theorem logRadialCutoff_mem_Icc (L : ℝ) (z : ℂ) : 0 ≤ logRadialCutoff L z ∧ logRadialCutoff L z ≤ 1 := by
  unfold logRadialCutoff; split_ifs
  · simp
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem logCutoffGradFactor_eq_zero_off_annulus (hL : 0 < L) {z : ℂ} (h : ‖z‖ < Real.exp (-2 * L) ∨ Real.exp (-L) < ‖z‖) :
    logCutoffGradFactor L z = 0 ∧ logCutoffSecondDerivTerm L z = 0 := by
  by_cases hz : z = 0
  · simp [logCutoffGradFactor, logCutoffSecondDerivTerm, hz, reImNormSq]
  · have : logRadialCoord L z < 0 ∨ 1 < logRadialCoord L z := h.imp (logRadialCoord_neg_of_norm_lt hL hz) (one_lt_logRadialCoord_of_lt_norm hL)
    simp [logCutoffGradFactor, logCutoffSecondDerivTerm, smoothTransitionDeriv_eq_zero_of_lt_or_gt this, smoothTransitionSecondDeriv_eq_zero_of_lt_or_gt this]

theorem logCutoffGradFactor_eventuallyEq_zero (hL : 0 < L) : logCutoffGradFactor L =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
  Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * L))) fun z hz =>
    (logCutoffGradFactor_eq_zero_off_annulus hL (Or.inl (by simpa using hz))).1

theorem logCutoffSecondDerivTerm_eventuallyEq_zero (hL : 0 < L) : logCutoffSecondDerivTerm L =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
  Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * L))) fun z hz =>
    (logCutoffGradFactor_eq_zero_off_annulus hL (Or.inl (by simpa using hz))).2

theorem contDiff_logRadialCutoff (hL : 0 < L) : ContDiff ℝ ∞ (logRadialCutoff L) := by
  refine contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero (fun z hz => ?_) (logRadialCutoff_eventuallyEq_zero hL)
  have h1 : ContDiffAt ℝ ∞ (fun y => Real.smoothTransition (logRadialCoord L y)) z :=
    contDiff_smoothTransition.contDiffAt.comp z (contDiffAt_logRadialCoord L (mem_puncturedPlane.1 hz))
  refine (h1.contDiffWithinAt).congr (fun y hy => ?_) ?_
  · simp [logRadialCutoff, mem_puncturedPlane.1 hy]
  · simp [logRadialCutoff, mem_puncturedPlane.1 hz]

theorem contDiffAt_logCutoffGradFactor (hL : L ≠ 0) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (logCutoffGradFactor L) z :=
  (contDiff_smoothTransitionDeriv.contDiffAt.comp z (contDiffAt_logRadialCoord L hz)).div (contDiffAt_const.mul contDiff_reImNormSq.contDiffAt)
    (mul_ne_zero hL (reImNormSq_pos hz).ne')

theorem contDiffAt_logCutoffSecondDerivTerm (hL : L ≠ 0) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (logCutoffSecondDerivTerm L) z :=
  (contDiff_smoothTransitionSecondDeriv.contDiffAt.comp z (contDiffAt_logRadialCoord L hz)).div (contDiffAt_const.mul contDiff_reImNormSq.contDiffAt)
    (mul_ne_zero (pow_ne_zero _ hL) (reImNormSq_pos hz).ne')

theorem contDiff_logCutoffGrad (hL : 0 < L) : ContDiff ℝ ∞ (logCutoffGradRe L) ∧ ContDiff ℝ ∞ (logCutoffGradIm L) := by
  constructor
  · refine contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero (fun z hz => ((contDiffAt_logCutoffGradFactor hL.ne' (mem_puncturedPlane.1 hz)).mul contDiff_re.contDiffAt).contDiffWithinAt) ?_
    filter_upwards [logCutoffGradFactor_eventuallyEq_zero hL] with z hz; simp [logCutoffGradRe, hz]
  · refine contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero (fun z hz => ((contDiffAt_logCutoffGradFactor hL.ne' (mem_puncturedPlane.1 hz)).mul contDiff_im.contDiffAt).contDiffWithinAt) ?_
    filter_upwards [logCutoffGradFactor_eventuallyEq_zero hL] with z hz; simp [logCutoffGradIm, hz]

theorem contDiff_logCutoffSecondDerivTerm (hL : 0 < L) : ContDiff ℝ ∞ (logCutoffSecondDerivTerm L) :=
  contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero (fun z hz => (contDiffAt_logCutoffSecondDerivTerm hL.ne' (mem_puncturedPlane.1 hz)).contDiffWithinAt) (logCutoffSecondDerivTerm_eventuallyEq_zero hL)

theorem derivAlong_logRadialCutoff (hL : 0 < L) (z : ℂ) : derivAlongReal (logRadialCutoff L) z = logCutoffGradRe L z ∧ derivAlongImag (logRadialCutoff L) z = logCutoffGradIm L z := by
  by_cases hz : z = 0
  · subst hz
    rw [(derivAlong_congr_of_eventuallyEq (logRadialCutoff_eventuallyEq_zero hL)).1, (derivAlong_congr_of_eventuallyEq (logRadialCutoff_eventuallyEq_zero hL)).2]
    simp [derivAlong_const, logCutoffGradRe, logCutoffGradIm]
  · have hev : logRadialCutoff L =ᶠ[𝓝 z] fun y => Real.smoothTransition (logRadialCoord L y) := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds (mem_puncturedPlane.2 hz)] with y hy; simp [logRadialCutoff, mem_puncturedPlane.1 hy]
    have hc := derivAlong_comp (hasDerivAt_smoothTransition (logRadialCoord L z)) ((contDiffAt_logRadialCoord L hz).differentiableAt (by simp))
    rw [(derivAlong_congr_of_eventuallyEq hev).1, (derivAlong_congr_of_eventuallyEq hev).2, hc.1, hc.2, (derivAlong_logRadialCoord hL.ne' hz).1, (derivAlong_logRadialCoord hL.ne' hz).2]
    simp only [logCutoffGradRe, logCutoffGradIm, logCutoffGradFactor, smoothTransitionDeriv]; constructor <;> ring

theorem div_logCutoffGrad_eq_secondDerivTerm (hL : 0 < L) {z : ℂ} (hz : z ≠ 0) : derivAlongReal (logCutoffGradRe L) z + derivAlongImag (logCutoffGradIm L) z = logCutoffSecondDerivTerm L z := by
  have hn := reImNormSq_pos hz
  have hLn : L * reImNormSq z ≠ 0 := mul_ne_zero hL.ne' hn.ne'
  have hsd := (contDiffAt_logRadialCoord L hz).differentiableAt (by simp)
  have hnd : DifferentiableAt ℝ reImNormSq z := contDiff_reImNormSq.contDiffAt.differentiableAt (by simp)
  have hA := derivAlong_comp (hasDerivAt_smoothTransitionDeriv (logRadialCoord L z)) hsd
  have hBd : DifferentiableAt ℝ (fun y => L * reImNormSq y) z := (differentiableAt_const _).mul hnd
  have hB0 := derivAlong_mul (f := fun _ => L) (g := reImNormSq) (differentiableAt_const _) hnd
  have hB := derivAlong_comp (hasDerivAt_inv hLn) hBd
  have hAd : DifferentiableAt ℝ (fun y => smoothTransitionDeriv (logRadialCoord L y)) z :=
    ((contDiff_smoothTransitionDeriv.differentiable (by simp)) _).comp z hsd
  have hBi : DifferentiableAt ℝ (fun y => (L * reImNormSq y)⁻¹) z := hBd.inv hLn
  have hK := derivAlong_mul hAd hBi
  have ek : logCutoffGradFactor L = fun y => smoothTransitionDeriv (logRadialCoord L y) * (L * reImNormSq y)⁻¹ := by
    funext y; simp [logCutoffGradFactor, div_eq_mul_inv]
  have hKd : DifferentiableAt ℝ (logCutoffGradFactor L) z := by rw [ek]; exact hAd.mul hBi
  have hK1 : derivAlongReal (logCutoffGradFactor L) z = derivAlongReal (fun y => smoothTransitionDeriv (logRadialCoord L y)) z * (L * reImNormSq z)⁻¹ + smoothTransitionDeriv (logRadialCoord L z) * derivAlongReal (fun y => (L * reImNormSq y)⁻¹) z := by
    rw [ek]; exact hK.1
  have hK2 : derivAlongImag (logCutoffGradFactor L) z = derivAlongImag (fun y => smoothTransitionDeriv (logRadialCoord L y)) z * (L * reImNormSq z)⁻¹ + smoothTransitionDeriv (logRadialCoord L z) * derivAlongImag (fun y => (L * reImNormSq y)⁻¹) z := by
    rw [ek]; exact hK.2
  have hg := derivAlong_mul (f := logCutoffGradFactor L) (g := fun y => y.re) hKd ((contDiff_re.differentiable (by simp)) z)
  have hh := derivAlong_mul (f := logCutoffGradFactor L) (g := fun y => y.im) hKd ((contDiff_im.differentiable (by simp)) z)
  rw [show logCutoffGradRe L = fun y => logCutoffGradFactor L y * y.re from rfl, show logCutoffGradIm L = fun y => logCutoffGradFactor L y * y.im from rfl,
    hg.1, hh.2, hK1, hK2]
  simp only [derivAlong_re, derivAlong_im, hA.1, hA.2, hB.1, hB.2, hB0.1, hB0.2, derivAlong_const, (derivAlong_logRadialCoord hL.ne' hz).1,
    (derivAlong_logRadialCoord hL.ne' hz).2, (derivAlong_reImNormSq z).1, (derivAlong_reImNormSq z).2]
  have hn' : z.re * z.re + z.im * z.im ≠ 0 := hn.ne'
  simp only [logCutoffGradFactor, logCutoffSecondDerivTerm, reImNormSq] at *
  have h5 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by rw [sq, sq]; exact hn'
  field_simp
  ring

def annulusInvSqIndicator (L K : ℝ) (r : ℝ) : ℝ :=
  Set.indicator (Set.Icc (Real.exp (-2 * L)) (Real.exp (-L))) (fun r => K / r ^ 2) r
def twiceUnitDiscVolume : ℝ := 2 * (volume : Measure ℂ).real (ball 0 1)

theorem integral_annulusInvSqIndicator (hL : 0 < L) (K : ℝ) :
    Integrable (fun z : ℂ => annulusInvSqIndicator L K ‖z‖) ∧ ∫ z : ℂ, annulusInvSqIndicator L K ‖z‖ = twiceUnitDiscVolume * K * L := by
  set a := Real.exp (-2 * L)
  set b := Real.exp (-L)
  have ha : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.2 (by linarith)
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun y hy => lt_of_lt_of_le ha hy.1
  have heq : Set.EqOn (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) • annulusInvSqIndicator L K y)
      ((Set.Icc a b).indicator fun y => K * y⁻¹) (Set.Ioi 0) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [show Module.finrank ℝ ℂ - 1 = 1 by simp [Complex.finrank_real_complex]]
    simp only [pow_one, annulusInvSqIndicator, smul_eq_mul]
    by_cases h : y ∈ Set.Icc a b
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; field_simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  have hci : IntegrableOn (fun y : ℝ => K * y⁻¹) (Set.Icc a b) :=
    (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy => (hsub hy).ne')).integrableOn_Icc
  constructor
  · rw [integrable_fun_norm_addHaar]
    exact ((hci.integrable_indicator measurableSet_Icc).integrableOn).congr_fun heq.symm measurableSet_Ioi
  · rw [integral_fun_norm_addHaar, setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]
    have : Real.log (b / a) = L := by
      simp only [a, b, ← Real.exp_sub, Real.log_exp]; ring
    rw [this, Complex.finrank_real_complex, twiceUnitDiscVolume]
    simp [nsmul_eq_mul, smul_eq_mul]; ring

end LogarithmicCutoffEstimates
end MonopoleEquations
