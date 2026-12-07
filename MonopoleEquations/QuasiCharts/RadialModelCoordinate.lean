import MonopoleEquations.QuasiCharts.RadialProfile
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace RadialModelCoordinate
open TubeModelGeometry

theorem norm_sq_pos {z : ℂ} (hz : z ≠ 0) : 0 < ‖z‖ ^ 2 := by
  have := norm_pos_iff.2 hz; positivity

theorem radialFactor_pos (z : ℂ) : 0 < radialFactor z := radiusOfNormSq_pos _

theorem radialFactor_neg (z : ℂ) : radialFactor (-z) = radialFactor z := by simp [radialFactor_eq_radiusOfNormSq]

theorem modelCoordinate_eq_radialFactor_smul (z : ℂ) : modelCoordinate z = radialFactor z • z := rfl

theorem modelCoordinate_neg (z : ℂ) : modelCoordinate (-z) = -modelCoordinate z := by simp [modelCoordinate_eq_radialFactor_smul, radialFactor_neg]

theorem contDiffAt_radialFactor {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ radialFactor z := by
  have h := (contDiffAt_radiusOfNormSq (norm_sq_pos hz)).comp z ((contDiff_norm_sq ℝ).contDiffAt (x := z))
  exact h

theorem contDiffAt_modelCoordinate {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ modelCoordinate z :=
  (contDiffAt_radialFactor hz).smul contDiffAt_id

theorem inner_eq_re_mul_re_add_im_mul_im (z v : ℂ) : inner ℝ z v = z.re * v.re + z.im * v.im := by
  simp [Complex.inner]; ring

def twiceDerivRadialProfile (z : ℂ) : ℝ := 2 * (radiusOfNormSq (‖z‖ ^ 2) * logRadiusOfNormSqDeriv (‖z‖ ^ 2))

theorem twiceDerivRadialProfile_nonneg {z : ℂ} (hz : z ≠ 0) : 0 ≤ twiceDerivRadialProfile z :=
  mul_nonneg zero_le_two (mul_nonneg (radiusOfNormSq_pos _).le (logRadiusOfNormSqDeriv_nonneg (norm_sq_pos hz)))

theorem hasFDerivAt_radialFactor {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt radialFactor ((radiusOfNormSq (‖z‖ ^ 2) * logRadiusOfNormSqDeriv (‖z‖ ^ 2)) • (2 • innerSL ℝ z)) z := by
  have h := (hasDerivAt_radiusOfNormSq (norm_sq_pos hz)).comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  exact h

theorem hasFDerivAt_modelCoordinate {z : ℂ} (hz : z ≠ 0) : HasFDerivAt modelCoordinate (radialFactor z • ContinuousLinearMap.id ℝ ℂ +
    ((radiusOfNormSq (‖z‖ ^ 2) * logRadiusOfNormSqDeriv (‖z‖ ^ 2)) • (2 • innerSL ℝ z)).smulRight z) z :=
  (hasFDerivAt_radialFactor hz).smul (hasFDerivAt_id z)

theorem fderiv_modelCoordinate_apply {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ modelCoordinate z v = radialFactor z • v + (twiceDerivRadialProfile z * inner ℝ z v) • z := by
  rw [(hasFDerivAt_modelCoordinate hz).fderiv]
  simp [twiceDerivRadialProfile]
  left; ring

theorem det_fderiv_modelCoordinate {z : ℂ} (hz : z ≠ 0) : (fderiv ℝ modelCoordinate z).det = radialFactor z * (radialFactor z + twiceDerivRadialProfile z * ‖z‖ ^ 2) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    ContinuousLinearMap.coe_coe, fderiv_modelCoordinate_apply hz, inner_eq_re_mul_re_add_im_mul_im]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem det_fderiv_modelCoordinate_pos {z : ℂ} (hz : z ≠ 0) : 0 < (fderiv ℝ modelCoordinate z).det := by
  rw [det_fderiv_modelCoordinate hz]
  have := radialFactor_pos z; have := twiceDerivRadialProfile_nonneg hz
  positivity

theorem radialFactor_mul_norm_le_norm_fderiv_modelCoordinate {z : ℂ} (hz : z ≠ 0) (v : ℂ) : radialFactor z * ‖v‖ ≤ ‖fderiv ℝ modelCoordinate z v‖ := by
  have ha := radialFactor_pos z; have hc := twiceDerivRadialProfile_nonneg hz
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), fderiv_modelCoordinate_apply hz, inner_eq_re_mul_re_add_im_mul_im, mul_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith [mul_nonneg (mul_nonneg ha.le hc) (sq_nonneg (z.re * v.re + z.im * v.im)),
    sq_nonneg (twiceDerivRadialProfile z * (z.re * v.re + z.im * v.im) * z.re), sq_nonneg (twiceDerivRadialProfile z * (z.re * v.re + z.im * v.im) * z.im)]

theorem norm_modelCoordinate (z : ℂ) : ‖modelCoordinate z‖ = radiusOfNormSq (‖z‖ ^ 2) * ‖z‖ := by
  rw [modelCoordinate_eq_radialFactor_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (radialFactor_pos z), radialFactor_eq_radiusOfNormSq]

theorem norm_modelCoordinate_le_of_norm_le {z w : ℂ} (hz : z ≠ 0) (h : ‖z‖ ≤ ‖w‖) : ‖modelCoordinate z‖ ≤ ‖modelCoordinate w‖ := by
  have hw : w ≠ 0 := by
    rintro rfl; simp at h; exact hz h
  have hg : radiusOfNormSq (‖z‖ ^ 2) ≤ radiusOfNormSq (‖w‖ ^ 2) :=
    monotoneOn_radiusOfNormSq (norm_sq_pos hz) (norm_sq_pos hw) (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [norm_modelCoordinate, norm_modelCoordinate]
  exact mul_le_mul hg h (norm_nonneg _) (radiusOfNormSq_pos _).le

theorem norm_modelCoordinate_lt_of_norm_lt {z w : ℂ} (hz : z ≠ 0) (h : ‖z‖ < ‖w‖) : ‖modelCoordinate z‖ < ‖modelCoordinate w‖ := by
  have hw : w ≠ 0 := by
    rintro rfl; simp at h; exact absurd h (not_lt.2 (norm_nonneg _))
  have hg : radiusOfNormSq (‖z‖ ^ 2) ≤ radiusOfNormSq (‖w‖ ^ 2) :=
    monotoneOn_radiusOfNormSq (norm_sq_pos hz) (norm_sq_pos hw) (pow_le_pow_left₀ (norm_nonneg _) h.le 2)
  rw [norm_modelCoordinate, norm_modelCoordinate]
  calc radiusOfNormSq (‖z‖ ^ 2) * ‖z‖ < radiusOfNormSq (‖z‖ ^ 2) * ‖w‖ := mul_lt_mul_of_pos_left h (radiusOfNormSq_pos _)
    _ ≤ radiusOfNormSq (‖w‖ ^ 2) * ‖w‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)

theorem norm_modelCoordinate_lt_iff {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : ‖modelCoordinate z‖ < ‖modelCoordinate w‖ ↔ ‖z‖ < ‖w‖ := by
  constructor
  · intro h; by_contra h'
    exact absurd (norm_modelCoordinate_le_of_norm_le hw (not_lt.1 h')) (not_le.2 h)
  · exact norm_modelCoordinate_lt_of_norm_lt hz

theorem exists_pos_radiusOfNormSq_sq_mul_eq {r : ℝ} (hr : 0 < r) : ∃ t, 0 < t ∧ radiusOfNormSq (t ^ 2) * t = r := by
  rcases le_or_gt (1 / 4) r with h | h
  · exact ⟨r, hr, by rw [radiusOfNormSq_eq_one (by nlinarith), one_mul]⟩
  set t0 := min (1 / 8) (r / 2) with ht0
  have h0 : 0 < t0 := lt_min (by norm_num) (by linarith)
  have h1 : t0 ≤ 1 / 8 := min_le_left _ _
  have h2 : t0 ≤ r / 2 := min_le_right _ _
  have hcont : ContinuousOn (fun t : ℝ => radiusOfNormSq (t ^ 2) * t) (Icc t0 (1 / 4)) := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le h0 ht.1
    have hc : ContinuousAt (fun t : ℝ => radiusOfNormSq (t ^ 2)) t :=
      ContinuousAt.comp (g := radiusOfNormSq) (f := fun t : ℝ => t ^ 2) (contDiffAt_radiusOfNormSq (by positivity)).continuousAt
        (by fun_prop)
    exact (hc.mul continuousAt_id).continuousWithinAt
  have hiv := intermediate_value_Icc (by linarith) hcont
  have hlo : radiusOfNormSq (t0 ^ 2) * t0 ≤ r := by
    rw [radiusOfNormSq_eq_eight_mul (by positivity) (by nlinarith)]
    nlinarith
  have hhi : r ≤ radiusOfNormSq ((1 / 4 : ℝ) ^ 2) * (1 / 4) := by
    rw [radiusOfNormSq_eq_one (by norm_num)]; linarith
  obtain ⟨t, ht, htr⟩ := hiv ⟨hlo, hhi⟩
  exact ⟨t, lt_of_lt_of_le h0 ht.1, htr⟩

theorem modelCoordinate_ne_zero {z : ℂ} (hz : z ≠ 0) : modelCoordinate z ≠ 0 := smul_ne_zero (radialFactor_pos z).ne' hz

theorem injOn_modelCoordinate : InjOn modelCoordinate {0}ᶜ := by
  intro z hz w hw hzw
  have hz' : z ≠ 0 := hz
  have hw' : w ≠ 0 := hw
  have hn : ‖z‖ = ‖w‖ := by
    rcases lt_trichotomy ‖z‖ ‖w‖ with h | h | h
    · exact absurd hzw (fun e => (norm_modelCoordinate_lt_of_norm_lt hz' h).ne (by rw [e]))
    · exact h
    · exact absurd hzw (fun e => (norm_modelCoordinate_lt_of_norm_lt hw' h).ne (by rw [e]))
  have hr : radialFactor z = radialFactor w := by rw [radialFactor_eq_radiusOfNormSq, radialFactor_eq_radiusOfNormSq, hn]
  rw [modelCoordinate_eq_radialFactor_smul, modelCoordinate_eq_radialFactor_smul, hr] at hzw
  exact smul_right_injective ℂ (radialFactor_pos w).ne' hzw

theorem bijOn_modelCoordinate : BijOn modelCoordinate {0}ᶜ {0}ᶜ := by
  refine ⟨fun z hz => modelCoordinate_ne_zero hz, injOn_modelCoordinate, ?_⟩
  intro w hw
  have hw' : w ≠ 0 := hw
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw'
  obtain ⟨t, ht, hteq⟩ := exists_pos_radiusOfNormSq_sq_mul_eq hnw
  refine ⟨(t / ‖w‖) • w, smul_ne_zero (div_ne_zero ht.ne' hnw.ne') hw', ?_⟩
  have hn : ‖(t / ‖w‖) • w‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have h1 : radiusOfNormSq (t ^ 2) * (t / ‖w‖) = 1 := by
    rw [← mul_div_assoc, hteq, div_self hnw.ne']
  rw [modelCoordinate_eq_radialFactor_smul, radialFactor_eq_radiusOfNormSq, hn, smul_smul, h1, one_smul]

end RadialModelCoordinate
end MonopoleEquations
