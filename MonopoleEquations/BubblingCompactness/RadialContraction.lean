import MonopoleEquations.BubblingCompactness.RadialGaugeStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set Real
noncomputable section
namespace MonopoleEquations
namespace RadialContractionGauge

theorem mem_annulus {p x : RealFourSpace} {a b : ℝ} : x ∈ annulus p a b ↔ a < ‖x - p‖ ∧ ‖x - p‖ < b := by
  simp only [annulus, Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le]
  tauto

def contractionScale (m : ℝ) (p : RealFourSpace) (q : ℝ × RealFourSpace) : ℝ :=
  exp ((1 - smoothTransition q.1) * (log m - 2⁻¹ * log (‖q.2 - p‖ ^ 2)))

def radialContraction (m : ℝ) (p : RealFourSpace) (q : ℝ × RealFourSpace) : RealFourSpace := p + contractionScale m p q • (q.2 - p)

theorem contractionScale_pos (m : ℝ) (p : RealFourSpace) (q : ℝ × RealFourSpace) : 0 < contractionScale m p q := exp_pos _

theorem inv_two_mul_log_norm_sq (y : RealFourSpace) : 2⁻¹ * log (‖y‖ ^ 2) = log ‖y‖ := by
  rw [Real.log_pow]; push_cast; ring

theorem norm_radialContraction_sub {m : ℝ} (p : RealFourSpace) (t : ℝ) {x : RealFourSpace} (hx : x ≠ p) :
    ‖radialContraction m p (t, x) - p‖ = exp (log m + smoothTransition t * (log ‖x - p‖ - log m)) := by
  have hr : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  simp only [radialContraction, contractionScale, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    inv_two_mul_log_norm_sq]
  rw [show log m + smoothTransition t * (log ‖x - p‖ - log m) =
    (1 - smoothTransition t) * (log m - log ‖x - p‖) + log ‖x - p‖ by ring, exp_add, exp_log hr]

theorem radialContraction_one (m : ℝ) (p x : RealFourSpace) : radialContraction m p (1, x) = x := by
  simp [radialContraction, contractionScale, smoothTransition.one_of_one_le le_rfl]

theorem norm_radialContraction_zero_sub {m : ℝ} (hm : 0 < m) (p : RealFourSpace) {x : RealFourSpace} (hx : x ≠ p) :
    ‖radialContraction m p (0, x) - p‖ = m := by
  rw [norm_radialContraction_sub p 0 hx, smoothTransition.zero_of_nonpos le_rfl]
  simp [exp_log hm]

theorem radialContraction_mem_annulus {a b m : ℝ} (ha : 0 < a) (ham : a < m) (hmb : m < b) (p : RealFourSpace) (t : ℝ) {x : RealFourSpace}
    (hx : x ∈ annulus p a b) : radialContraction m p (t, x) ∈ annulus p a b := by
  rw [mem_annulus] at hx ⊢
  have hxp : x ≠ p := by
    intro h; rw [h, sub_self, norm_zero] at hx; linarith
  rw [norm_radialContraction_sub p t hxp]
  have h0 := smoothTransition.nonneg t
  have h1 := smoothTransition.le_one t
  have hr : 0 < ‖x - p‖ := by linarith
  have la : log a < log m := log_lt_log ha ham
  have la' : log a < log ‖x - p‖ := log_lt_log ha hx.1
  have lb : log m < log b := log_lt_log (by linarith) hmb
  have lb' : log ‖x - p‖ < log b := log_lt_log hr hx.2
  constructor
  · rw [← exp_log ha]; apply exp_lt_exp.2
    rcases le_total (log m) (log ‖x - p‖) with h | h
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · rw [← exp_log (by linarith : (0:ℝ) < b)]; apply exp_lt_exp.2
    rcases le_total (log m) (log ‖x - p‖) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]

theorem hasFDerivAt_radialContraction (m : ℝ) (p : RealFourSpace) (t : ℝ) {x : RealFourSpace} (hx : x ≠ p) :
    ∃ D : ℝ × RealFourSpace →L[ℝ] RealFourSpace, HasFDerivAt (radialContraction m p) D (t, x) ∧ ∀ τ v, D (τ, v) =
      contractionScale m p (t, x) • v + (contractionScale m p (t, x) * (-(deriv smoothTransition t * τ) *
        (log m - log ‖x - p‖) - (1 - smoothTransition t) * (⟪x - p, v⟫ / ‖x - p‖ ^ 2))) •
        (x - p) := by
  have hn : ‖x - p‖ ^ 2 ≠ 0 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    positivity
  have h1 : HasFDerivAt (fun q : ℝ × RealFourSpace => q.2 - p) (ContinuousLinearMap.snd ℝ ℝ RealFourSpace) (t, x) :=
    hasFDerivAt_snd.sub_const p
  have h2 := (h1.norm_sq).log hn
  have h2' := (hasFDerivAt_const (2⁻¹ : ℝ) (t, x)).mul h2
  have h4 : HasFDerivAt (fun q : ℝ × RealFourSpace => smoothTransition q.1)
      (deriv smoothTransition t • ContinuousLinearMap.fst ℝ ℝ RealFourSpace) (t, x) := by
    have h := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt.comp_hasFDerivAt
      (t, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, x) : ℝ × RealFourSpace)))
    exact h
  have h5 := ((hasFDerivAt_const (1 : ℝ) (t, x)).sub h4).mul
    ((hasFDerivAt_const (log m) (t, x)).sub h2')
  have h8 := (h5.exp.smul h1).const_add p
  refine ⟨_, h8, fun τ v => ?_⟩
  have hl : contractionScale m p (t, x) = exp ((1 - smoothTransition t) * (log m - log ‖x - p‖)) := by
    simp [contractionScale, inv_two_mul_log_norm_sq]
  have hr : ‖x - p‖ ≠ 0 := by
    intro h; apply hn; rw [h]; ring
  simp
  rw [hl, inner_sub_left]
  congr 2
  field_simp
  ring

theorem fderiv_radialContraction_apply (m : ℝ) (p : RealFourSpace) (t : ℝ) {x : RealFourSpace} (hx : x ≠ p) (τ : ℝ) (v : RealFourSpace) :
    fderiv ℝ (radialContraction m p) (t, x) (τ, v) =
      contractionScale m p (t, x) • v + (contractionScale m p (t, x) * (-(deriv smoothTransition t * τ) *
        (log m - log ‖x - p‖) - (1 - smoothTransition t) * (⟪x - p, v⟫ / ‖x - p‖ ^ 2))) •
        (x - p) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_radialContraction m p t hx
  rw [hD.fderiv, hDv]

theorem fderiv_radialContraction_time (m : ℝ) (p : RealFourSpace) (t : ℝ) {x : RealFourSpace} (hx : x ≠ p) :
    fderiv ℝ (radialContraction m p) (t, x) (1, 0) =
      (-(contractionScale m p (t, x) * deriv smoothTransition t * (log m - log ‖x - p‖))) • (x - p) := by
  rw [fderiv_radialContraction_apply m p t hx]
  simp only [smul_zero, inner_zero_right, zero_div, mul_zero, sub_zero, zero_add, mul_one]
  congr 1; ring

theorem fderiv_radialContraction_radial (m : ℝ) (p : RealFourSpace) (t : ℝ) {x : RealFourSpace} (hx : x ≠ p) :
    fderiv ℝ (radialContraction m p) (t, x) (0, x - p) = (contractionScale m p (t, x) * smoothTransition t) • (x - p) := by
  have hr : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  rw [fderiv_radialContraction_apply m p t hx, real_inner_self_eq_norm_sq, ← add_smul]
  congr 1
  field_simp
  ring

theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv smoothTransition t :=
  smoothTransition.monotone.deriv_nonneg

theorem continuous_deriv_smoothTransition : Continuous (deriv smoothTransition) :=
  (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

theorem norm_fderiv_radialContraction_time (m : ℝ) (p : RealFourSpace) (t : ℝ) {x : RealFourSpace} (hx : x ≠ p) :
    ‖fderiv ℝ (radialContraction m p) (t, x) (1, 0)‖ =
      contractionScale m p (t, x) * deriv smoothTransition t * |log m - log ‖x - p‖| * ‖x - p‖ := by
  rw [fderiv_radialContraction_time m p t hx, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
    abs_of_pos (contractionScale_pos m p (t, x)), abs_of_nonneg (deriv_smoothTransition_nonneg t)]

theorem norm_fderiv_radialContraction_space_le (m : ℝ) (p : RealFourSpace) (t : ℝ) {x : RealFourSpace} (hx : x ≠ p) (v : RealFourSpace) :
    ‖fderiv ℝ (radialContraction m p) (t, x) (0, v)‖ ≤ 2 * contractionScale m p (t, x) * ‖v‖ := by
  have hr : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hl : 0 < contractionScale m p (t, x) := exp_pos _
  have h0 := smoothTransition.nonneg t
  have h1 := smoothTransition.le_one t
  rw [fderiv_radialContraction_apply m p t hx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl]
  simp only [mul_zero, neg_zero, zero_mul, zero_sub]
  have hi : |⟪x - p, v⟫| ≤ ‖x - p‖ * ‖v‖ := abs_real_inner_le_norm _ _
  have key : |contractionScale m p (t, x) * -((1 - smoothTransition t) * (⟪x - p, v⟫ / ‖x - p‖ ^ 2))| * ‖x - p‖ ≤
      contractionScale m p (t, x) * ‖v‖ := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hl, abs_of_nonneg (by linarith : 0 ≤ 1 - smoothTransition t),
      abs_div, abs_of_pos (by positivity : 0 < ‖x - p‖ ^ 2)]
    have : |⟪x - p, v⟫| / ‖x - p‖ ^ 2 * ‖x - p‖ ≤ ‖v‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    calc contractionScale m p (t, x) * ((1 - smoothTransition t) * (|⟪x - p, v⟫| / ‖x - p‖ ^ 2)) * ‖x - p‖
        = contractionScale m p (t, x) * (1 - smoothTransition t) * (|⟪x - p, v⟫| / ‖x - p‖ ^ 2 * ‖x - p‖) := by ring
      _ ≤ contractionScale m p (t, x) * 1 * ‖v‖ := by
        gcongr
        linarith
      _ = _ := by ring
  linarith

theorem contDiffOn_radialContraction (m : ℝ) (p : RealFourSpace) {a b : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (radialContraction m p) (univ ×ˢ annulus p a b) := by
  intro q hq
  have hq2 : q.2 ∈ annulus p a b := hq.2
  rw [mem_annulus] at hq2
  have hne : ‖q.2 - p‖ ^ 2 ≠ 0 := by
    have : 0 < ‖q.2 - p‖ := by linarith
    positivity
  apply ContDiffAt.contDiffWithinAt
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => q.2 - p) q := contDiffAt_snd.sub contDiffAt_const
  have hst : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => smoothTransition q.1) q :=
    (smoothTransition.contDiff (n := ⊤)).contDiffAt.comp q contDiffAt_fst
  have hlog : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => log (‖q.2 - p‖ ^ 2)) q :=
    (hs.norm_sq ℝ).log hne
  exact contDiffAt_const.add (((contDiffAt_const.sub hst).mul
    (contDiffAt_const.sub (contDiffAt_const.mul hlog))).exp.smul hs)

end RadialContractionGauge
end MonopoleEquations
