import MonopoleEquations.RadialAndCylinderGauges.CovariantDerivativeComponents
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace AnnularCutoffEstimates
open PlanarFieldEquations

def smoothStepDown (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

lemma contDiff_smoothStepDown : ContDiff ℝ ∞ smoothStepDown :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
lemma smoothStepDown_of_le_one {s : ℝ} (h : s ≤ 1) : smoothStepDown s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma smoothStepDown_of_two_le {s : ℝ} (h : 2 ≤ s) : smoothStepDown s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma smoothStepDown_nonneg (s : ℝ) : 0 ≤ smoothStepDown s := Real.smoothTransition.nonneg _
lemma smoothStepDown_le_one (s : ℝ) : smoothStepDown s ≤ 1 := Real.smoothTransition.le_one _
lemma abs_smoothStepDown_le_one (s : ℝ) : |smoothStepDown s| ≤ 1 := by rw [abs_of_nonneg (smoothStepDown_nonneg s)]; exact smoothStepDown_le_one s

lemma mem_Icc_of_deriv_smoothStepDown_ne_zero {s : ℝ} (h : deriv smoothStepDown s ≠ 0) : 1 ≤ s ∧ s ≤ 2 := by
  by_contra hs
  apply h
  rcases not_and_or.1 hs with h1 | h2
  · have : smoothStepDown =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge h1)] with x hx
      exact smoothStepDown_of_le_one (le_of_lt hx)
    rw [this.deriv_eq]; simp
  · have : smoothStepDown =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge h2)] with x hx
      exact smoothStepDown_of_two_le (le_of_lt hx)
    rw [this.deriv_eq]; simp

lemma exists_bound_abs_deriv_smoothStepDown : ∃ C, 0 ≤ C ∧ ∀ s, |deriv smoothStepDown s| ≤ C := by
  have hc : Continuous (deriv smoothStepDown) := contDiff_smoothStepDown.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases h : deriv smoothStepDown s = 0
  · rw [h]; simp
  · have := hC s (mem_Icc_of_deriv_smoothStepDown_ne_zero h); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)

def annularCutoff (N : ℝ) (z : ℂ) : ℝ := if z = 0 then 0 else smoothStepDown (-Real.log ‖z‖ / N) * smoothStepDown (‖z‖ - N)
def annularCutoffFormula (N : ℝ) (z : ℂ) : ℝ := smoothStepDown (-Real.log ‖z‖ / N) * smoothStepDown (‖z‖ - N)

lemma annularCutoff_eq_formula_of_ne_zero {N : ℝ} {z : ℂ} (hz : z ≠ 0) : annularCutoff N z = annularCutoffFormula N z := by simp [annularCutoff, annularCutoffFormula, hz]

lemma annularCutoff_eq_zero_of_norm_le_exp {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (-2 * N)) : annularCutoff N z = 0 := by
  by_cases h0 : z = 0
  · simp [annularCutoff, h0]
  · have hp : 0 < ‖z‖ := norm_pos_iff.2 h0
    have : Real.log ‖z‖ ≤ -2 * N := by
      rw [Real.log_le_iff_le_exp hp]; exact hz
    rw [annularCutoff_eq_formula_of_ne_zero h0, annularCutoffFormula, smoothStepDown_of_two_le, zero_mul]
    rw [le_div_iff₀ hN]; linarith

lemma annularCutoff_eq_zero_of_le_norm {N : ℝ} {z : ℂ} (hz : N + 2 ≤ ‖z‖) : annularCutoff N z = 0 := by
  by_cases h0 : z = 0
  · simp [annularCutoff, h0]
  · rw [annularCutoff_eq_formula_of_ne_zero h0, annularCutoffFormula, smoothStepDown_of_two_le (s := ‖z‖ - N) (by linarith), mul_zero]

lemma annularCutoff_eq_one_of_mem_annulus {N : ℝ} (hN : 0 < N) {z : ℂ} (h1 : Real.exp (-N) ≤ ‖z‖) (h2 : ‖z‖ ≤ N + 1) : annularCutoff N z = 1 := by
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos _) h1
  have h0 : z ≠ 0 := norm_pos_iff.1 hp
  have : -N ≤ Real.log ‖z‖ := by rw [Real.le_log_iff_exp_le hp]; exact h1
  rw [annularCutoff_eq_formula_of_ne_zero h0, annularCutoffFormula, smoothStepDown_of_le_one, smoothStepDown_of_le_one (by linarith), mul_one]
  rw [div_le_iff₀ hN]; linarith

lemma contDiffAt_annularCutoffFormula (N : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (annularCutoffFormula N) z := by
  have hn : ContDiffAt ℝ ∞ (fun x : ℂ => ‖x‖) z := contDiffAt_norm ℝ hz
  have hl : ContDiffAt ℝ ∞ (fun x : ℂ => Real.log ‖x‖) z :=
    (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z hn
  exact ((contDiff_smoothStepDown.contDiffAt).comp z (hl.neg.div_const N)).mul
    ((contDiff_smoothStepDown.contDiffAt).comp z (hn.sub contDiffAt_const))

lemma contDiff_annularCutoff {N : ℝ} (hN : 0 < N) : ContDiff ℝ ∞ (annularCutoff N) := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases h0 : z = 0
  · subst h0
    have : annularCutoff N =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * N))] with x hx
      exact annularCutoff_eq_zero_of_norm_le_exp hN (le_of_lt (by simpa using hx))
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have : annularCutoff N =ᶠ[𝓝 z] annularCutoffFormula N := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with x hx
      exact annularCutoff_eq_formula_of_ne_zero hx
    exact (contDiffAt_annularCutoffFormula N h0).congr_of_eventuallyEq this

lemma norm_fderiv_annularCutoff_le {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : z ≠ 0) : ‖fderiv ℝ (annularCutoff N) z‖ ≤
    |deriv smoothStepDown (‖z‖ - N)| + |deriv smoothStepDown (-Real.log ‖z‖ / N)| * (N⁻¹ * ‖z‖⁻¹) := by
  have he : annularCutoff N =ᶠ[𝓝 z] annularCutoffFormula N := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with x hx
    exact annularCutoff_eq_formula_of_ne_zero hx
  rw [he.fderiv_eq]
  set n' := fderiv ℝ (fun x : ℂ => ‖x‖) z
  have hn : HasFDerivAt (fun x : ℂ => ‖x‖) n' z :=
    ((contDiffAt_norm ℝ (n := 1) hz).differentiableAt one_ne_zero).hasFDerivAt
  have hn1 : ‖n'‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitzWith_one_norm (E := ℂ))
    simpa using this
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hl : HasFDerivAt (fun x : ℂ => -Real.log ‖x‖ * N⁻¹) (N⁻¹ • -(‖z‖⁻¹ • n')) z :=
    ((Real.hasDerivAt_log hr.ne').comp_hasFDerivAt z hn).neg.mul_const N⁻¹
  have h1 : HasFDerivAt (fun x : ℂ => smoothStepDown (-Real.log ‖x‖ * N⁻¹))
      (deriv smoothStepDown (-Real.log ‖z‖ * N⁻¹) • (N⁻¹ • -(‖z‖⁻¹ • n'))) z :=
    by have hbb : HasDerivAt smoothStepDown (deriv smoothStepDown (-Real.log ‖z‖ * N⁻¹)) (-Real.log ‖z‖ * N⁻¹) :=
         (contDiff_smoothStepDown.differentiable (by simp) _).hasDerivAt
       have := hbb.comp_hasFDerivAt z hl
       exact this
  have h2 : HasFDerivAt (fun x : ℂ => smoothStepDown (‖x‖ - N)) (deriv smoothStepDown (‖z‖ - N) • n') z :=
    by have hbb : HasDerivAt smoothStepDown (deriv smoothStepDown (‖z‖ - N)) (‖z‖ - N) :=
         (contDiff_smoothStepDown.differentiable (by simp) _).hasDerivAt
       have := hbb.comp_hasFDerivAt z (hn.sub_const N)
       exact this
  have hF : annularCutoffFormula N = fun x : ℂ => smoothStepDown (-Real.log ‖x‖ * N⁻¹) * smoothStepDown (‖x‖ - N) := by
    funext x; simp [annularCutoffFormula, div_eq_mul_inv]
  have hm : HasFDerivAt (fun x : ℂ => smoothStepDown (-Real.log ‖x‖ * N⁻¹) * smoothStepDown (‖x‖ - N)) _ z := h1.mul h2
  rw [hF, hm.fderiv, div_eq_mul_inv]
  set d1 := deriv smoothStepDown (-Real.log ‖z‖ * N⁻¹)
  set d2 := deriv smoothStepDown (‖z‖ - N)
  set a := smoothStepDown (-Real.log ‖z‖ * N⁻¹)
  set b := smoothStepDown (‖z‖ - N)
  have ha := abs_smoothStepDown_le_one (-Real.log ‖z‖ * N⁻¹)
  have hb := abs_smoothStepDown_le_one (‖z‖ - N)
  have hn0 := norm_nonneg n'
  have hNi : 0 < N⁻¹ := inv_pos.2 hN
  have hri : 0 < ‖z‖⁻¹ := inv_pos.2 hr
  calc ‖a • (d2 • n') + b • (d1 • (N⁻¹ • -(‖z‖⁻¹ • n')))‖
      ≤ ‖a • (d2 • n')‖ + ‖b • (d1 • (N⁻¹ • -(‖z‖⁻¹ • n')))‖ := norm_add_le _ _
    _ = |a| * (|d2| * ‖n'‖) + |b| * (|d1| * (N⁻¹ * (‖z‖⁻¹ * ‖n'‖))) := by
      simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hNi, abs_of_pos hri]
    _ ≤ 1 * (|d2| * 1) + 1 * (|d1| * (N⁻¹ * (‖z‖⁻¹ * 1))) := by gcongr
    _ = |d2| + |d1| * (N⁻¹ * ‖z‖⁻¹) := by ring

def innerAnnulusWeight (N : ℝ) : ℝ → ℝ := (Set.Icc (Real.exp (-2 * N)) (Real.exp (-N))).indicator fun r => 1 / (N ^ 2 * r ^ 2)
def outerAnnulusIndicator (N : ℝ) : ℝ → ℝ := (Set.Icc (N + 1) (N + 2)).indicator 1

lemma innerAnnulusWeight_nonneg (N r : ℝ) : 0 ≤ innerAnnulusWeight N r := by
  unfold innerAnnulusWeight; apply Set.indicator_nonneg; intro x _; positivity
lemma outerAnnulusIndicator_nonneg (N r : ℝ) : 0 ≤ outerAnnulusIndicator N r := by
  unfold outerAnnulusIndicator; apply Set.indicator_nonneg; intro x _; simp

lemma sq_derivAlongReal_add_sq_derivAlongImag_le {f : ℂ → ℝ} {z : ℂ} : derivAlongReal f z ^ 2 + derivAlongImag f z ^ 2 ≤ 2 * ‖fderiv ℝ f z‖ ^ 2 := by
  have h1 : |derivAlongReal f z| ≤ ‖fderiv ℝ f z‖ := by
    have := (fderiv ℝ f z).le_opNorm 1; simpa [derivAlongReal] using this
  have h2 : |derivAlongImag f z| ≤ ‖fderiv ℝ f z‖ := by
    have := (fderiv ℝ f z).le_opNorm Complex.I; simpa [derivAlongImag] using this
  have a1 : derivAlongReal f z ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have a2 : derivAlongImag f z ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

lemma sq_derivs_annularCutoff_le_annulusWeights {N : ℝ} (hN : 0 < N) {C : ℝ} (hC : ∀ s, |deriv smoothStepDown s| ≤ C) {z : ℂ} (hz : z ≠ 0) :
    derivAlongReal (annularCutoff N) z ^ 2 + derivAlongImag (annularCutoff N) z ^ 2 ≤ 4 * C ^ 2 * (innerAnnulusWeight N ‖z‖ + outerAnnulusIndicator N ‖z‖) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  set X := |deriv smoothStepDown (‖z‖ - N)|
  set Y := |deriv smoothStepDown (-Real.log ‖z‖ / N)| * (N⁻¹ * ‖z‖⁻¹)
  have hX : X ^ 2 ≤ C ^ 2 * outerAnnulusIndicator N ‖z‖ := by
    by_cases h : deriv smoothStepDown (‖z‖ - N) = 0
    · simp only [X, h, abs_zero]; have := outerAnnulusIndicator_nonneg N ‖z‖; have := sq_nonneg C; nlinarith
    · obtain ⟨l, u⟩ := mem_Icc_of_deriv_smoothStepDown_ne_zero h
      have : outerAnnulusIndicator N ‖z‖ = 1 := by
        unfold outerAnnulusIndicator; rw [Set.indicator_of_mem]; · rfl
        exact ⟨by linarith, by linarith⟩
      rw [this, mul_one, ← sq_abs X]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg (abs_nonneg _)).le.trans (hC _)) 2
  have hY : Y ^ 2 ≤ C ^ 2 * innerAnnulusWeight N ‖z‖ := by
    by_cases h : deriv smoothStepDown (-Real.log ‖z‖ / N) = 0
    · simp only [Y, h, abs_zero, zero_mul]; have := innerAnnulusWeight_nonneg N ‖z‖; have := sq_nonneg C; nlinarith
    · obtain ⟨l, u⟩ := mem_Icc_of_deriv_smoothStepDown_ne_zero h
      rw [le_div_iff₀ hN] at l; rw [div_le_iff₀ hN] at u
      have : innerAnnulusWeight N ‖z‖ = 1 / (N ^ 2 * ‖z‖ ^ 2) := by
        unfold innerAnnulusWeight; rw [Set.indicator_of_mem]
        constructor
        · rw [← Real.exp_log hr]; exact Real.exp_le_exp.2 (by linarith)
        · rw [← Real.exp_log hr]; exact Real.exp_le_exp.2 (by linarith)
      rw [this]
      have hd := hC (-Real.log ‖z‖ / N)
      have hd2 : |deriv smoothStepDown (-Real.log ‖z‖ / N)| ^ 2 ≤ C ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hd 2
      have e : Y ^ 2 = |deriv smoothStepDown (-Real.log ‖z‖ / N)| ^ 2 * (1 / (N ^ 2 * ‖z‖ ^ 2)) := by
        simp only [Y]; field_simp
      rw [e]; gcongr
  have hF := norm_fderiv_annularCutoff_le hN hz
  have hXY : ‖fderiv ℝ (annularCutoff N) z‖ ^ 2 ≤ (X + Y) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hF 2
  have := sq_derivAlongReal_add_sq_derivAlongImag_le (f := annularCutoff N) (z := z)
  nlinarith [sq_nonneg (X - Y)]

end AnnularCutoffEstimates
end MonopoleEquations
