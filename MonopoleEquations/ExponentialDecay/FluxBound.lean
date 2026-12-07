import MonopoleEquations.ExponentialDecay.FluxIntegrandBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration
open PlanarFieldEquations

theorem two_pi_mul_abs_flux_le_add_error [Fact DbarIntegralIdentities] {aT aH g : ℂ → ℝ} {y B Ct K ρ L : ℝ} (hK : ∀ x, |deriv smoothTransition x| ≤ K) (hK0 : 0 ≤ K)
    (hCt : 0 ≤ Ct) (hT : ContDiffOn ℝ ∞ aT puncturedPlane) (hH : ContDiffOn ℝ ∞ aH puncturedPlane)
    (htip : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 →
      |aT z - z.im / ‖z‖ ^ 2 * y| + |aH z + z.re / ‖z‖ ^ 2 * y| ≤ Ct * ‖z‖ ^ (1 / 10 : ℝ) / ‖z‖)
    (hfar : IntegrableOn (fun z => |aT z| + |aH z|) {z : ℂ | 1 ≤ ‖z‖})
    (hg : IntegrableOn g puncturedPlane) (hgB : ∫ z in puncturedPlane, g z ≤ B)
    (hF : ∀ z ∈ puncturedPlane, |derivAlongReal aH z - derivAlongImag aT z| ≤ g z) (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hL : 1 ≤ L) :
    2 * Real.pi * |y| ≤ B + 4 * K / ρ * (Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ)) * (ρ ^ 2 * Real.pi) +
      K * ∫ z in {z : ℂ | L ≤ ‖z‖}, (|aT z| + |aH z|) := by
  obtain ⟨hIF, hIG, heq⟩ := integral_radialTestFunction_mul_curl_eq_neg (L := L) hT hH hρ
  have h1 : |∫ z, radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z)| ≤ B := by
    have e : ∫ z, radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z) = ∫ z in puncturedPlane, radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z) := by
      simp only [puncturedPlane, restrict_compl_singleton]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hg ?_).trans hgB
    refine ae_restrict_of_forall_mem isOpen_compl_singleton.measurableSet (fun z hz => ?_)
    have hm : 0 ≤ radialTestFunction ρ L z ∧ radialTestFunction ρ L z ≤ 1 := annularCutoff_mem_Icc ρ L ‖z‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm.1]
    calc radialTestFunction ρ L z * |derivAlongReal aH z - derivAlongImag aT z| ≤ 1 * g z :=
          mul_le_mul hm.2 (hF z hz) (abs_nonneg _) zero_le_one
      _ = g z := one_mul _
  set c := 4 * K / ρ * (Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ)) with hc
  set H : ℂ → ℝ := fun z => fluxIntegrand ρ L aT aH z + y * (deriv (innerCutoff ρ) ‖z‖ / ‖z‖) with hH'
  have hIR := (integrable_deriv_innerCutoff_div_norm hρ).const_mul y
  have hIH : Integrable H := hIG.add hIR
  have hGH : ∫ z, fluxIntegrand ρ L aT aH z = (∫ z, H z) - y * (2 * Real.pi) := by
    rw [hH', integral_add hIG hIR, integral_const_mul, integral_deriv_innerCutoff_div_norm hρ]; ring
  have hmL : MeasurableSet {z : ℂ | L ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
  have hb1 : Integrable ((ball (0 : ℂ) ρ).indicator (fun _ => c)) :=
    (integrableOn_const (measure_ball_lt_top (μ := volume)).ne).integrable_indicator measurableSet_ball
  have hi : IntegrableOn (fun z => K * (|aT z| + |aH z|)) {z : ℂ | L ≤ ‖z‖} :=
    (hfar.mono_set (fun z (hz : L ≤ ‖z‖) => (show (1:ℝ) ≤ ‖z‖ by linarith))).const_mul K
  have hb2 : Integrable ({z : ℂ | L ≤ ‖z‖}.indicator (fun z => K * (|aT z| + |aH z|))) :=
    hi.integrable_indicator hmL
  have h2 : |∫ z, H z| ≤ c * (ρ ^ 2 * Real.pi) + K * ∫ z in {z : ℂ | L ≤ ‖z‖}, (|aT z| + |aH z|) := by
    calc |∫ z, H z| ≤ ∫ z, |H z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, ((ball (0 : ℂ) ρ).indicator (fun _ => c) z +
            {z : ℂ | L ≤ ‖z‖}.indicator (fun z => K * (|aT z| + |aH z|)) z) :=
          integral_mono hIH.abs (hb1.add hb2) (fun z => abs_fluxIntegrand_le hK hK0 hCt htip hρ hρ2 hL z)
      _ = c * (ρ ^ 2 * Real.pi) + K * ∫ z in {z : ℂ | L ≤ ‖z‖}, (|aT z| + |aH z|) := by
          rw [integral_add hb1 hb2, integral_indicator_const _ measurableSet_ball, integral_indicator hmL,
            integral_const_mul]
          simp [Measure.real, hρ.le]
          ring
  have h3 : y * (2 * Real.pi) = (∫ z, radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z)) + ∫ z, H z := by
    rw [heq, hGH]; ring
  have h4 : |y * (2 * Real.pi)| = 2 * Real.pi * |y| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]; ring
  rw [← h4, h3]
  calc _ ≤ |∫ z, radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z)| + |∫ z, H z| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem two_pi_mul_abs_flux_le [Fact DbarIntegralIdentities] {aT aH g : ℂ → ℝ} {y B Ct : ℝ} (hCt : 0 ≤ Ct)
    (hT : ContDiffOn ℝ ∞ aT puncturedPlane) (hH : ContDiffOn ℝ ∞ aH puncturedPlane)
    (htip : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 →
      |aT z - z.im / ‖z‖ ^ 2 * y| + |aH z + z.re / ‖z‖ ^ 2 * y| ≤ Ct * ‖z‖ ^ (1 / 10 : ℝ) / ‖z‖)
    (hfar : IntegrableOn (fun z => |aT z| + |aH z|) {z : ℂ | 1 ≤ ‖z‖})
    (hg : IntegrableOn g puncturedPlane) (hgB : ∫ z in puncturedPlane, g z ≤ B)
    (hF : ∀ z ∈ puncturedPlane, |derivAlongReal aH z - derivAlongImag aT z| ≤ g z) : 2 * Real.pi * |y| ≤ B := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_deriv_smoothTransition_le
  have hT0 : Tendsto (fun L : ℝ => ∫ z in {z : ℂ | L ≤ ‖z‖}, (|aT z| + |aH z|)) atTop (𝓝 0) := by
    have := tendsto_setIntegral_of_antitone (μ := volume) (s := fun L : ℝ => {z : ℂ | L ≤ ‖z‖})
      (f := fun z => |aT z| + |aH z|) (fun L => measurableSet_le measurable_const measurable_norm)
      (fun L₁ L₂ h z (hz : L₂ ≤ ‖z‖) => (show L₁ ≤ ‖z‖ by linarith)) ⟨1, hfar⟩
    have e : (⋂ L : ℝ, {z : ℂ | L ≤ ‖z‖}) = ∅ := by
      ext z; simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact ⟨‖z‖ + 1, by linarith⟩
    rwa [e, Measure.restrict_empty, integral_zero_measure] at this
  have hr0 : Tendsto (fun ρ : ℝ => ρ ^ (1 / 10 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 10 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hρl : Tendsto (fun ρ : ℝ => 4 * K / ρ * (Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ)) * (ρ ^ 2 * Real.pi))
      (𝓝[>] 0) (𝓝 0) := by
    have h := hr0.const_mul (8 * K * Ct * Real.pi)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    field_simp
    ring
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨ρ, ⟨hρa, hρb⟩, hρc⟩ := ((hρl.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε / 2))).and
    ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds) |>.and
    self_mem_nhdsWithin).exists
  have hTK := hT0.const_mul K
  rw [mul_zero] at hTK
  obtain ⟨L, hLa, hLb⟩ := ((hTK.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε / 2))).and
    (eventually_ge_atTop 1)).exists
  have := two_pi_mul_abs_flux_le_add_error hK hK0 hCt hT hH htip hfar hg hgB hF (hρc : (0:ℝ) < ρ) hρb.le hLb
  linarith

end FluxCutoffIntegration
end MonopoleEquations
