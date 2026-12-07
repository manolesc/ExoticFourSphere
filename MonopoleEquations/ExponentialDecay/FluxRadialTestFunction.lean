import MonopoleEquations.ExponentialDecay.FluxRadialSmoothness
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration
open PlanarFieldEquations

def radialTestFunction (ρ L : ℝ) (z : ℂ) : ℝ := annularCutoff ρ L ‖z‖

variable {ρ L : ℝ}

theorem annularCutoff_eq_zero_of_nonneg_of_lt_half (hρ : 0 < ρ) : ∀ r, 0 ≤ r → r < ρ / 2 → annularCutoff ρ L r = 0 := fun _ _ hr => annularCutoff_eq_zero_of_le_half hρ hr.le

theorem differentiable_annularCutoff : Differentiable ℝ (annularCutoff ρ L) := (contDiff_annularCutoff ρ L).differentiable (by simp)

theorem contDiff_radialTestFunction (hρ : 0 < ρ) : ContDiff ℝ ∞ (radialTestFunction ρ L) := contDiff_comp_norm_of_eq_zero_near_zero (contDiff_annularCutoff ρ L) (by positivity) (annularCutoff_eq_zero_of_nonneg_of_lt_half hρ)

theorem fderiv_radialTestFunction_apply_one (hρ : 0 < ρ) (z : ℂ) : fderiv ℝ (radialTestFunction ρ L) z 1 = deriv (annularCutoff ρ L) ‖z‖ * z.re / ‖z‖ :=
  derivAlongReal_comp_norm differentiable_annularCutoff (by positivity) (annularCutoff_eq_zero_of_nonneg_of_lt_half hρ) z

theorem fderiv_radialTestFunction_apply_I (hρ : 0 < ρ) (z : ℂ) : fderiv ℝ (radialTestFunction ρ L) z Complex.I = deriv (annularCutoff ρ L) ‖z‖ * z.im / ‖z‖ :=
  derivAlongImag_comp_norm differentiable_annularCutoff (by positivity) (annularCutoff_eq_zero_of_nonneg_of_lt_half hρ) z

theorem deriv_annularCutoff_eq_zero_of_lt_half (hρ : 0 < ρ) {r : ℝ} (hr : r < ρ / 2) : deriv (annularCutoff ρ L) r = 0 := by
  rw [deriv_annularCutoff, deriv_innerCutoff_eq_zero hρ (Or.inl hr), innerCutoff_eq_zero_of_le_half hρ hr.le]; ring

theorem deriv_annularCutoff_eq_zero_of_add_one_lt {r : ℝ} (hr : L + 1 < r) : deriv (annularCutoff ρ L) r = 0 := by
  rw [deriv_annularCutoff, deriv_outerCutoff_eq_zero (Or.inr hr), outerCutoff_eq_zero_of_add_one_le hr.le]; ring

theorem hasCompactSupport_of_eq_zero_of_lt_norm {E : Type*} [NormedAddCommGroup E] {h : ℂ → E} (R : ℝ) (hR : ∀ z : ℂ, R < ‖z‖ → h z = 0) :
    HasCompactSupport h :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hR z (by simpa using hz)

def fluxIntegrand (ρ L : ℝ) (aT aH : ℂ → ℝ) (z : ℂ) : ℝ := deriv (annularCutoff ρ L) ‖z‖ / ‖z‖ * (z.re * aH z - z.im * aT z)

theorem integral_radialTestFunction_mul_curl_eq_neg [Fact DbarIntegralIdentities] {aT aH : ℂ → ℝ} (hT : ContDiffOn ℝ ∞ aT puncturedPlane) (hH : ContDiffOn ℝ ∞ aH puncturedPlane)
    (hρ : 0 < ρ) :
    Integrable (fun z => radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z)) ∧ Integrable (fluxIntegrand ρ L aT aH) ∧
    ∫ z, radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z) = -∫ z, fluxIntegrand ρ L aT aH z := by
  have hρ2 : (0 : ℝ) < ρ / 2 := by positivity
  have hψ0 : ∀ z : ℂ, ‖z‖ < ρ / 2 → radialTestFunction ρ L z = 0 := fun z hz => annularCutoff_eq_zero_of_le_half hρ hz.le
  have hψ1 : ∀ z : ℂ, L + 1 < ‖z‖ → radialTestFunction ρ L z = 0 := fun z hz => annularCutoff_eq_zero_of_add_one_le hz.le
  have hdT : ContinuousOn (fun z => derivAlongImag aT z) puncturedPlane :=
    (hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply continuousOn_const
  have hdH : ContinuousOn (fun z => derivAlongReal aH z) puncturedPlane :=
    (hH.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply continuousOn_const
  have hF : Integrable (fun z => radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_of_continuousOn_of_eq_zero_near_zero hρ2 ((contDiff_radialTestFunction hρ).continuous.continuousOn.mul (hdH.sub hdT))
        (fun z hz => by simp [hψ0 z hz])
    · exact hasCompactSupport_of_eq_zero_of_lt_norm (L + 1) (fun z hz => by simp [hψ1 z hz])
  have hG : Integrable (fluxIntegrand ρ L aT aH) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hd : Continuous (fun z : ℂ => deriv (annularCutoff ρ L) ‖z‖) :=
        ((contDiff_annularCutoff ρ L).continuous_deriv (by simp)).comp continuous_norm
      refine continuous_of_continuousOn_of_eq_zero_near_zero hρ2 ?_ (fun z hz => by simp [fluxIntegrand, deriv_annularCutoff_eq_zero_of_lt_half hρ hz])
      exact (hd.continuousOn.div continuous_norm.continuousOn (fun z hz => norm_ne_zero_iff.mpr hz)).mul
        ((Complex.continuous_re.continuousOn.mul hH.continuousOn).sub
          (Complex.continuous_im.continuousOn.mul hT.continuousOn))
    · exact hasCompactSupport_of_eq_zero_of_lt_norm (L + 1) (fun z hz => by simp [fluxIntegrand, deriv_annularCutoff_eq_zero_of_add_one_lt hz])
  refine ⟨hF, hG, ?_⟩
  set X : ℂ → ℝ := fun z => radialTestFunction ρ L z * aH z with hX
  set Y : ℂ → ℝ := fun z => -(radialTestFunction ρ L z * aT z) with hY
  have hXv : ∀ z : ℂ, ‖z‖ < ρ / 2 → X z = 0 := fun z hz => by simp [hX, hψ0 z hz]
  have hYv : ∀ z : ℂ, ‖z‖ < ρ / 2 → Y z = 0 := fun z hz => by simp [hY, hψ0 z hz]
  have hXc : ContDiff ℝ 1 X := (contDiff_of_contDiffOn_of_eq_zero_near_zero hρ2 ((contDiff_radialTestFunction hρ).contDiffOn.mul hH) hXv).of_le (by simp)
  have hYc : ContDiff ℝ 1 Y := (contDiff_of_contDiffOn_of_eq_zero_near_zero hρ2 ((contDiff_radialTestFunction hρ).contDiffOn.mul hT).neg hYv).of_le (by simp)
  have hXs : HasCompactSupport X := hasCompactSupport_of_eq_zero_of_lt_norm (L + 1) (fun z hz => by simp [hX, hψ1 z hz])
  have hYs : HasCompactSupport Y := hasCompactSupport_of_eq_zero_of_lt_norm (L + 1) (fun z hz => by simp [hY, hψ1 z hz])
  have h0 := (Fact.out : DbarIntegralIdentities).1 X Y hXc hYc hXs hYs
  have hpt : ∀ z, derivAlongReal X z + derivAlongImag Y z = radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z) + fluxIntegrand ρ L aT aH z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [derivAlongReal, derivAlongImag, fderiv_zero_of_eq_zero_near_zero hρ2 hXv, fderiv_zero_of_eq_zero_near_zero hρ2 hYv, fluxIntegrand, radialTestFunction, norm_zero, div_zero,
        zero_mul, annularCutoff_eq_zero_of_le_half hρ hρ2.le]
      simp
    · have dψ : DifferentiableAt ℝ (radialTestFunction ρ L) z := (contDiff_radialTestFunction hρ).differentiable (by simp) z
      have dH : DifferentiableAt ℝ aH z := (hH.differentiableOn (by simp)).differentiableAt (puncturedPlane_mem_nhds hz)
      have dT : DifferentiableAt ℝ aT z := (hT.differentiableOn (by simp)).differentiableAt (puncturedPlane_mem_nhds hz)
      have e1 : derivAlongReal X z = radialTestFunction ρ L z * derivAlongReal aH z + aH z * fderiv ℝ (radialTestFunction ρ L) z 1 := by
        simp only [derivAlongReal, hX]
        have hd : HasFDerivAt (fun z => radialTestFunction ρ L z * aH z) _ z := dψ.hasFDerivAt.mul dH.hasFDerivAt
        rw [hd.fderiv]; simp
      have e2 : derivAlongImag Y z = -(radialTestFunction ρ L z * derivAlongImag aT z + aT z * fderiv ℝ (radialTestFunction ρ L) z Complex.I) := by
        simp only [derivAlongImag, hY]
        have hd : HasFDerivAt (fun z => -(radialTestFunction ρ L z * aT z)) _ z := (dψ.hasFDerivAt.mul dT.hasFDerivAt).neg
        rw [hd.fderiv]; simp
      rw [e1, e2, fderiv_radialTestFunction_apply_one hρ, fderiv_radialTestFunction_apply_I hρ]
      simp only [fluxIntegrand]; ring
  have : (fun z => derivAlongReal X z + derivAlongImag Y z) = fun z => radialTestFunction ρ L z * (derivAlongReal aH z - derivAlongImag aT z) + fluxIntegrand ρ L aT aH z := funext hpt
  rw [this, integral_add hF hG] at h0
  linarith

theorem integrable_deriv_innerCutoff_div_norm (hρ : 0 < ρ) : Integrable (fun z : ℂ => deriv (innerCutoff ρ) ‖z‖ / ‖z‖) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have hd : Continuous (fun z : ℂ => deriv (innerCutoff ρ) ‖z‖) :=
      ((contDiff_innerCutoff ρ).continuous_deriv (by simp)).comp continuous_norm
    refine continuous_of_continuousOn_of_eq_zero_near_zero (by positivity : (0:ℝ) < ρ / 2) ?_
      (fun z hz => by simp [deriv_innerCutoff_eq_zero hρ (Or.inl hz)])
    exact hd.continuousOn.div continuous_norm.continuousOn (fun z hz => norm_ne_zero_iff.mpr hz)
  · exact hasCompactSupport_of_eq_zero_of_lt_norm ρ (fun z hz => by simp [deriv_innerCutoff_eq_zero hρ (Or.inr (by linarith : 3 * ρ / 4 < ‖z‖))])

theorem integral_deriv_innerCutoff_div_norm (hρ : 0 < ρ) : ∫ z : ℂ, deriv (innerCutoff ρ) ‖z‖ / ‖z‖ = 2 * Real.pi := by
  rw [integral_fun_norm_addHaar volume (fun r => deriv (innerCutoff ρ) r / r)]
  have h1 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • (deriv (innerCutoff ρ) y / y) = 1 := by
    calc ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • (deriv (innerCutoff ρ) y / y)
        = ∫ y in Ioi (0 : ℝ), deriv (innerCutoff ρ) y := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro y hy
          simp only [Complex.finrank_real_complex, smul_eq_mul]
          rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
          field_simp [ne_of_gt (show (0:ℝ) < y from hy)]
      _ = ∫ y in Ioc (0 : ℝ) ρ, deriv (innerCutoff ρ) y := by
          apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
          intro y hy
          exact deriv_innerCutoff_eq_zero hρ (Or.inr (by
            have : ¬ y ≤ ρ := fun h => hy.2 ⟨hy.1, h⟩
            linarith))
      _ = ∫ y in (0 : ℝ)..ρ, deriv (innerCutoff ρ) y := (intervalIntegral.integral_of_le hρ.le).symm
      _ = innerCutoff ρ ρ - innerCutoff ρ 0 := intervalIntegral.integral_deriv_eq_sub
            (fun x _ => (contDiff_innerCutoff ρ).differentiable (by simp) x)
            (((contDiff_innerCutoff ρ).continuous_deriv (by simp)).intervalIntegrable _ _)
      _ = 1 := by rw [innerCutoff_eq_one_of_le hρ (by linarith), innerCutoff_eq_zero_of_le_half hρ (by linarith)]; ring
  rw [h1]
  simp [Measure.real, Complex.finrank_real_complex]

end FluxCutoffIntegration
end MonopoleEquations
