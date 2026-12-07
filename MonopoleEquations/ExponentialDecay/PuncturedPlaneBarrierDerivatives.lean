import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneBarrier
open PlanarFieldEquations

theorem fderiv_fderiv_apply_nonpos_of_isLocalMax (F : ℂ → ℝ) (z v : ℂ) (hd : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ F x)
    (hg : DifferentiableAt ℝ (fun x => fderiv ℝ F x v) z) (hm : IsLocalMax F z) :
    fderiv ℝ (fun x => fderiv ℝ F x v) z v ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set D := fderiv ℝ (fun x => fderiv ℝ F x v) z v with hD
  let ln : ℝ → ℂ := fun t => z + t • v
  have hln : ∀ t, HasDerivAt ln v t := fun t => by
    simpa [ln] using ((hasDerivAt_id t).smul_const v).const_add z
  have hln0 : ln 0 = z := by simp [ln]
  have hcont : Tendsto ln (𝓝 0) (𝓝 z) := by
    have := (hln 0).continuousAt.tendsto
    rwa [hln0] at this
  let φ : ℝ → ℝ := fun t => F (ln t)
  let g : ℝ → ℝ := fun t => fderiv ℝ F (ln t) v
  have hg0 : g 0 = 0 := by
    simp only [g, hln0]
    rw [hm.fderiv_eq_zero]; simp
  have hgd : HasDerivAt g D 0 := by
    have h1 : HasFDerivAt (fun x => fderiv ℝ F x v) (fderiv ℝ (fun x => fderiv ℝ F x v) z) (ln 0) := by
      rw [hln0]; exact hg.hasFDerivAt
    exact h1.comp_hasDerivAt 0 (hln 0)
  have hsl : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope g 0 t :=
    (hasDerivAt_iff_tendsto_slope.1 hgd).eventually (lt_mem_nhds hpos)
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (ln t) := hcont.eventually hd
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), F (ln t) ≤ F z := hcont.eventually hm
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < slope g 0 t := eventually_nhdsWithin_iff.1 hsl
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  have hmem : ∀ t : ℝ, 0 ≤ t → t < ε → dist t 0 < ε := fun t h0 h1 => by
    simpa [Real.dist_eq, abs_of_nonneg h0] using h1
  have hder : ∀ t : ℝ, 0 ≤ t → t < ε → HasDerivAt φ (g t) t := fun t h0 h1 =>
    (hall (hmem t h0 h1)).1.hasFDerivAt.comp_hasDerivAt t (hln t)
  have ht0 : (0 : ℝ) < ε / 2 := by positivity
  have ht1 : ε / 2 < ε := by linarith
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ g ht0
    (fun t ht => (hder t ht.1 (lt_of_le_of_lt ht.2 ht1)).continuousAt.continuousWithinAt)
    (fun t ht => hder t ht.1.le (ht.2.trans ht1))
  have hcpos : 0 < g c := by
    have h := (hall (hmem c hc.1.le (hc.2.trans ht1))).2.2 hc.1.ne'
    rw [slope_def_field, hg0] at h
    have h2 := hc.1
    have : 0 < (g c - 0) / (c - 0) := h
    simp only [sub_zero] at this
    exact (div_pos_iff_of_pos_right h2).1 this
  have hφ : φ (ε / 2) ≤ φ 0 := by
    have := (hall (hmem (ε / 2) ht0.le ht1)).2.1
    simpa [φ, hln0] using this
  rw [hce] at hcpos
  have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hφ) (by linarith : (0 : ℝ) ≤ ε / 2 - 0)
  linarith

def expBarrier (l : ℝ) (z : ℂ) : ℝ := Real.exp (l * z.re)
def normSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2
def logBarrier (z : ℂ) : ℝ := Real.log (normSq z)
def logBarrierDerivRe (z : ℂ) : ℝ := 2 * z.re / normSq z
def logBarrierDerivIm (z : ℂ) : ℝ := 2 * z.im / normSq z

theorem normSq_eq (z : ℂ) : normSq z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, normSq]; ring
theorem normSq_pos {z : ℂ} (hz : z ≠ 0) : 0 < normSq z := by
  rw [normSq_eq]; have := norm_pos_iff.2 hz; positivity

theorem hasFDerivAt_re (z : ℂ) : HasFDerivAt (fun x : ℂ => x.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
theorem hasFDerivAt_im (z : ℂ) : HasFDerivAt (fun x : ℂ => x.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt

theorem hasFDerivAt_expBarrier (l : ℝ) (z : ℂ) : HasFDerivAt (expBarrier l) ((l * expBarrier l z) • Complex.reCLM) z := by
  have h : HasFDerivAt (expBarrier l) _ z := ((hasFDerivAt_re z).const_mul l).exp
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [smul_apply, Complex.reCLM_apply, smul_eq_mul, expBarrier]
  ring

theorem hasFDerivAt_normSq (z : ℂ) : HasFDerivAt normSq ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have h : HasFDerivAt normSq _ z := ((hasFDerivAt_re z).pow 2).add ((hasFDerivAt_im z).pow 2)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  norm_num

theorem hasFDerivAt_logBarrier {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt logBarrier (logBarrierDerivRe z • Complex.reCLM + logBarrierDerivIm z • Complex.imCLM) z := by
  have h : HasFDerivAt logBarrier _ z := (hasFDerivAt_normSq z).log (normSq_pos hz).ne'
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have := (normSq_pos hz).ne'
  simp only [add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, logBarrierDerivRe, logBarrierDerivIm]
  field_simp

theorem hasFDerivAt_inv_normSq {z : ℂ} (hz : z ≠ 0) : HasFDerivAt (fun x => (normSq x)⁻¹)
    ((-(2 * z.re) / normSq z ^ 2) • Complex.reCLM + (-(2 * z.im) / normSq z ^ 2) • Complex.imCLM) z := by
  have h := (hasDerivAt_inv (normSq_pos hz).ne').comp_hasFDerivAt z (hasFDerivAt_normSq z)
  have h' : HasFDerivAt (fun x => (normSq x)⁻¹) _ z := h
  refine h'.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have := (normSq_pos hz).ne'
  simp only [add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  field_simp
  ring

theorem hasFDerivAt_logBarrierDerivRe {z : ℂ} (hz : z ≠ 0) : HasFDerivAt logBarrierDerivRe
    ((2 / normSq z - 4 * z.re ^ 2 / normSq z ^ 2) • Complex.reCLM +
      (-(4 * z.re * z.im) / normSq z ^ 2) • Complex.imCLM) z := by
  have h := ((hasFDerivAt_re z).const_mul 2).mul (hasFDerivAt_inv_normSq hz)
  have he : logBarrierDerivRe = fun x => 2 * x.re * (normSq x)⁻¹ := by funext x; simp [logBarrierDerivRe, div_eq_mul_inv]
  rw [he]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have := (normSq_pos hz).ne'
  simp only [add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  field_simp
  ring

theorem hasFDerivAt_logBarrierDerivIm {z : ℂ} (hz : z ≠ 0) : HasFDerivAt logBarrierDerivIm
    ((-(4 * z.re * z.im) / normSq z ^ 2) • Complex.reCLM +
      (2 / normSq z - 4 * z.im ^ 2 / normSq z ^ 2) • Complex.imCLM) z := by
  have h := ((hasFDerivAt_im z).const_mul 2).mul (hasFDerivAt_inv_normSq hz)
  have he : logBarrierDerivIm = fun x => 2 * x.im * (normSq x)⁻¹ := by funext x; simp [logBarrierDerivIm, div_eq_mul_inv]
  rw [he]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have := (normSq_pos hz).ne'
  simp only [add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  field_simp
  ring
end PuncturedPlaneBarrier
end MonopoleEquations
