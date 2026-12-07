import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LogarithmicCutoffEstimates
open PlanarFieldEquations

theorem mem_puncturedPlane {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 := Set.mem_compl_singleton_iff
theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivAlong_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (fun y => f y + g y) z = derivAlongReal f z + derivAlongReal g z ∧ derivAlongImag (fun y => f y + g y) z = derivAlongImag f z + derivAlongImag g z := by
  simp [derivAlongReal, derivAlongImag, fderiv_fun_add hf hg]

theorem derivAlong_sub {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (fun y => f y - g y) z = derivAlongReal f z - derivAlongReal g z ∧ derivAlongImag (fun y => f y - g y) z = derivAlongImag f z - derivAlongImag g z := by
  simp [derivAlongReal, derivAlongImag, fderiv_fun_sub hf hg]

theorem derivAlong_smul {f : ℂ → ℝ} {g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (fun y => f y • g y) z = derivAlongReal f z • g z + f z • derivAlongReal g z ∧
      derivAlongImag (fun y => f y • g y) z = derivAlongImag f z • g z + f z • derivAlongImag g z := by
  simp [derivAlongReal, derivAlongImag, fderiv_fun_smul hf hg, add_comm]

theorem derivAlong_mul {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (fun y => f y * g y) z = derivAlongReal f z * g z + f z * derivAlongReal g z ∧
      derivAlongImag (fun y => f y * g y) z = derivAlongImag f z * g z + f z * derivAlongImag g z := by
  simp [derivAlongReal, derivAlongImag, fderiv_fun_mul hf hg]; constructor <;> ring

theorem derivAlong_comp {g : ℝ → ℝ} {g' : ℝ} {f : ℂ → ℝ} {z : ℂ} (hg : HasDerivAt g g' (f z))
    (hf : DifferentiableAt ℝ f z) :
    derivAlongReal (fun y => g (f y)) z = g' * derivAlongReal f z ∧ derivAlongImag (fun y => g (f y)) z = g' * derivAlongImag f z := by
  have h := (hg.comp_hasFDerivAt z hf.hasFDerivAt).fderiv
  simp only [derivAlongReal, derivAlongImag]
  rw [show (fun y => g (f y)) = g ∘ f from rfl, h]
  simp

theorem derivAlong_congr_of_eventuallyEq {f g : ℂ → E} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongReal f z = derivAlongReal g z ∧ derivAlongImag f z = derivAlongImag g z := by
  simp [derivAlongReal, derivAlongImag, h.fderiv_eq]

theorem derivAlong_const (a : E) (z : ℂ) : derivAlongReal (fun _ : ℂ => a) z = 0 ∧ derivAlongImag (fun _ : ℂ => a) z = 0 := by
  simp [derivAlongReal, derivAlongImag]

theorem derivAlong_re (z : ℂ) : derivAlongReal (fun y : ℂ => y.re) z = 1 ∧ derivAlongImag (fun y : ℂ => y.re) z = 0 := by
  have h := Complex.reCLM.hasFDerivAt (x := z)
  simp only [derivAlongReal, derivAlongImag]
  rw [show (fun y : ℂ => y.re) = Complex.reCLM from rfl, h.fderiv]
  simp

theorem derivAlong_im (z : ℂ) : derivAlongReal (fun y : ℂ => y.im) z = 0 ∧ derivAlongImag (fun y : ℂ => y.im) z = 1 := by
  have h := Complex.imCLM.hasFDerivAt (x := z)
  simp only [derivAlongReal, derivAlongImag]
  rw [show (fun y : ℂ => y.im) = Complex.imCLM from rfl, h.fderiv]
  simp

theorem contDiff_re : ContDiff ℝ ∞ (fun y : ℂ => y.re) := Complex.reCLM.contDiff
theorem contDiff_im : ContDiff ℝ ∞ (fun y : ℂ => y.im) := Complex.imCLM.contDiff

theorem contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero {F : ℂ → E} {k : WithTop ℕ∞} (hF : ContDiffOn ℝ k F puncturedPlane)
    (h0 : ∀ᶠ z in 𝓝 (0 : ℂ), F z = 0) : ContDiff ℝ k F := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : z = 0
  · subst hz; exact contDiffAt_const.congr_of_eventuallyEq h0
  · exact hF.contDiffAt (isOpen_puncturedPlane.mem_nhds (mem_puncturedPlane.2 hz))

theorem integrable_of_continuousOn_puncturedPlane_of_vanishing {F : ℂ → E} {ε R : ℝ} (hF : ContinuousOn F puncturedPlane) (hε : 0 < ε)
    (h0 : ∀ z ∈ puncturedPlane, ‖z‖ < ε → F z = 0) (hR : ∀ z : ℂ, R < ‖z‖ → F z = 0) : Integrable F := by
  set G := puncturedPlane.indicator F
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z = 0
    · subst hz
      refine continuousAt_const.congr (f := fun _ => (0 : E)) ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) hε] with y hy
      by_cases hy0 : y = 0
      · simp [G, hy0, Set.indicator, puncturedPlane]
      · have : y ∈ puncturedPlane := mem_puncturedPlane.2 hy0
        simp [G, Set.indicator_of_mem this, h0 y this (by simpa using hy)]
    · have hm : puncturedPlane ∈ 𝓝 z := isOpen_puncturedPlane.mem_nhds (mem_puncturedPlane.2 hz)
      have : G =ᶠ[𝓝 z] F := by
        filter_upwards [hm] with y hy; simp [G, Set.indicator_of_mem hy]
      exact ((hF.continuousAt hm).congr this.symm)
  have hs : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => ?_
    have : R < ‖z‖ := by simpa using hz
    by_cases h : z ∈ puncturedPlane
    · simp [G, Set.indicator_of_mem h, hR z this]
    · simp [G, Set.indicator_of_notMem h]
  have hGi := hG.integrable_of_hasCompactSupport (μ := volume) hs
  refine hGi.congr ?_
  have : ∀ᵐ z : ℂ, z ∈ puncturedPlane := by
    rw [ae_iff]; simpa [puncturedPlane] using measure_singleton (μ := (volume : Measure ℂ)) 0
  filter_upwards [this] with z hz; simp [G, Set.indicator_of_mem hz]

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ puncturedPlane := by
  rw [ae_iff]; simpa [puncturedPlane] using measure_singleton (μ := (volume : Measure ℂ)) 0

end

def reImNormSq (z : ℂ) : ℝ := z.re * z.re + z.im * z.im
def logRadialCoord (L : ℝ) (z : ℂ) : ℝ := 2 + Real.log (reImNormSq z) / (2 * L)
def smoothTransitionDeriv : ℝ → ℝ := deriv Real.smoothTransition
def smoothTransitionSecondDeriv : ℝ → ℝ := deriv smoothTransitionDeriv
def logRadialCutoff (L : ℝ) (z : ℂ) : ℝ := if z = 0 then 0 else Real.smoothTransition (logRadialCoord L z)
def logCutoffGradFactor (L : ℝ) (z : ℂ) : ℝ := smoothTransitionDeriv (logRadialCoord L z) / (L * reImNormSq z)
def logCutoffGradRe (L : ℝ) (z : ℂ) : ℝ := logCutoffGradFactor L z * z.re
def logCutoffGradIm (L : ℝ) (z : ℂ) : ℝ := logCutoffGradFactor L z * z.im
def logCutoffSecondDerivTerm (L : ℝ) (z : ℂ) : ℝ := smoothTransitionSecondDeriv (logRadialCoord L z) / (L ^ 2 * reImNormSq z)

theorem reImNormSq_eq (z : ℂ) : reImNormSq z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, reImNormSq]

theorem reImNormSq_pos {z : ℂ} (hz : z ≠ 0) : 0 < reImNormSq z := by
  rw [reImNormSq_eq]; positivity

theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
theorem contDiff_smoothTransitionDeriv : ContDiff ℝ ∞ smoothTransitionDeriv := (contDiff_infty_iff_deriv.mp contDiff_smoothTransition).2
theorem contDiff_smoothTransitionSecondDeriv : ContDiff ℝ ∞ smoothTransitionSecondDeriv := (contDiff_infty_iff_deriv.mp contDiff_smoothTransitionDeriv).2
theorem hasDerivAt_smoothTransition (x : ℝ) : HasDerivAt Real.smoothTransition (smoothTransitionDeriv x) x :=
  ((contDiff_smoothTransition.differentiable (by simp)) x).hasDerivAt
theorem hasDerivAt_smoothTransitionDeriv (x : ℝ) : HasDerivAt smoothTransitionDeriv (smoothTransitionSecondDeriv x) x :=
  ((contDiff_smoothTransitionDeriv.differentiable (by simp)) x).hasDerivAt

theorem smoothTransitionDeriv_eq_zero_of_lt_or_gt {x : ℝ} (hx : x < 0 ∨ 1 < x) : smoothTransitionDeriv x = 0 := by
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    simp [smoothTransitionDeriv, this.deriv_eq]
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_gt_nhds hx).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
    simp [smoothTransitionDeriv, this.deriv_eq]

theorem smoothTransitionSecondDeriv_eq_zero_of_lt_or_gt {x : ℝ} (hx : x < 0 ∨ 1 < x) : smoothTransitionSecondDeriv x = 0 := by
  rcases hx with hx | hx
  · have : smoothTransitionDeriv =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds hx).mono fun y hy => smoothTransitionDeriv_eq_zero_of_lt_or_gt (Or.inl hy)
    simp [smoothTransitionSecondDeriv, this.deriv_eq]
  · have : smoothTransitionDeriv =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_gt_nhds hx).mono fun y hy => smoothTransitionDeriv_eq_zero_of_lt_or_gt (Or.inr hy)
    simp [smoothTransitionSecondDeriv, this.deriv_eq]

theorem exists_abs_smoothTransitionDeriv_le : ∃ B, 0 ≤ B ∧ ∀ x, |smoothTransitionDeriv x| ≤ B ∧ |smoothTransitionSecondDeriv x| ≤ B := by
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_smoothTransitionDeriv.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_smoothTransitionSecondDeriv.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max (max B1 B2) 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have h1 := hB1 x hx; have h2 := hB2 x hx
    simp only [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · have : x < 0 ∨ 1 < x := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx; tauto
    rw [smoothTransitionDeriv_eq_zero_of_lt_or_gt this, smoothTransitionSecondDeriv_eq_zero_of_lt_or_gt this]; simp

theorem contDiff_reImNormSq : ContDiff ℝ ∞ reImNormSq := (contDiff_re.mul contDiff_re).add (contDiff_im.mul contDiff_im)

theorem derivAlong_reImNormSq (z : ℂ) : derivAlongReal reImNormSq z = 2 * z.re ∧ derivAlongImag reImNormSq z = 2 * z.im := by
  have hr := (contDiff_re.differentiable (by simp)) z
  have hi := (contDiff_im.differentiable (by simp)) z
  have h1 := derivAlong_mul hr hr; have h2 := derivAlong_mul hi hi
  have h3 := derivAlong_add (f := fun y : ℂ => y.re * y.re) (g := fun y : ℂ => y.im * y.im) (hr.mul hr) (hi.mul hi)
  simp only [derivAlong_re, derivAlong_im] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [show reImNormSq = fun y => y.re * y.re + y.im * y.im from rfl, h3.1, h1.1, h2.1]; ring
  · rw [show reImNormSq = fun y => y.re * y.re + y.im * y.im from rfl, h3.2, h1.2, h2.2]; ring

theorem contDiffAt_logRadialCoord (L : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (logRadialCoord L) z :=
  contDiffAt_const.add (((Real.contDiffAt_log.2 (reImNormSq_pos hz).ne').comp z contDiff_reImNormSq.contDiffAt).div_const _)

theorem derivAlong_logRadialCoord {L : ℝ} (hL : L ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    derivAlongReal (logRadialCoord L) z = z.re / (L * reImNormSq z) ∧ derivAlongImag (logRadialCoord L) z = z.im / (L * reImNormSq z) := by
  have hn := reImNormSq_pos hz
  have hd : DifferentiableAt ℝ reImNormSq z := contDiff_reImNormSq.contDiffAt.differentiableAt (by simp)
  have hl := derivAlong_comp (Real.hasDerivAt_log hn.ne') hd
  have hld : DifferentiableAt ℝ (fun y => Real.log (reImNormSq y)) z :=
    (Real.differentiableAt_log hn.ne').comp z hd
  have e : logRadialCoord L = fun y => (2 : ℝ) + 1 / (2 * L) * Real.log (reImNormSq y) := by
    funext y; simp only [logRadialCoord]; ring
  have h2 := derivAlong_mul (f := fun _ => 1 / (2 * L)) (g := fun y => Real.log (reImNormSq y))
    (differentiableAt_const _) hld
  have h3 := derivAlong_add (f := fun _ => (2 : ℝ)) (g := fun y => 1 / (2 * L) * Real.log (reImNormSq y))
    (differentiableAt_const _) ((differentiableAt_const _).mul hld)
  rw [e, h3.1, h3.2, h2.1, h2.2, hl.1, hl.2, (derivAlong_reImNormSq z).1, (derivAlong_reImNormSq z).2]
  simp only [derivAlong_const]
  constructor <;> field_simp <;> ring

end LogarithmicCutoffEstimates
end MonopoleEquations
