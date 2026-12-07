import MonopoleEquations.ExponentialDecay.ExpBoundedDerivatives
import MonopoleEquations.ExponentialDecay.CylinderSliceIntegralBounds
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

lemma isOpen_leftHalfPlane (s : ℝ) : IsOpen (leftHalfPlane s) := isOpen_lt Complex.continuous_re continuous_const

lemma leftHalfPlane_mono {s t : ℝ} (h : s ≤ t) : leftHalfPlane s ⊆ leftHalfPlane t := fun w hw => lt_of_lt_of_le hw h

lemma re_ofReal_add_mul_I (s θ : ℝ) : ((s : ℂ) + θ * Complex.I).re = s := by simp

lemma ofReal_add_mul_I_mem_leftHalfPlane {s t : ℝ} (θ : ℝ) (h : s < t) : (s : ℂ) + θ * Complex.I ∈ leftHalfPlane t := by
  show ((s : ℂ) + θ * Complex.I).re < t
  rw [re_ofReal_add_mul_I]; exact h

lemma re_add_pi_mul_I (w : ℂ) : (w + Real.pi * Complex.I).re = w.re := by simp

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sourceTerm (J Y : E →L[ℝ] E) (b : ℂ → E) (w : ℂ) : E := derivAlongReal b w - J (twistedDerivAlongImag Y b w)

lemma contDiffOn_twistedDerivAlongImag {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) (Y : E →L[ℝ] E) :
    ContDiffOn ℝ ∞ (twistedDerivAlongImag Y f) U :=
  (contDiffOn_fderiv_apply hU hf Complex.I).sub (Y.contDiff.comp_contDiffOn hf)

lemma contDiffOn_sourceTerm {U : Set ℂ} (hU : IsOpen U) {b : ℂ → E} (hb : ContDiffOn ℝ ∞ b U) (J Y : E →L[ℝ] E) :
    ContDiffOn ℝ ∞ (sourceTerm J Y b) U :=
  (contDiffOn_fderiv_apply hU hb 1).sub (J.contDiff.comp_contDiffOn (contDiffOn_twistedDerivAlongImag hU hb Y))

lemma fderiv_continuousLinearMap_comp_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℂ → E} {w : ℂ}
    (hf : DifferentiableAt ℝ f w) (v : ℂ) : fderiv ℝ (fun x => L (f x)) w v = L (fderiv ℝ f w v) := by
  have := (L.hasFDerivAt.comp w hf.hasFDerivAt).fderiv
  simp only [Function.comp_def] at this
  rw [this]; rfl

lemma fderiv_add_apply {f g : ℂ → E} {w : ℂ} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (v : ℂ) :
    fderiv ℝ (fun x => f x + g x) w v = fderiv ℝ f w v + fderiv ℝ g w v := by
  rw [fderiv_fun_add hf hg]; rfl

lemma fderiv_sub_apply {f g : ℂ → E} {w : ℂ} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (v : ℂ) :
    fderiv ℝ (fun x => f x - g x) w v = fderiv ℝ f w v - fderiv ℝ g w v := by
  rw [fderiv_fun_sub hf hg]; rfl

lemma contDiffAt_of_contDiffOn_of_mem {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) {w : ℂ} (hw : w ∈ U) :
    ContDiffAt ℝ ∞ f w := hf.contDiffAt (hU.mem_nhds hw)

lemma derivAlongReal_derivAlongImag_comm {f : ℂ → E} {w : ℂ} (hf : ContDiffAt ℝ ∞ f w) : derivAlongReal (derivAlongImag f) w = derivAlongImag (derivAlongReal f) w := by
  have hf2 : ContDiffAt ℝ 2 f w := hf.of_le (natCast_le_infty 2)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hf2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have e1 : ∀ v u : ℂ, fderiv ℝ (fun x => fderiv ℝ f x v) w u = fderiv ℝ (fderiv ℝ f) w u v := by
    intro v u
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  show fderiv ℝ (fun x => fderiv ℝ f x Complex.I) w 1 = fderiv ℝ (fun x => fderiv ℝ f x 1) w Complex.I
  rw [e1, e1]
  exact hs 1 Complex.I

lemma derivAlongReal_twistedDerivAlongImag_eq {U : Set ℂ} (hU : IsOpen U) {b : ℂ → E} (hb : ContDiffOn ℝ ∞ b U) (J Y : E →L[ℝ] E)
    (hJY : ∀ v, J (Y v) = Y (J v)) :
    ∀ w ∈ U, derivAlongReal (twistedDerivAlongImag Y b) w = J (twistedDerivAlongImag Y (twistedDerivAlongImag Y b) w) + twistedDerivAlongImag Y (sourceTerm J Y b) w := by
  intro w hw
  have hbw := contDiffAt_of_contDiffOn_of_mem hU hb hw
  have hd1 : DifferentiableAt ℝ b w := hbw.differentiableAt (by simp)
  have hdh : DifferentiableAt ℝ (derivAlongImag b) w := (contDiffAt_of_contDiffOn_of_mem hU (contDiffOn_fderiv_apply hU hb Complex.I) hw).differentiableAt (by simp)
  have hdt : DifferentiableAt ℝ (derivAlongReal b) w := (contDiffAt_of_contDiffOn_of_mem hU (contDiffOn_fderiv_apply hU hb 1) hw).differentiableAt (by simp)
  have hβ : DifferentiableAt ℝ (twistedDerivAlongImag Y b) w := (contDiffAt_of_contDiffOn_of_mem hU (contDiffOn_twistedDerivAlongImag hU hb Y) hw).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (sourceTerm J Y b) w := (contDiffAt_of_contDiffOn_of_mem hU (contDiffOn_sourceTerm hU hb J Y) hw).differentiableAt (by simp)
  have hYb : DifferentiableAt ℝ (fun x => Y (b x)) w := Y.differentiableAt.comp w hd1
  have e1 : derivAlongReal (twistedDerivAlongImag Y b) w = derivAlongReal (derivAlongImag b) w - Y (derivAlongReal b w) := by
    show fderiv ℝ (fun x => derivAlongImag b x - Y (b x)) w 1 = _
    rw [fderiv_sub_apply hdh hYb, fderiv_continuousLinearMap_comp_apply Y hd1]; rfl
  have e2 : derivAlongReal b = fun x => J (twistedDerivAlongImag Y b x) + sourceTerm J Y b x := by funext x; simp [sourceTerm]
  have e3 : derivAlongImag (derivAlongReal b) w = J (derivAlongImag (twistedDerivAlongImag Y b) w) + derivAlongImag (sourceTerm J Y b) w := by
    rw [e2]
    show fderiv ℝ (fun x => J (twistedDerivAlongImag Y b x) + sourceTerm J Y b x) w Complex.I = _
    rw [fderiv_add_apply (f := fun x => J (twistedDerivAlongImag Y b x)) (J.differentiableAt.comp w hβ) hg, fderiv_continuousLinearMap_comp_apply J hβ]; rfl
  rw [e1, derivAlongReal_derivAlongImag_comm hbw, e3]
  have e4 : derivAlongReal b w = J (twistedDerivAlongImag Y b w) + sourceTerm J Y b w := by rw [e2]
  rw [e4]
  simp only [twistedDerivAlongImag, map_add, map_sub, hJY]
  abel

lemma isTwistPeriodic_twistedDerivAlongImag {s₁ : ℝ} {b : ℂ → E} (hb : ContDiffOn ℝ ∞ b (leftHalfPlane s₁)) (n Y : E →L[ℝ] E)
    (hnY : ∀ v, n (Y v) = Y (n v)) (hper : IsTwistPeriodic n s₁ b) : IsTwistPeriodic n s₁ (twistedDerivAlongImag Y b) := by
  intro w hw
  have hw' : w + Real.pi * Complex.I ∈ leftHalfPlane s₁ := by
    show (w + Real.pi * Complex.I).re < s₁; rw [re_add_pi_mul_I]; exact hw
  have hev : b =ᶠ[𝓝 w] fun x => n (b (x + Real.pi * Complex.I)) :=
    Filter.eventually_of_mem ((isOpen_leftHalfPlane s₁).mem_nhds hw) fun x hx => hper x hx
  have hd : DifferentiableAt ℝ b (w + Real.pi * Complex.I) :=
    (contDiffAt_of_contDiffOn_of_mem (isOpen_leftHalfPlane s₁) hb hw').differentiableAt (by simp)
  have e1 : derivAlongImag b w = n (derivAlongImag b (w + Real.pi * Complex.I)) := by
    show fderiv ℝ b w Complex.I = _
    rw [hev.fderiv_eq]
    have hd' : DifferentiableAt ℝ (fun x => b (x + Real.pi * Complex.I)) w := by
      have := hd.comp w ((differentiableAt_id).add_const (Real.pi * Complex.I))
      simpa [Function.comp_def] using this
    rw [fderiv_continuousLinearMap_comp_apply n hd', fderiv_comp_add_right]; rfl
  show derivAlongImag b w - Y (b w) = n (derivAlongImag b (w + Real.pi * Complex.I) - Y (b (w + Real.pi * Complex.I)))
  rw [e1, hper w hw, map_sub, hnY]

end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_add_pi_mul_I_of_isTwistPeriodic {s₁ : ℝ} {n : E →L[ℝ] E} (hn : ∀ v w, inner ℝ (n v) (n w) = inner ℝ v w) {f : ℂ → E}
    (hper : IsTwistPeriodic n s₁ f) : ∀ w ∈ leftHalfPlane s₁, ‖f (w + Real.pi * Complex.I)‖ = ‖f w‖ := by
  intro w hw
  rw [hper w hw]
  have h := hn (f (w + Real.pi * Complex.I)) (f (w + Real.pi * Complex.I))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h).symm

end

lemma integrableOn_ball_and_integral_le_of_abs_le {F : ℂ → ℝ} {z₀ : ℂ} {c : ℝ} (hF : ContinuousOn F (ball z₀ 1))
    (hb : ∀ z ∈ ball z₀ 1, |F z| ≤ c) :
    IntegrableOn F (ball z₀ 1) ∧ ∫ z in ball z₀ 1, F z ≤ c * volume.real (ball (0 : ℂ) 1) := by
  have hfin : volume (ball z₀ 1) < ⊤ := measure_ball_lt_top
  have hi : IntegrableOn F (ball z₀ 1) :=
    ⟨hF.aestronglyMeasurable measurableSet_ball, .restrict_of_bounded (C := c) hfin
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => by
        rw [Real.norm_eq_abs]; exact hb z hz))⟩
  refine ⟨hi, ?_⟩
  have := norm_setIntegral_le_of_norm_le_const hfin (f := F) (C := c) fun z hz => by
    rw [Real.norm_eq_abs]; exact hb z hz
  rw [Measure.real, Measure.addHaar_ball_center] at this
  exact (le_abs_self _).trans this

end CylinderHigherDerivBounds
end MonopoleEquations
