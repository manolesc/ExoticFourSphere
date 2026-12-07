import MonopoleEquations.RadialAndCylinderGauges.CircleOscillationComplexStructure
open scoped RealInnerProductSpace ContDiff Topology Interval
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CircleOscillationL2
open PlanarFieldEquations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma apply_ofReIm_two_pi {G : ℂ → E} {s₁ : ℝ}
    (hp : ∀ w : ℂ, w.re < s₁ → G (w + 2 * Real.pi * Complex.I) = G w) {s : ℝ} (hs : s < s₁) :
    G (ofReIm s (2 * Real.pi)) = G (ofReIm s 0) := by
  rw [ofReIm_two_pi]; exact hp _ (by rw [ofReIm_re]; exact hs)

lemma apply_ofReIm_add_two_pi {G : ℂ → E} {s₁ : ℝ}
    (hp : ∀ w : ℂ, w.re < s₁ → G (w + 2 * Real.pi * Complex.I) = G w) {s : ℝ} (hs : s < s₁) (θ : ℝ) :
    G (ofReIm s (θ + 2 * Real.pi)) = G (ofReIm s θ) := by
  rw [ofReIm_add_two_pi]; exact hp _ (by rw [ofReIm_re]; exact hs)

lemma hasDerivAt_comp_ofReIm {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {s : ℝ} (hs : s < s₁) (θ : ℝ) :
    HasDerivAt (fun x => G (ofReIm s x)) (derivAlongImag G (ofReIm s θ)) θ :=
  hasDerivAt_comp_ofReIm_im (differentiableAt_of_mem_leftHalfPlane hG (ofReIm_mem_leftHalfPlane hs θ))

lemma circleMean_derivAlongImag_eq_zero {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁))
    (hp : ∀ w : ℂ, w.re < s₁ → G (w + 2 * Real.pi * Complex.I) = G w) {s : ℝ} (hs : s < s₁) :
    sliceCircleMean (derivAlongImag G) s = 0 :=
  circleMean_deriv_eq_zero_of_periodic (hasDerivAt_comp_ofReIm hG hs) (continuous_comp_ofReIm (contDiffOn_derivAlongImag hG).continuousOn hs) (apply_ofReIm_two_pi hp hs)

lemma contDiff_ofReIm (s : ℝ) : ContDiff ℝ ∞ fun θ : ℝ => ofReIm s θ := by
  have : (fun θ : ℝ => ofReIm s θ) = fun θ => (s : ℂ) + θ • Complex.I := by
    funext θ; simp [ofReIm, Complex.real_smul]
  rw [this]; exact contDiff_const.add (contDiff_id.smul contDiff_const)

lemma derivAlongReal_eq_dbar_add (J : E →L[ℝ] E) (f : ℂ → E) (w : ℂ) : derivAlongReal f w = dbar J f w + J (derivAlongImag f w) := by
  simp only [dbar, sub_add_cancel]

lemma contDiffOn_dbar (J : E →L[ℝ] E) {f : ℂ → E} {s₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁)) :
    ContDiffOn ℝ ∞ (dbar J f) (leftHalfPlane s₁) := by
  show ContDiffOn ℝ ∞ (fun z => derivAlongReal f z - J (derivAlongImag f z)) (leftHalfPlane s₁)
  exact (contDiffOn_derivAlongReal hf).sub (J.contDiff.comp_contDiffOn (contDiffOn_derivAlongImag hf))

lemma derivAlongReal_derivAlongReal_eq_dbar_add (J : E →L[ℝ] E) {f : ℂ → E} {s₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁)) {w : ℂ}
    (hw : w ∈ leftHalfPlane s₁) : derivAlongReal (derivAlongReal f) w = derivAlongReal (dbar J f) w + J (derivAlongImag (derivAlongReal f) w) := by
  have h : HasFDerivAt (fun z => derivAlongReal f z - J (derivAlongImag f z))
      (fderiv ℝ (derivAlongReal f) w - J.comp (fderiv ℝ (derivAlongImag f) w)) w :=
    (differentiableAt_of_mem_leftHalfPlane (contDiffOn_derivAlongReal hf) hw).hasFDerivAt.sub (J.hasFDerivAt.comp w (differentiableAt_of_mem_leftHalfPlane (contDiffOn_derivAlongImag hf) hw).hasFDerivAt)
  have e : derivAlongReal (dbar J f) w = derivAlongReal (derivAlongReal f) w - J (derivAlongReal (derivAlongImag f) w) := by
    show fderiv ℝ (fun z => derivAlongReal f z - J (derivAlongImag f z)) w 1 = _
    rw [h.fderiv]; rfl
  rw [e, derivAlongReal_derivAlongImag_comm hf hw, sub_add_cancel]

lemma circleMean_derivAlongReal_eq_circleMean_dbar (J : E →L[ℝ] E) {f : ℂ → E} {s₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁))
    (hper : ∀ w : ℂ, w.re < s₁ → f (w + 2 * Real.pi * Complex.I) = f w) {s : ℝ} (hs : s < s₁) :
    sliceCircleMean (derivAlongReal f) s = sliceCircleMean (dbar J f) s := by
  have e : (fun θ => derivAlongReal f (ofReIm s θ)) = fun θ => dbar J f (ofReIm s θ) + J (derivAlongImag f (ofReIm s θ)) :=
    funext fun θ => derivAlongReal_eq_dbar_add J f _
  have h2 : intervalMean (fun θ => dbar J f (ofReIm s θ) + J (derivAlongImag f (ofReIm s θ))) =
      intervalMean (fun θ => dbar J f (ofReIm s θ)) + J (intervalMean fun θ => derivAlongImag f (ofReIm s θ)) :=
    circleMean_add_continuousLinearMap J (continuous_comp_ofReIm (contDiffOn_dbar J hf).continuousOn hs) (continuous_comp_ofReIm (contDiffOn_derivAlongImag hf).continuousOn hs)
  change intervalMean (fun θ => derivAlongReal f (ofReIm s θ)) = intervalMean (fun θ => dbar J f (ofReIm s θ))
  rw [e, h2]
  change sliceCircleMean (dbar J f) s + J (sliceCircleMean (derivAlongImag f) s) = sliceCircleMean (dbar J f) s
  rw [circleMean_derivAlongImag_eq_zero hf hper hs, map_zero, add_zero]

lemma circleMean_derivAlongReal_derivAlongReal_eq (J : E →L[ℝ] E) {f : ℂ → E} {s₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁))
    (hper : ∀ w : ℂ, w.re < s₁ → f (w + 2 * Real.pi * Complex.I) = f w) {s : ℝ} (hs : s < s₁) :
    sliceCircleMean (derivAlongReal (derivAlongReal f)) s = sliceCircleMean (derivAlongReal (dbar J f)) s := by
  have e : (fun θ => derivAlongReal (derivAlongReal f) (ofReIm s θ)) = fun θ => derivAlongReal (dbar J f) (ofReIm s θ) + J (derivAlongImag (derivAlongReal f) (ofReIm s θ)) :=
    funext fun θ => derivAlongReal_derivAlongReal_eq_dbar_add J hf (ofReIm_mem_leftHalfPlane hs θ)
  have h2 : intervalMean (fun θ => derivAlongReal (dbar J f) (ofReIm s θ) + J (derivAlongImag (derivAlongReal f) (ofReIm s θ))) =
      intervalMean (fun θ => derivAlongReal (dbar J f) (ofReIm s θ)) + J (intervalMean fun θ => derivAlongImag (derivAlongReal f) (ofReIm s θ)) :=
    circleMean_add_continuousLinearMap J (continuous_comp_ofReIm (contDiffOn_derivAlongReal (contDiffOn_dbar J hf)).continuousOn hs)
      (continuous_comp_ofReIm (contDiffOn_derivAlongImag (contDiffOn_derivAlongReal hf)).continuousOn hs)
  change intervalMean (fun θ => derivAlongReal (derivAlongReal f) (ofReIm s θ)) = intervalMean (fun θ => derivAlongReal (dbar J f) (ofReIm s θ))
  rw [e, h2]
  change sliceCircleMean (derivAlongReal (dbar J f)) s + J (sliceCircleMean (derivAlongImag (derivAlongReal f)) s) = sliceCircleMean (derivAlongReal (dbar J f)) s
  rw [circleMean_derivAlongImag_eq_zero (contDiffOn_derivAlongReal hf) (derivAlongReal_add_two_pi_mul_I_of_periodic hper) hs, map_zero, add_zero]

lemma secondDerivOscillationL2Sq_eq_integral_inner {f : ℂ → E} {s₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁)) {s : ℝ} (hs : s < s₁) :
    secondDerivOscillationL2Sq f s = 2 * ((∫ θ in (0 : ℝ)..2 * Real.pi,
        ⟪derivAlongReal f (ofReIm s θ) - sliceCircleMean (derivAlongReal f) s, derivAlongReal f (ofReIm s θ) - sliceCircleMean (derivAlongReal f) s⟫) +
      ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪f (ofReIm s θ) - sliceCircleMean f s, derivAlongReal (derivAlongReal f) (ofReIm s θ) - sliceCircleMean (derivAlongReal (derivAlongReal f)) s⟫) := by
  have cF := continuous_comp_ofReIm hf.continuousOn hs
  have cFt := continuous_comp_ofReIm (contDiffOn_derivAlongReal hf).continuousOn hs
  have cFtt := continuous_comp_ofReIm (contDiffOn_derivAlongReal (contDiffOn_derivAlongReal hf)).continuousOn hs
  have e1 : ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪derivAlongReal f (ofReIm s θ) - sliceCircleMean (derivAlongReal f) s, derivAlongReal f (ofReIm s θ) - sliceCircleMean (derivAlongReal f) s⟫ =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪derivAlongReal f (ofReIm s θ), derivAlongReal f (ofReIm s θ)⟫) -
        2 * Real.pi * ⟪sliceCircleMean (derivAlongReal f) s, sliceCircleMean (derivAlongReal f) s⟫ := intervalIntegral_inner_sub_circleMean cFt cFt
  have e2 : ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪f (ofReIm s θ) - sliceCircleMean f s, derivAlongReal (derivAlongReal f) (ofReIm s θ) - sliceCircleMean (derivAlongReal (derivAlongReal f)) s⟫ =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪f (ofReIm s θ), derivAlongReal (derivAlongReal f) (ofReIm s θ)⟫) -
        2 * Real.pi * ⟪sliceCircleMean f s, sliceCircleMean (derivAlongReal (derivAlongReal f)) s⟫ := intervalIntegral_inner_sub_circleMean cF cFtt
  have e3 : verticalSegmentIntegral (innerSecondDeriv f) s = (∫ θ in (0 : ℝ)..2 * Real.pi, ⟪derivAlongReal f (ofReIm s θ), derivAlongReal f (ofReIm s θ)⟫) +
      ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪f (ofReIm s θ), derivAlongReal (derivAlongReal f) (ofReIm s θ)⟫ :=
    intervalIntegral.integral_add (intervalIntegrable_zero_two_pi_of_continuous (cFt.inner cFt)) (intervalIntegrable_zero_two_pi_of_continuous (cF.inner cFtt))
  simp only [secondDerivOscillationL2Sq]
  rw [e3, e1, e2]
  ring

lemma oscillationL2Sq_le_of_norm_le {f : ℂ → E} {s₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁)) {s : ℝ} (hs : s < s₁) {B : ℝ}
    (hB : ∀ θ, ‖f (ofReIm s θ)‖ ≤ B) : oscillationL2Sq f s ≤ 2 * Real.pi * B ^ 2 := by
  have cF := continuous_comp_ofReIm hf.continuousOn hs
  rw [oscillationL2Sq_eq_formula hf hs]
  have e : verticalSegmentIntegral (innerSelf f) s = ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (ofReIm s θ)‖ ^ 2 :=
    intervalIntegral.integral_congr fun θ _ => real_inner_self_eq_norm_sq _
  have h1 := intervalIntegral_norm_sq_le cF hB
  have h2 := real_inner_self_nonneg (x := sliceCircleMean f s)
  simp only [oscillationL2SqFormula]
  rw [e]
  nlinarith [Real.pi_pos]

theorem oscillationL2Sq_sub_le_secondDerivOscillationL2Sq [FiniteDimensional ℝ E] (hW : PeriodicMeanZeroL2DerivBoundAndSupBound) {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) {f : ℂ → E} {s₁ : ℝ}
    (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁))
    (hper : ∀ w : ℂ, w.re < s₁ → f (w + 2 * Real.pi * Complex.I) = f w) {s : ℝ} (hs : s < s₁)
    {δ B0 B1 : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1) (hb0 : ∀ θ, ‖dbar J f (ofReIm s θ)‖ ≤ B0)
    (hb1 : ∀ θ, ‖derivAlongReal (dbar J f) (ofReIm s θ)‖ ≤ B1) :
    (4 - 4 * δ) * oscillationL2Sq f s - 16 * Real.pi * (9 / (4 * δ) * B0 ^ 2 + 1 / (4 * δ) * B1 ^ 2) ≤ secondDerivOscillationL2Sq f s := by
  have cF := continuous_comp_ofReIm hf.continuousOn hs
  have cFt := continuous_comp_ofReIm (contDiffOn_derivAlongReal hf).continuousOn hs
  have cFtt := continuous_comp_ofReIm (contDiffOn_derivAlongReal (contDiffOn_derivAlongReal hf)).continuousOn hs
  have cFh := continuous_comp_ofReIm (contDiffOn_derivAlongImag hf).continuousOn hs
  have cFth := continuous_comp_ofReIm (contDiffOn_derivAlongImag (contDiffOn_derivAlongReal hf)).continuousOn hs
  have cG := continuous_comp_ofReIm (contDiffOn_dbar J hf).continuousOn hs
  have cGt := continuous_comp_ofReIm (contDiffOn_derivAlongReal (contDiffOn_dbar J hf)).continuousOn hs
  have hcd : ContDiff ℝ 1 (fun θ => f (ofReIm s θ) - sliceCircleMean f s) := by
    have : ContDiff ℝ ∞ (fun θ => f (ofReIm s θ)) := contDiff_iff_contDiffAt.2 fun θ =>
      (hf.contDiffAt ((isOpen_leftHalfPlane s₁).mem_nhds (ofReIm_mem_leftHalfPlane hs θ))).comp θ (contDiff_ofReIm s).contDiffAt
    exact (this.sub contDiff_const).of_le (WithTop.coe_le_coe.2 le_top)
  have hp : ∀ θ, (fun θ => f (ofReIm s θ) - sliceCircleMean f s) (θ + 2 * Real.pi) = (fun θ => f (ofReIm s θ) - sliceCircleMean f s) θ :=
    fun θ => by simp only [apply_ofReIm_add_two_pi hper hs θ]
  have hi : ∫ θ in (0 : ℝ)..2 * Real.pi, f (ofReIm s θ) = (2 * Real.pi) • intervalMean (fun θ => f (ofReIm s θ)) :=
    intervalIntegral_eq_two_pi_smul_circleMean _
  have h0 : ∫ θ in (0 : ℝ)..2 * Real.pi, (fun θ => f (ofReIm s θ) - sliceCircleMean f s) θ = 0 := by
    simp only
    rw [intervalIntegral.integral_sub (cF.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, hi, circleMean_comp_ofReIm, sub_self]
  have hw := (hW E (fun θ => f (ofReIm s θ) - sliceCircleMean f s) hcd hp).1 h0
  have hd : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖deriv (fun θ => f (ofReIm s θ) - sliceCircleMean f s) θ‖ ^ 2 =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖derivAlongImag f (ofReIm s θ)‖ ^ 2 :=
    intervalIntegral.integral_congr fun θ _ => by
      simp only [((hasDerivAt_comp_ofReIm hf hs θ).sub_const (sliceCircleMean f s)).deriv]
  have hwirt : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (ofReIm s θ) - sliceCircleMean f s‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖derivAlongImag f (ofReIm s θ)‖ ^ 2 := hw.trans_eq hd
  have ha : ∀ θ, derivAlongReal f (ofReIm s θ) - sliceCircleMean (derivAlongReal f) s = J (derivAlongImag f (ofReIm s θ)) + (dbar J f (ofReIm s θ) - sliceCircleMean (dbar J f) s) := by
    intro θ; rw [circleMean_derivAlongReal_eq_circleMean_dbar J hf hper hs, derivAlongReal_eq_dbar_add J f]; abel
  have hb : ∀ θ, derivAlongReal (derivAlongReal f) (ofReIm s θ) - sliceCircleMean (derivAlongReal (derivAlongReal f)) s =
      J (derivAlongImag (derivAlongReal f) (ofReIm s θ)) + (derivAlongReal (dbar J f) (ofReIm s θ) - sliceCircleMean (derivAlongReal (dbar J f)) s) := by
    intro θ; rw [circleMean_derivAlongReal_derivAlongReal_eq J hf hper hs, derivAlongReal_derivAlongReal_eq_dbar_add J hf (ofReIm_mem_leftHalfPlane hs θ)]; abel
  have hm0 : ‖sliceCircleMean (dbar J f) s‖ ≤ B0 := norm_circleMean_le hb0
  have hm1 : ‖sliceCircleMean (derivAlongReal (dbar J f)) s‖ ≤ B1 := norm_circleMean_le hb1
  have hg : ∀ θ, ‖dbar J f (ofReIm s θ) - sliceCircleMean (dbar J f) s‖ ≤ 2 * B0 := fun θ =>
    (norm_sub_le _ _).trans (by linarith [hb0 θ])
  have hgt : ∀ θ, ‖derivAlongReal (dbar J f) (ofReIm s θ) - sliceCircleMean (derivAlongReal (dbar J f)) s‖ ≤ 2 * B1 := fun θ =>
    (norm_sub_le _ _).trans (by linarith [hb1 θ])
  rw [secondDerivOscillationL2Sq_eq_integral_inner hf hs]
  exact integral_norm_sq_sub_le_integral_inner_on_circle hJ (fun θ => f (ofReIm s θ) - sliceCircleMean f s) (fun θ => derivAlongImag f (ofReIm s θ))
    (fun θ => derivAlongReal f (ofReIm s θ) - sliceCircleMean (derivAlongReal f) s) (fun θ => derivAlongImag (derivAlongReal f) (ofReIm s θ))
    (fun θ => derivAlongReal (derivAlongReal f) (ofReIm s θ) - sliceCircleMean (derivAlongReal (derivAlongReal f)) s) (fun θ => dbar J f (ofReIm s θ) - sliceCircleMean (dbar J f) s)
    (fun θ => derivAlongReal (dbar J f) (ofReIm s θ) - sliceCircleMean (derivAlongReal (dbar J f)) s)
    (cF.sub continuous_const) cFh (cFt.sub continuous_const) cFth (cFtt.sub continuous_const)
    (cG.sub continuous_const) (cGt.sub continuous_const)
    (fun θ => (hasDerivAt_comp_ofReIm hf hs θ).sub_const _) (fun θ => (hasDerivAt_comp_ofReIm (contDiffOn_derivAlongReal hf) hs θ).sub_const _)
    (by simp only [apply_ofReIm_two_pi hper hs]) (by simp only [apply_ofReIm_two_pi (derivAlongReal_add_two_pi_mul_I_of_periodic hper) hs]) ha hb hwirt hδ hδ2 hg hgt

end CircleOscillationL2
end MonopoleEquations
