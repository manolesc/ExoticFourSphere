import MonopoleEquations.RadialAndCylinderGauges.CircleMeanInequalities
open scoped RealInnerProductSpace ContDiff Topology Interval
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CircleOscillationL2
open PlanarFieldEquations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def sliceCircleMean (G : ℂ → E) (s : ℝ) : E := (2 * Real.pi)⁻¹ • verticalSegmentIntegral G s

lemma circleMean_comp_ofReIm (G : ℂ → E) (s : ℝ) : intervalMean (fun θ => G (ofReIm s θ)) = sliceCircleMean G s := rfl

lemma hasDerivAt_circleMean {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {s : ℝ} (hs : s < s₁) :
    HasDerivAt (sliceCircleMean G) (sliceCircleMean (derivAlongReal G) s) s :=
  (hasDerivAt_verticalSegmentIntegral hG hs).const_smul _

lemma verticalSegmentIntegral_congr {G₁ G₂ : ℂ → E} {s₁ s : ℝ} (h : ∀ w ∈ leftHalfPlane s₁, G₁ w = G₂ w) (hs : s < s₁) :
    verticalSegmentIntegral G₁ s = verticalSegmentIntegral G₂ s :=
  intervalIntegral.integral_congr fun θ _ => h _ (ofReIm_mem_leftHalfPlane hs θ)

def oscillationL2Sq (f : ℂ → E) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (ofReIm s θ) - sliceCircleMean f s‖ ^ 2

def innerSelf (f : ℂ → E) (w : ℂ) : ℝ := ⟪f w, f w⟫
def innerDeriv (f : ℂ → E) (w : ℂ) : ℝ := ⟪f w, derivAlongReal f w⟫
def innerSecondDeriv (f : ℂ → E) (w : ℂ) : ℝ := ⟪derivAlongReal f w, derivAlongReal f w⟫ + ⟪f w, derivAlongReal (derivAlongReal f) w⟫

def oscillationL2SqFormula (f : ℂ → E) (s : ℝ) : ℝ := verticalSegmentIntegral (innerSelf f) s - 2 * Real.pi * ⟪sliceCircleMean f s, sliceCircleMean f s⟫
def derivOscillationL2Sq (f : ℂ → E) (s : ℝ) : ℝ := 2 * verticalSegmentIntegral (innerDeriv f) s - 2 * Real.pi * (2 * ⟪sliceCircleMean f s, sliceCircleMean (derivAlongReal f) s⟫)
def secondDerivOscillationL2Sq (f : ℂ → E) (s : ℝ) : ℝ := 2 * verticalSegmentIntegral (innerSecondDeriv f) s -
  2 * Real.pi * (2 * (⟪sliceCircleMean (derivAlongReal f) s, sliceCircleMean (derivAlongReal f) s⟫ + ⟪sliceCircleMean f s, sliceCircleMean (derivAlongReal (derivAlongReal f)) s⟫))

section
variable {f : ℂ → E} {s₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁))
include hf

lemma oscillationL2Sq_eq_formula {s : ℝ} (hs : s < s₁) : oscillationL2Sq f s = oscillationL2SqFormula f s := by
  have hc := continuous_comp_ofReIm hf.continuousOn hs
  have := intervalIntegral_inner_sub_circleMean hc hc
  simp only [real_inner_self_eq_norm_sq, circleMean_comp_ofReIm] at this
  simp only [oscillationL2Sq, oscillationL2SqFormula, verticalSegmentIntegral, innerSelf, real_inner_self_eq_norm_sq]
  exact this

lemma derivAlongReal_innerSelf {w : ℂ} (hw : w ∈ leftHalfPlane s₁) : derivAlongReal (innerSelf f) w = 2 * innerDeriv f w := by
  show fderiv ℝ (fun w => ⟪f w, f w⟫) w 1 = _
  rw [fderiv_inner_apply ℝ (differentiableAt_of_mem_leftHalfPlane hf hw) (differentiableAt_of_mem_leftHalfPlane hf hw), innerDeriv, real_inner_comm (f w)]
  simp only [derivAlongReal]; ring

lemma derivAlongReal_innerDeriv {w : ℂ} (hw : w ∈ leftHalfPlane s₁) : derivAlongReal (innerDeriv f) w = innerSecondDeriv f w := by
  show fderiv ℝ (fun w => ⟪f w, derivAlongReal f w⟫) w 1 = _
  rw [fderiv_inner_apply ℝ (differentiableAt_of_mem_leftHalfPlane hf hw) (differentiableAt_of_mem_leftHalfPlane (contDiffOn_derivAlongReal hf) hw), innerSecondDeriv]
  simp only [derivAlongReal]; ring

lemma contDiffOn_innerSelf : ContDiffOn ℝ ∞ (innerSelf f) (leftHalfPlane s₁) := hf.inner ℝ hf
lemma contDiffOn_innerDeriv : ContDiffOn ℝ ∞ (innerDeriv f) (leftHalfPlane s₁) := hf.inner ℝ (contDiffOn_derivAlongReal hf)

lemma hasDerivAt_oscillationL2SqFormula {s : ℝ} (hs : s < s₁) : HasDerivAt (oscillationL2SqFormula f) (derivOscillationL2Sq f s) s := by
  have h1 := hasDerivAt_verticalSegmentIntegral (contDiffOn_innerSelf hf) hs
  have h2 := ((hasDerivAt_circleMean hf hs).inner ℝ (hasDerivAt_circleMean hf hs)).const_mul (2 * Real.pi)
  refine (h1.sub h2).congr_deriv ?_
  simp only [derivOscillationL2Sq]
  rw [verticalSegmentIntegral_congr (fun w hw => derivAlongReal_innerSelf hf hw) hs, verticalSegmentIntegral, verticalSegmentIntegral, intervalIntegral.integral_const_mul,
    real_inner_comm (sliceCircleMean (derivAlongReal f) s)]
  ring

lemma hasDerivAt_derivOscillationL2Sq {s : ℝ} (hs : s < s₁) : HasDerivAt (derivOscillationL2Sq f) (secondDerivOscillationL2Sq f s) s := by
  have h1 := (hasDerivAt_verticalSegmentIntegral (contDiffOn_innerDeriv hf) hs).const_mul 2
  have h2 := (((hasDerivAt_circleMean hf hs).inner ℝ (hasDerivAt_circleMean (contDiffOn_derivAlongReal hf) hs)).const_mul 2).const_mul
    (2 * Real.pi)
  refine (h1.sub h2).congr_deriv ?_
  simp only [secondDerivOscillationL2Sq]
  rw [verticalSegmentIntegral_congr (fun w hw => derivAlongReal_innerDeriv hf hw) hs]
  ring

lemma hasDerivAt_oscillationL2Sq {s : ℝ} (hs : s < s₁) : HasDerivAt (oscillationL2Sq f) (derivOscillationL2Sq f s) s := by
  refine (hasDerivAt_oscillationL2SqFormula hf hs).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hs] with x hx
  exact oscillationL2Sq_eq_formula hf hx

lemma deriv_deriv_oscillationL2Sq {s : ℝ} (hs : s < s₁) : deriv (deriv (oscillationL2Sq f)) s = secondDerivOscillationL2Sq f s := by
  have : deriv (oscillationL2Sq f) =ᶠ[𝓝 s] derivOscillationL2Sq f := by
    filter_upwards [Iio_mem_nhds hs] with x hx
    exact (hasDerivAt_oscillationL2Sq hf hx).deriv
  rw [this.deriv_eq]
  exact (hasDerivAt_derivOscillationL2Sq hf hs).deriv

lemma contDiffOn_oscillationL2Sq : ContDiffOn ℝ 2 (oscillationL2Sq f) (Set.Iio s₁) := by
  have a1 : ContDiffOn ℝ (2 : ℕ) (verticalSegmentIntegral (innerSelf f)) (Set.Iio s₁) := contDiffOn_verticalSegmentIntegral 2 (contDiffOn_innerSelf hf)
  have a2 : ContDiffOn ℝ (2 : ℕ) (sliceCircleMean f) (Set.Iio s₁) := (contDiffOn_verticalSegmentIntegral 2 hf).const_smul _
  have : ContDiffOn ℝ (2 : ℕ) (oscillationL2SqFormula f) (Set.Iio s₁) :=
    a1.sub (contDiffOn_const.mul (a2.inner ℝ a2))
  exact this.congr fun s hs => oscillationL2Sq_eq_formula hf hs

end

end CircleOscillationL2
end MonopoleEquations
