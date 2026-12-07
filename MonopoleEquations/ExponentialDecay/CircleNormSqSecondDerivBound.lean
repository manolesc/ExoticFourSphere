import MonopoleEquations.ExponentialDecay.TwistedInnerIntegralLowerBound
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace VerticalSegmentIntegral
open PlanarFieldEquations

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma derivAlongReal_eq_of_hasDerivAt_horizontal {G : ℂ → F} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {x : ℝ} (hx : x < s₁) (θ : ℝ)
    {v : F} (h : HasDerivAt (fun x : ℝ => G (x + θ * Complex.I)) v x) :
    derivAlongReal G (x + θ * Complex.I) = v := (hasDerivAt_horizontal_derivAlongReal hG hx θ).unique h

lemma derivAlongReal_eq_of_isTwistPeriodic {n : F →L[ℝ] F} {s₁ : ℝ} {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁))
    (hP : IsTwistPeriodic n s₁ f) {z : ℂ} (hz : z ∈ leftHalfPlane s₁) :
    derivAlongReal f z = n (derivAlongReal f (z + Real.pi * Complex.I)) := by
  have e : f =ᶠ[𝓝 z] fun w => n (f (w + Real.pi * Complex.I)) := by
    filter_upwards [(isOpen_leftHalfPlane s₁).mem_nhds hz] with w hw using hP w hw
  have h1 : HasFDerivAt (fun w : ℂ => w + Real.pi * Complex.I) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const _
  have h2 := (differentiableAt_of_mem_leftHalfPlane hf (add_pi_mul_I_mem_leftHalfPlane hz)).hasFDerivAt.comp z h1
  have h3 := n.hasFDerivAt.comp z h2
  rw [ContinuousLinearMap.comp_id] at h3
  unfold derivAlongReal
  rw [(h3.congr_of_eventuallyEq e).fderiv]
  rfl

lemma fderiv_derivAlongImag_one_eq_fderiv_derivAlongReal_I {s₁ : ℝ} {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁)) {z : ℂ} (hz : z ∈ leftHalfPlane s₁) :
    fderiv ℝ (derivAlongImag f) z 1 = fderiv ℝ (derivAlongReal f) z Complex.I := by
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    (differentiableAt_of_mem_leftHalfPlane (hf.fderiv_of_isOpen (isOpen_leftHalfPlane s₁) (m := ∞) (by simp)) hz).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y Complex.I)
      ((fderiv ℝ f z).comp 0 + (fderiv ℝ (fderiv ℝ f) z).flip Complex.I) z :=
    hD.clm_apply (hasFDerivAt_const _ _)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y 1)
      ((fderiv ℝ f z).comp 0 + (fderiv ℝ (fderiv ℝ f) z).flip 1) z :=
    hD.clm_apply (hasFDerivAt_const _ _)
  have hs : IsSymmSndFDerivAt ℝ f z :=
    (hf.contDiffAt ((isOpen_leftHalfPlane s₁).mem_nhds hz)).isSymmSndFDerivAt (by simpa using (by exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
  rw [show derivAlongImag f = fun y => fderiv ℝ f y Complex.I from rfl,
    show derivAlongReal f = fun y => fderiv ℝ f y 1 from rfl, h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hs 1 Complex.I
end

lemma derivAlongReal_derivAlongReal_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J Y : E →L[ℝ] E} {s₁ : ℝ}
    {f ρ : ℂ → E} (hf : ContDiffOn ℝ ∞ f (leftHalfPlane s₁)) (hρ : ContDiffOn ℝ ∞ ρ (leftHalfPlane s₁))
    (heq : ∀ w ∈ leftHalfPlane s₁, derivAlongReal f w = J (twistedDerivAlongImag Y f w) + ρ w) {z : ℂ} (hz : z ∈ leftHalfPlane s₁) :
    derivAlongReal (derivAlongReal f) z = J (derivAlongImag (derivAlongReal f) z - Y (derivAlongReal f z)) + derivAlongReal ρ z := by
  have e : derivAlongReal f =ᶠ[𝓝 z] fun w => J (derivAlongImag f w - Y (f w)) + ρ w := by
    filter_upwards [(isOpen_leftHalfPlane s₁).mem_nhds hz] with w hw using heq w hw
  have hd : HasFDerivAt (fun w => J (derivAlongImag f w - Y (f w)) + ρ w)
      (J.comp (fderiv ℝ (derivAlongImag f) z - Y.comp (fderiv ℝ f z)) + fderiv ℝ ρ z) z :=
    (J.hasFDerivAt.comp z (((differentiableAt_of_mem_leftHalfPlane (contDiffOn_derivAlongImag hf) hz).hasFDerivAt).sub
      (Y.hasFDerivAt.comp z (differentiableAt_of_mem_leftHalfPlane hf hz).hasFDerivAt))).add (differentiableAt_of_mem_leftHalfPlane hρ hz).hasFDerivAt
  have h2 := (hd.congr_of_eventuallyEq e).fderiv
  show fderiv ℝ (derivAlongReal f) z 1 = _
  rw [h2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply]
  rw [fderiv_derivAlongImag_one_eq_fderiv_derivAlongReal_I hf hz]
  rfl

end VerticalSegmentIntegral
open VerticalSegmentIntegral PlanarFieldEquations

theorem circleNormSqSecondDerivBound : CircleNormSqSecondDerivBound := by
  intro E _ _ _ J Y n s₁ f ρ hT hnJ hf hρ hP heq
  have hG₁ : ContDiffOn ℝ ∞ (fun z => ‖f z‖ ^ 2) (leftHalfPlane s₁) := hf.norm_sq ℝ
  have hft := contDiffOn_derivAlongReal hf
  have hG₂ : ContDiffOn ℝ ∞ (fun z => 2 * ⟪f z, derivAlongReal f z⟫) (leftHalfPlane s₁) :=
    contDiffOn_const.mul (hf.inner ℝ hft)
  have hn2 : sliceSqNormIntegral f = verticalSegmentIntegral (fun z => ‖f z‖ ^ 2) := rfl
  have hd1 : ∀ x < s₁, HasDerivAt (sliceSqNormIntegral f) (verticalSegmentIntegral (fun z => 2 * ⟪f z, derivAlongReal f z⟫) x) x := by
    intro x hx
    rw [hn2]
    have e : verticalSegmentIntegral (derivAlongReal fun z => ‖f z‖ ^ 2) x = verticalSegmentIntegral (fun z => 2 * ⟪f z, derivAlongReal f z⟫) x := by
      unfold verticalSegmentIntegral; congr 1; funext θ
      exact derivAlongReal_eq_of_hasDerivAt_horizontal hG₁ hx θ (hasDerivAt_horizontal_derivAlongReal hf hx θ).norm_sq
    exact e ▸ hasDerivAt_verticalSegmentIntegral hG₁ hx
  have hd2 : ∀ s < s₁, deriv (deriv (sliceSqNormIntegral f)) s = verticalSegmentIntegral (derivAlongReal fun z => 2 * ⟪f z, derivAlongReal f z⟫) s := by
    intro s hs
    have e : deriv (sliceSqNormIntegral f) =ᶠ[𝓝 s] verticalSegmentIntegral (fun z => 2 * ⟪f z, derivAlongReal f z⟫) := by
      filter_upwards [Iio_mem_nhds hs] with x hx using (hd1 x hx).deriv
    rw [e.deriv_eq]; exact (hasDerivAt_verticalSegmentIntegral hG₂ hs).deriv
  refine ⟨?_, fun s hs => ⟨?_, ?_⟩⟩
  · rw [hn2]; exact_mod_cast contDiffOn_verticalSegmentIntegral 2 hG₁
  · rw [(hd1 s hs).deriv]
    unfold verticalSegmentIntegral
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_two]
    have := integral_inner_le_sqrt_mul_sqrt (continuous_comp_vertical_line hf.continuousOn hs) (continuous_comp_vertical_line hft.continuousOn hs)
    unfold sliceSqNormIntegral
    linarith
  · rw [hd2 s hs]
    have hpt : ∀ θ : ℝ, derivAlongReal (fun z => 2 * ⟪f z, derivAlongReal f z⟫) (s + θ * Complex.I) =
        2 * (⟪f (s + θ * Complex.I), J (derivAlongImag (derivAlongReal f) (s + θ * Complex.I) - Y (derivAlongReal f (s + θ * Complex.I))) +
          derivAlongReal ρ (s + θ * Complex.I)⟫ + ⟪derivAlongReal f (s + θ * Complex.I), derivAlongReal f (s + θ * Complex.I)⟫) := by
      intro θ
      rw [derivAlongReal_eq_of_hasDerivAt_horizontal hG₂ hs θ ((HasDerivAt.inner ℝ (hasDerivAt_horizontal_derivAlongReal hf hs θ)
        (hasDerivAt_horizontal_derivAlongReal hft hs θ)).const_mul 2), derivAlongReal_derivAlongReal_eq hf hρ heq (add_mul_I_mem_leftHalfPlane hs θ)]
    have pu : f (s + (0 : ℝ) * Complex.I) = n (f (s + Real.pi * Complex.I)) := by
      simpa using hP _ (add_mul_I_mem_leftHalfPlane hs 0)
    have ph : derivAlongReal f (s + (0 : ℝ) * Complex.I) = n (derivAlongReal f (s + Real.pi * Complex.I)) := by
      simpa using derivAlongReal_eq_of_isTwistPeriodic hf hP (add_mul_I_mem_leftHalfPlane hs 0)
    have := le_integral_inner_twist_of_isCompatibleTwist hT hnJ (u := fun θ : ℝ => f (s + θ * Complex.I))
      (u' := fun θ : ℝ => derivAlongImag f (s + θ * Complex.I)) (h := fun θ : ℝ => derivAlongReal f (s + θ * Complex.I))
      (h' := fun θ : ℝ => derivAlongImag (derivAlongReal f) (s + θ * Complex.I))
      (g := fun θ : ℝ => twistedDerivAlongImag Y f (s + θ * Complex.I)) (r := fun θ : ℝ => ρ (s + θ * Complex.I))
      (rs := fun θ : ℝ => derivAlongReal ρ (s + θ * Complex.I))
      (continuous_comp_vertical_line hf.continuousOn hs) (continuous_comp_vertical_line (contDiffOn_derivAlongImag hf).continuousOn hs)
      (continuous_comp_vertical_line hft.continuousOn hs) (continuous_comp_vertical_line (contDiffOn_derivAlongImag hft).continuousOn hs)
      (continuous_comp_vertical_line hρ.continuousOn hs) (continuous_comp_vertical_line (contDiffOn_derivAlongReal hρ).continuousOn hs)
      (hasDerivAt_vertical_derivAlongImag hf hs) (hasDerivAt_vertical_derivAlongImag hft hs) pu ph (fun θ => rfl)
      (fun θ => heq _ (add_mul_I_mem_leftHalfPlane hs θ))
    refine le_of_le_of_eq this ?_
    unfold verticalSegmentIntegral; congr 1; funext θ; exact (hpt θ).symm

instance instFactCircleNormSqSecondDerivBound : Fact CircleNormSqSecondDerivBound := ⟨circleNormSqSecondDerivBound⟩

end MonopoleEquations
