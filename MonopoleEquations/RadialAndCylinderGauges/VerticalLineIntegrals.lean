import MonopoleEquations.RadialAndCylinderGauges.VerticalLineDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff Topology ComplexConjugate
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderGaugePullback
open PlanarFieldEquations

theorem hasDerivAt_horizontal_line (s θ : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) + θ * Complex.I) 1 s := by
  have := (hasDerivAt_id s).ofReal_comp.add_const ((θ : ℂ) * Complex.I)
  simpa using this

theorem hasDerivAt_integral_vertical_line {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..Real.pi, F ((s : ℂ) + θ * Complex.I))
      (∫ θ in (0 : ℝ)..Real.pi, fderiv ℝ F ((s₀ : ℂ) + θ * Complex.I) 1) s₀ := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by simp)
  have hFc : Continuous F := hF.continuous
  have hcont : Continuous (fun p : ℂ => fderiv ℝ F p 1) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, hB⟩ : ∃ B, ∀ p ∈ (closedBall s₀ 1 ×ˢ Set.uIcc 0 Real.pi : Set (ℝ × ℝ)),
      ‖fderiv ℝ F ((p.1 : ℂ) + p.2 * Complex.I) 1‖ ≤ B :=
    ((isCompact_closedBall s₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
      ((hcont.comp (by fun_prop)).continuousOn)
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0)
    (b := Real.pi) (𝕜 := ℝ) (F := fun (s : ℝ) (θ : ℝ) => F ((s : ℂ) + θ * Complex.I))
    (F' := fun (s : ℝ) (θ : ℝ) => fderiv ℝ F ((s : ℂ) + θ * Complex.I) 1) (x₀ := s₀) (bound := fun _ => B)
    (s := ball s₀ 1) (ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (Continuous.aestronglyMeasurable (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((hcont.comp (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun θ hθ s hs => hB (s, θ) ⟨ball_subset_closedBall hs, Set.uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ s _ => (hF1 _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_horizontal_line s θ))
  exact this.2

theorem integral_derivAlongImag_vertical_line {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (s : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, derivAlongImag F ((s : ℂ) + θ * Complex.I) =
      F ((s : ℂ) + Real.pi * Complex.I) - F s := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by simp)
  have hcont : Continuous (fun p : ℂ => derivAlongImag F p) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_comp_vertical_line hF1 s θ)
    (Continuous.intervalIntegrable (hcont.comp (by fun_prop)) _ _)]
  simp

theorem fderiv_fderiv_mul_conj {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (e v w : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ u w e * conj (u w)) w v =
      fderiv ℝ (fderiv ℝ u) w v e * conj (u w) + fderiv ℝ u w e * conj (fderiv ℝ u w v) := by
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hfd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h1 : HasFDerivAt (fun w => fderiv ℝ u w e)
      ((ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ u) w)) w :=
    (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp w (hfd w).hasFDerivAt
  have h2 : HasFDerivAt (fun w => conj (u w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u w)) w :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w (hud w).hasFDerivAt
  have h3 : HasFDerivAt (fun w => fderiv ℝ u w e * conj (u w))
      (fderiv ℝ u w e • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u w)) +
        conj (u w) • ((ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ u) w))) w := h1.mul h2
  rw [h3.fderiv]
  simp [smul_eq_mul]
  ring

theorem integral_derivAlongImag_mul_conj_eq {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (hper : ∀ w, u (w + Real.pi * Complex.I) = u w)
    (αs αθ : ℂ → ℝ) (hdt : ∀ w, derivAlongReal u w = u w * (αs w * Complex.I))
    (hdh : ∀ w, derivAlongImag u w = u w * (αθ w * Complex.I)) (s s' : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, derivAlongImag u ((s : ℂ) + θ * Complex.I) * conj (u ((s : ℂ) + θ * Complex.I)) =
      ∫ θ in (0 : ℝ)..Real.pi, derivAlongImag u ((s' : ℂ) + θ * Complex.I) * conj (u ((s' : ℂ) + θ * Complex.I)) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m := ∞) (by simp)
  have hconj : ContDiff ℝ ∞ (fun w => conj (u w)) := Complex.conjCLE.contDiff.comp hu
  have hFθ : ContDiff ℝ ∞ (fun w => derivAlongImag u w * conj (u w)) :=
    (hfd.clm_apply contDiff_const).mul hconj
  have hFs : ContDiff ℝ ∞ (fun w => derivAlongReal u w * conj (u w)) :=
    (hfd.clm_apply contDiff_const).mul hconj
  have hsym : ∀ w, IsSymmSndFDerivAt ℝ u w := fun w => hu.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have key : ∀ w, fderiv ℝ (fun w => derivAlongImag u w * conj (u w)) w 1 =
      derivAlongImag (fun w => derivAlongReal u w * conj (u w)) w := by
    intro w
    have e1 := fderiv_fderiv_mul_conj hu Complex.I 1 w
    have e2 := fderiv_fderiv_mul_conj hu 1 Complex.I w
    simp only [derivAlongImag, derivAlongReal] at e1 e2 ⊢
    rw [e1, e2, hsym w 1 Complex.I]
    have a1 := hdt w
    have a2 := hdh w
    simp only [derivAlongImag, derivAlongReal] at a1 a2
    rw [a1, a2]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hperS : ∀ w, derivAlongReal u (w + Real.pi * Complex.I) * conj (u (w + Real.pi * Complex.I)) =
      derivAlongReal u w * conj (u w) := by
    intro w
    have hfun : (fun x => u (x + Real.pi * Complex.I)) = u := funext hper
    have : fderiv ℝ u w = fderiv ℝ u (w + Real.pi * Complex.I) := by
      conv_lhs => rw [← hfun]
      exact fderiv_comp_add_right _
    simp only [derivAlongReal, ← this, hper]
  have hD : ∀ s₀ : ℝ, HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..Real.pi,
      derivAlongImag u ((s : ℂ) + θ * Complex.I) * conj (u ((s : ℂ) + θ * Complex.I))) 0 s₀ := by
    intro s₀
    have h := hasDerivAt_integral_vertical_line hFθ s₀
    refine h.congr_deriv ?_
    simp only [key]
    rw [integral_derivAlongImag_vertical_line hFs s₀, hperS]
    simp
  exact is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt) (fun x => (hD x).deriv) s s'

end CylinderGaugePullback
end MonopoleEquations
