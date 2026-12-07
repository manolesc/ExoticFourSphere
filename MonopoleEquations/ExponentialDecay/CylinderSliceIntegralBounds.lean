import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sliceSqNormIntegral_le_of_norm_le (f : ℂ → E) (s c : ℝ) (h : ∀ θ : ℝ, ‖f (s + θ * Complex.I)‖ ≤ c) :
    sliceSqNormIntegral f s ≤ c ^ 2 * Real.pi := by
  have h1 : ‖sliceSqNormIntegral f s‖ ≤ c ^ 2 * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h θ) 2
  rw [sub_zero, abs_of_pos Real.pi_pos] at h1
  exact (le_abs_self _).trans h1

lemma hasDerivAt_comp_vertical_line {f : ℂ → E} {s θ : ℝ} (hf : DifferentiableAt ℝ f (s + θ * Complex.I)) :
    HasDerivAt (fun t : ℝ => f (s + t * Complex.I)) (derivAlongImag f (s + θ * Complex.I)) θ := by
  have hg : HasDerivAt (fun t : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) Complex.I θ := by
    have := ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).const_add (s : ℂ)
    simpa using this
  exact hf.hasFDerivAt.comp_hasDerivAt θ hg

lemma hasDerivAt_comp_horizontal_line {f : ℂ → E} {s θ : ℝ} (hf : DifferentiableAt ℝ f (s + θ * Complex.I)) :
    HasDerivAt (fun t : ℝ => f (t + θ * Complex.I)) (derivAlongReal f (s + θ * Complex.I)) s := by
  have hg : HasDerivAt (fun t : ℝ => (t : ℂ) + (θ : ℂ) * Complex.I) 1 s := by
    have := ((hasDerivAt_id s).ofReal_comp).add_const ((θ : ℂ) * Complex.I)
    simpa using this
  exact hf.hasFDerivAt.comp_hasDerivAt s hg

lemma norm_sub_le_of_norm_deriv_le_exp_div_three {F F' : ℝ → E} {s x₀ D : ℝ} (hs : s ≤ x₀)
    (hd : ∀ t ∈ Icc s x₀, HasDerivAt F (F' t) t) (hb : ∀ t ∈ Icc s x₀, ‖F' t‖ ≤ D * Real.exp (t / 3)) :
    ‖F x₀ - F s‖ ≤ 3 * D * Real.exp (x₀ / 3) := by
  have hD : 0 ≤ D := by
    have := (norm_nonneg _).trans (hb s ⟨le_rfl, hs⟩)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t => F t - F s)
    (f' := F') (a := s) (b := x₀)
    (B := fun t => 3 * D * (Real.exp (t / 3) - Real.exp (s / 3))) (B' := fun t => D * Real.exp (t / 3))
    (fun t ht => ((hd t ht).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht => ((hd t (Ico_subset_Icc_self ht)).sub_const (F s)).hasDerivWithinAt)
    (by simp) (by fun_prop)
    (fun t _ => by
      have h0 := ((((hasDerivAt_id t).div_const 3).exp).sub_const (Real.exp (s / 3))).const_mul (3 * D)
      have h1 : HasDerivAt (fun t => 3 * D * (Real.exp (t / 3) - Real.exp (s / 3))) (D * Real.exp (t / 3)) t :=
        h0.congr_deriv (by simp only [id]; ring)
      exact h1.hasDerivWithinAt)
    (fun t ht => hb t (Ico_subset_Icc_self ht)) ⟨hs, le_rfl⟩
  refine key.trans ?_
  have := Real.exp_pos (s / 3)
  nlinarith

lemma integral_sq_norm_ball_le_two_mul {f : ℂ → E} {s₁ M : ℝ} (hf : ContinuousOn f (PlanarFieldEquations.leftHalfPlane s₁))
    (hp : ∀ w ∈ PlanarFieldEquations.leftHalfPlane s₁, ‖f (w + Real.pi * Complex.I)‖ = ‖f w‖) (z₀ : ℂ) (hz : z₀.re + 1 < s₁)
    (hM : ∀ s ∈ Icc (z₀.re - 1) (z₀.re + 1), sliceSqNormIntegral f s ≤ M) :
    IntegrableOn (fun z => ‖f z‖ ^ 2) (ball z₀ 1) ∧ ∫ z in ball z₀ 1, ‖f z‖ ^ 2 ≤ 2 * M := by
  set a := z₀.re - 1
  set b := z₀.re + 1
  set c := z₀.im - 1
  set e := Complex.measurableEquivRealProd
  have he : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  set S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c (c + Real.pi)
  set h : ℂ → ℝ := fun z => ‖f z‖ ^ 2
  have hsymm : ∀ p : ℝ × ℝ, e.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by
    simp [e, Complex.measurableEquivRealProd, Complex.equivRealProd, Complex.ext_iff]
  have hmaps : ∀ p ∈ S, e.symm p ∈ PlanarFieldEquations.leftHalfPlane s₁ := fun p hp => by
    simp only [PlanarFieldEquations.leftHalfPlane, mem_setOf_eq, hsymm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    linarith [hp.1.2]
  have hcont : ContinuousOn (h ∘ e.symm) S := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    have h2 : (h ∘ e.symm) = (fun z => ‖f z‖ ^ 2) ∘ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
      funext p; simp [h, hsymm]
    rw [h2]
    refine ((continuous_norm.comp_continuousOn hf).pow 2).comp h1.continuousOn ?_
    intro p hp; simpa [hsymm] using hmaps p hp
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hint : IntegrableOn (h ∘ e.symm) S volume := hcont.integrableOn_compact hSc
  have hintR : IntegrableOn h (e ⁻¹' S) volume := by
    rw [← he.integrableOn_comp_preimage e.measurableEmbedding] at hint
    simpa [Function.comp_def] using hint
  have hsub : ball z₀ 1 ⊆ e ⁻¹' S := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - z₀)
    have h2 := Complex.abs_im_le_norm (z - z₀)
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    have hpi := Real.pi_gt_three
    simp only [S, mem_preimage, mem_prod, mem_Icc, e, Complex.measurableEquivRealProd_apply]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> [linarith [neg_abs_le (z.re - z₀.re)]; linarith [le_abs_self (z.re - z₀.re)];
      linarith [neg_abs_le (z.im - z₀.im)]; linarith [le_abs_self (z.im - z₀.im)]]
  have hnn : ∀ z, 0 ≤ h z := fun z => by positivity
  refine ⟨hintR.mono_set hsub, ?_⟩
  have step1 : ∫ z in ball z₀ 1, h z ≤ ∫ z in e ⁻¹' S, h z :=
    setIntegral_mono_set hintR (Eventually.of_forall fun z => hnn z) (Eventually.of_forall hsub)
  have step2 : ∫ z in e ⁻¹' S, h z = ∫ p in S, h (e.symm p) := by
    rw [← he.setIntegral_preimage_emb e.measurableEmbedding]
    simp
  have step3 : ∫ p in S, h (e.symm p) = ∫ x in Icc a b, ∫ y in Icc c (c + Real.pi), h (e.symm (x, y)) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)
  have step4 : ∀ x ∈ Icc a b, ∫ y in Icc c (c + Real.pi), h (e.symm (x, y)) = sliceSqNormIntegral f x := by
    intro x hx
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun y : ℝ => h (e.symm (x, y))) Real.pi := by
      intro y
      have hw : (x : ℂ) + (y : ℂ) * Complex.I ∈ PlanarFieldEquations.leftHalfPlane s₁ := by
        simp only [PlanarFieldEquations.leftHalfPlane, mem_setOf_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
        linarith [hx.2]
      have := hp _ hw
      simp only [h, hsymm]
      rw [← this]; congr 2; push_cast; ring
    rw [hper.intervalIntegral_add_eq c 0, zero_add]
    simp [sliceSqNormIntegral, h, hsymm]
  have step5 : ∫ x in Icc a b, ∫ y in Icc c (c + Real.pi), h (e.symm (x, y)) = ∫ x in Icc a b, sliceSqNormIntegral f x :=
    setIntegral_congr_fun measurableSet_Icc step4
  have step6 : ∫ x in Icc a b, sliceSqNormIntegral f x ≤ 2 * M := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M) (f := sliceSqNormIntegral f)
      fun x hx => by
        have hx' : x ∈ Icc a b := by
          rw [uIoc_of_le (by linarith)] at hx; exact Ioc_subset_Icc_self hx
        have h0 : 0 ≤ sliceSqNormIntegral f x := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hM x hx'
    have hab : |b - a| = 2 := by rw [abs_of_pos] <;> simp [a, b] <;> ring_nf <;> norm_num
    rw [hab, mul_comm] at this
    exact (le_abs_self _).trans this
  calc ∫ z in ball z₀ 1, h z ≤ _ := step1
    _ = _ := by rw [step2, step3, step5]
    _ ≤ 2 * M := step6
end
end CylinderHigherDerivBounds
end MonopoleEquations
