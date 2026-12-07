import Mathlib
open scoped ENNReal
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations.CollarAreaBound

lemma hasDerivAt_const_div_const_sub (c a u : ℝ) (h : a - u ≠ 0) :
    HasDerivAt (fun u => c / (a - u)) (c / (a - u) ^ 2) u := by
  have h1 : HasDerivAt (fun u : ℝ => a - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub a
  have h2 : HasDerivAt (fun y => c * (a - y)⁻¹) (c * (- -1 / (a - u) ^ 2)) u := (h1.inv h).const_mul c
  have e : (fun y => c / (a - y)) = fun y => c * (a - y)⁻¹ := by funext y; rw [div_eq_mul_inv]
  rw [e]; convert h2 using 1; ring

lemma hasDerivAt_neg_const_div_const_add (c a u : ℝ) (h : a + u ≠ 0) :
    HasDerivAt (fun u => -(c / (a + u))) (c / (a + u) ^ 2) u := by
  have h1 : HasDerivAt (fun u : ℝ => a + u) 1 u := by
    simpa using (hasDerivAt_id u).const_add a
  have h2 : HasDerivAt (fun y => -(c * (a + y)⁻¹)) (-(c * (-1 / (a + u) ^ 2))) u :=
    ((h1.inv h).const_mul c).neg
  have e : (fun y => -(c / (a + y))) = fun y => -(c * (a + y)⁻¹) := by funext y; rw [div_eq_mul_inv]
  rw [e]; convert h2 using 1; ring

lemma integral_const_div_const_sub_sq (c a w : ℝ) (hw : 0 ≤ w) (ha : 0 < a - w) :
    ∫ u in (-w)..w, c / (a - u) ^ 2 = c / (a - w) - c / (a + w) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => c / (a - u))]
  · simp
  · intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    exact hasDerivAt_const_div_const_sub c a u (by linarith [hu.2])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro u hu; have : a - u ≠ 0 := by linarith [hu.2]
      positivity

lemma integral_const_div_const_add_sq (c a w : ℝ) (hw : 0 ≤ w) (ha : 0 < a - w) :
    ∫ u in (-w)..w, c / (a + u) ^ 2 = c / (a - w) - c / (a + w) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -(c / (a + u)))]
  · ring
  · intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    exact hasDerivAt_neg_const_div_const_add c a u (by linarith [hu.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro u hu; have : a + u ≠ 0 := by linarith [hu.1]
      positivity

lemma lintegral_ofReal_div_sub_abs_sq_le (c a w : ℝ) (hc : 0 ≤ c) (hw : 0 ≤ w) (ha : 0 < a - w) :
    ∫⁻ u in Icc (-w) w, ENNReal.ofReal (c / (a - |u|) ^ 2) ≤ ENNReal.ofReal (2 * c / (a - w)) := by
  have hpt : ∀ u ∈ Icc (-w) w, ENNReal.ofReal (c / (a - |u|) ^ 2) ≤
      ENNReal.ofReal (c / (a - u) ^ 2) + ENNReal.ofReal (c / (a + u) ^ 2) := by
    intro u hu
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have : 0 ≤ c / (a + u) ^ 2 := by positivity
      linarith
    · have : 0 ≤ c / (a - u) ^ 2 := by positivity
      have e : a - -u = a + u := by ring
      rw [e]; linarith
  have hI : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc (-w) w) → (∀ u, 0 ≤ g u) →
      ∫⁻ u in Icc (-w) w, ENNReal.ofReal (g u) = ENNReal.ofReal (∫ u in (-w)..w, g u) := by
    intro g hg hg0
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc) (ae_of_all _ hg0)]
  have hc1 : ContinuousOn (fun u => c / (a - u) ^ 2) (Icc (-w) w) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro u hu; have : a - u ≠ 0 := by linarith [hu.2]
    positivity
  have hc2 : ContinuousOn (fun u => c / (a + u) ^ 2) (Icc (-w) w) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro u hu; have : a + u ≠ 0 := by linarith [hu.1]
    positivity
  calc _ ≤ ∫⁻ u in Icc (-w) w, (ENNReal.ofReal (c / (a - u) ^ 2) + ENNReal.ofReal (c / (a + u) ^ 2)) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = (∫⁻ u in Icc (-w) w, ENNReal.ofReal (c / (a - u) ^ 2)) +
          ∫⁻ u in Icc (-w) w, ENNReal.ofReal (c / (a + u) ^ 2) :=
        lintegral_add_left (Measurable.ennreal_ofReal (by fun_prop)) _
    _ = ENNReal.ofReal (c / (a - w) - c / (a + w)) + ENNReal.ofReal (c / (a - w) - c / (a + w)) := by
        rw [hI _ hc1 (fun u => by positivity), hI _ hc2 (fun u => by positivity), integral_const_div_const_sub_sq c a w hw ha,
          integral_const_div_const_add_sq c a w hw ha]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add]
        · apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ c / (a + w) := by apply div_nonneg hc; linarith
          have e : 2 * c / (a - w) = c / (a - w) + c / (a - w) := by ring
          rw [e]; linarith
        all_goals
          have : c / (a + w) ≤ c / (a - w) := by
            apply div_le_div_of_nonneg_left hc ha; linarith
          linarith

lemma lintegral_strip_ofReal_div_sub_abs_re_sq_le (c a w h : ℝ) (hc : 0 ≤ c) (hw : 0 ≤ w) (ha : 0 < a - w) (hh : 0 ≤ h) :
    ∫⁻ y in {y : ℂ | |y.re| ≤ w ∧ |y.im| ≤ h}, ENNReal.ofReal (c / (a - |y.re|) ^ 2) ≤
      ENNReal.ofReal (2 * c / (a - w)) * ENNReal.ofReal (2 * h) := by
  have hS : {y : ℂ | |y.re| ≤ w ∧ |y.im| ≤ h} =
      Complex.measurableEquivRealProd ⁻¹' (Icc (-w) w ×ˢ Icc (-h) h) := by
    ext y; simp [abs_le, Complex.measurableEquivRealProd]; tauto
  rw [hS]
  have := (Complex.volume_preserving_equiv_real_prod).setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun p => ENNReal.ofReal (c / (a - |p.1|) ^ 2))
    (Icc (-w) w ×ˢ Icc (-h) h)
  refine le_of_eq_of_le this ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (c / (a - |u|) ^ 2) :=
    Measurable.ennreal_ofReal (by fun_prop)
  have := lintegral_prod_mul (μ := volume.restrict (Icc (-w) w)) (ν := volume.restrict (Icc (-h) h))
    hm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [mul_one] at this
  rw [this, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, one_mul]
  have e : h - -h = 2 * h := by ring
  rw [e]
  gcongr
  exact lintegral_ofReal_div_sub_abs_sq_le c a w hc hw ha

lemma lintegral_exp_mul_abs_det_le_of_injOn {Z : ℂ → ℂ} {U : ℂ → ℝ} {s T : Set ℂ} {g : ℂ → ℝ≥0∞} (hZ : Differentiable ℝ Z)
    (hinj : InjOn Z s) (hs : MeasurableSet s) (hb : ∀ x ∈ s, ENNReal.ofReal (Real.exp (U x)) ≤ g (Z x))
    (hT : Z '' s ⊆ T) :
    ∫⁻ x in s, ENNReal.ofReal (Real.exp (U x) * |(fderiv ℝ Z x).det|) ≤ ∫⁻ y in T, g y := by
  calc _ ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ Z x).det| * g (Z x) := by
        apply setLIntegral_mono' hs; intro x hx
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        gcongr; exact hb x hx
    _ = ∫⁻ y in Z '' s, g y := (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
        (fun x _ => (hZ x).hasFDerivAt.hasFDerivWithinAt) hinj g).symm
    _ ≤ _ := lintegral_mono_set hT

lemma setLIntegral_preimage_add_right_eq {f : ℂ → ℝ≥0∞} (c : ℂ) (hf : ∀ x, f (x + c) = f x) (M : Set ℂ) :
    ∫⁻ x in (fun x => x + c) ⁻¹' M, f x = ∫⁻ x in M, f x := by
  have := (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight c) f M
  simp only [hf] at this
  exact this

end MonopoleEquations.CollarAreaBound
