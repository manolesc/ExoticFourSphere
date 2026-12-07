import MonopoleEquations.ExponentialDecay.TwistedDerivativeExpBound
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem expBoundedOnLeftHalfPlane_self_and_twistedDeriv [Fact DecayWithDecayingSource] [Fact LinearDbarInteriorEstimates] (J Y n : E →L[ℝ] E) (b : ℂ → E) (C₀ : ℕ → ℝ) (hT : IsCompatibleTwist J Y n)
    (hnJ : ∀ v, n (J v) = J (n v)) (hnY : ∀ v, n (Y v) = Y (n v)) (hb : ContDiffOn ℝ ∞ b (leftHalfPlane (1 / 2)))
    (hper : IsTwistPeriodic n (1 / 2) b) (hC₀ : ExpBoundedOnLeftHalfPlane (-(1 / 10)) 0 C₀ b) (hg : HasExpBoundedDerivs (leftHalfPlane (-1)) (1 / 3) (sourceTerm J Y b))
    (hgap : ∀ s < 0, (1 / 2) ^ 2 * sliceSqNormIntegral (twistedDerivAlongImag Y b) s ≤ sliceSqNormIntegral (twistedDerivAlongImag Y (twistedDerivAlongImag Y b)) s) :
    ∃ C : ℕ → ℝ, ExpBoundedOnLeftHalfPlane 0 0 C b ∧ ExpBoundedOnLeftHalfPlane (1 / 3) 0 C (twistedDerivAlongImag Y b) := by
  have ho := isOpen_leftHalfPlane (1 / 2)
  obtain ⟨Cβ, hCβ⟩ := expBoundedOnLeftHalfPlane_twistedDerivAlongImag J Y n b C₀ hT hnJ hnY hb hper hC₀ hg hgap
  have hCβ' := expBoundedOnLeftHalfPlane_max_zero hCβ
  have hC₀' := expBoundedOnLeftHalfPlane_max_zero hC₀
  have hgE := hg
  obtain ⟨-, Kg, hKg⟩ := hgE
  set β := twistedDerivAlongImag Y b
  set g := sourceTerm J Y b
  have hβs : ContDiffOn ℝ ∞ β (leftHalfPlane (1 / 2)) := contDiffOn_twistedDerivAlongImag ho hb Y
  have hgs : ContDiffOn ℝ ∞ g (leftHalfPlane (1 / 2)) := contDiffOn_sourceTerm ho hb J Y
  have edt : derivAlongReal b = fun x => J (β x) + g x := by funext x; simp [g, sourceTerm, β]
  have edh : derivAlongImag b = fun x => β x + Y (b x) := by funext x; simp [β, twistedDerivAlongImag]
  have hle1 : ∀ w : ℂ, w.re ≤ 0 → Real.exp (1 / 3 * w.re) ≤ 1 := fun w hw =>
    Real.exp_le_one_iff.2 (by linarith)
  have hT : ∀ j, ∃ T, ∀ w : ℂ, w.re ≤ 0 → iteratedFDerivNorm j (derivAlongReal b) w ≤ T := by
    intro j
    refine ⟨‖J‖ * max (Cβ j) 0 + max (Kg j) 0 + max (C₀ (j + 1)) 0 * Real.exp (1 / 10), fun w hw => ?_⟩
    have hw' : w ∈ leftHalfPlane (1 / 2) := show w.re < 1 / 2 by linarith
    have hA : 0 ≤ ‖J‖ * max (Cβ j) 0 := mul_nonneg (norm_nonneg _) (le_max_right _ _)
    have hB : 0 ≤ max (Kg j) 0 := le_max_right _ _
    have hC : 0 ≤ max (C₀ (j + 1)) 0 * Real.exp (1 / 10) := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    rcases lt_or_ge w.re (-1) with h1 | h1
    · rw [edt]
      have := iteratedFDerivNorm_add_le (f := fun x => J (β x)) ho (J.contDiff.comp_contDiffOn hβs) hgs hw' j
      have h2 := iteratedFDerivNorm_clm_apply_le ho hβs hw' J j
      have h3 : iteratedFDerivNorm j β w ≤ max (Cβ j) 0 := (hCβ' j w hw).trans (by
        have := hle1 w hw; have := le_max_right (Cβ j) 0; nlinarith [Real.exp_pos (1 / 3 * w.re)])
      have h4 : iteratedFDerivNorm j g w ≤ max (Kg j) 0 := (hKg j w h1).trans (by
        have e1 := hle1 w hw
        calc Kg j * Real.exp (1 / 3 * w.re) ≤ max (Kg j) 0 * Real.exp (1 / 3 * w.re) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
          _ ≤ max (Kg j) 0 * 1 := mul_le_mul_of_nonneg_left e1 (le_max_right _ _)
          _ = max (Kg j) 0 := mul_one _)
      have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg J)
      linarith
    · have := iteratedFDerivNorm_fderiv_apply_le ho hb hw' 1 j
      rw [norm_one, one_mul] at this
      have h2 := hC₀' (j + 1) w hw
      have h3 : Real.exp (-(1 / 10) * w.re) ≤ Real.exp (1 / 10) := Real.exp_le_exp.2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (le_max_right (C₀ (j + 1)) 0)
      change iteratedFDerivNorm j (fun x => fderiv ℝ b x 1) w ≤ _
      linarith
  have hB0 : ∃ B, ∀ w : ℂ, w.re ≤ 0 → iteratedFDerivNorm 0 b w ≤ B := by
    set D := ‖J‖ * max (Cβ 0) 0 + max (Kg 0) 0
    have hD : 0 ≤ D := add_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _)) (le_max_right _ _)
    set B₁ := max (C₀ 0) 0 * Real.exp (3 / 10)
    have hb3 : ∀ w : ℂ, -3 ≤ w.re → w.re ≤ 0 → ‖b w‖ ≤ B₁ := by
      intro w h3 hw
      have := hC₀' 0 w hw
      rw [iteratedFDerivNorm_zero] at this
      refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (le_max_right _ _))
    refine ⟨B₁ + 3 * D, fun w hw => ?_⟩
    rw [iteratedFDerivNorm_zero]
    rcases le_or_gt w.re (-3) with h3 | h3
    · set θ := w.im
      have hd : ∀ t ∈ Icc w.re (-3), HasDerivAt (fun t : ℝ => b (t + θ * Complex.I))
          (derivAlongReal b (t + θ * Complex.I)) t := fun t ht =>
        hasDerivAt_comp_horizontal_line ((contDiffAt_of_contDiffOn_of_mem ho hb (ofReal_add_mul_I_mem_leftHalfPlane θ (by linarith [ht.2]))).differentiableAt (by simp))
      have hbd : ∀ t ∈ Icc w.re (-3), ‖derivAlongReal b (t + θ * Complex.I)‖ ≤ D * Real.exp (t / 3) := by
        intro t ht
        have hmem : ((t : ℂ) + θ * Complex.I).re ≤ 0 := by rw [re_ofReal_add_mul_I]; linarith [ht.2]
        rw [edt]
        have h1 := hCβ' 0 _ hmem
        have h2 := hKg 0 _ (ofReal_add_mul_I_mem_leftHalfPlane θ (show t < -1 by linarith [ht.2]))
        rw [iteratedFDerivNorm_zero, re_ofReal_add_mul_I] at h1
        rw [iteratedFDerivNorm_zero, re_ofReal_add_mul_I] at h2
        have h2' : ‖g (t + θ * Complex.I)‖ ≤ max (Kg 0) 0 * Real.exp (1 / 3 * t) :=
          h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        have h3 : ‖J (β (t + θ * Complex.I))‖ ≤ ‖J‖ * (max (Cβ 0) 0 * Real.exp (1 / 3 * t)) :=
          (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        have e : Real.exp (t / 3) = Real.exp (1 / 3 * t) := by ring_nf
        rw [e]
        refine (norm_add_le _ _).trans ?_
        nlinarith
      have hft := norm_sub_le_of_norm_deriv_le_exp_div_three (F := fun t : ℝ => b (t + θ * Complex.I)) h3 hd hbd
      have hw1 : ((w.re : ℝ) : ℂ) + (θ : ℂ) * Complex.I = w := Complex.re_add_im w
      rw [hw1] at hft
      have hb3' := hb3 (((-3 : ℝ) : ℂ) + θ * Complex.I) (by rw [re_ofReal_add_mul_I]) (by rw [re_ofReal_add_mul_I]; norm_num)
      have he : Real.exp (-3 / 3) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have h5 : ‖b w‖ ≤ ‖b (((-3 : ℝ) : ℂ) + θ * Complex.I)‖ + 3 * D * Real.exp (-3 / 3) := by
        have := norm_le_insert' (b w) (b (((-3 : ℝ) : ℂ) + θ * Complex.I))
        rw [norm_sub_rev] at this
        linarith
      have h7 := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 3 * D)
      linarith
    · have := hb3 w h3.le hw
      linarith
  have hBj : ∀ j, ∃ B, ∀ w : ℂ, w.re ≤ 0 → iteratedFDerivNorm j b w ≤ B := by
    intro j
    induction j with
    | zero => exact hB0
    | succ j ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨T, hTj⟩ := hT j
      refine ⟨‖CylinderHigherDerivBounds.reSmulRight E‖ * T + ‖CylinderHigherDerivBounds.imSmulRight E‖ * (max (Cβ j) 0 + ‖Y‖ * B), fun w hw => ?_⟩
      have hw' : w ∈ leftHalfPlane (1 / 2) := show w.re < 1 / 2 by linarith
      have h1 := iteratedFDerivNorm_succ_le ho hb hw' j
      have h2 : iteratedFDerivNorm j (derivAlongImag b) w ≤ max (Cβ j) 0 + ‖Y‖ * B := by
        rw [edh]
        have := iteratedFDerivNorm_add_le (g := fun x => Y (b x)) ho hβs (Y.contDiff.comp_contDiffOn hb) hw' j
        have h3 := iteratedFDerivNorm_clm_apply_le ho hb hw' Y j
        have h4 : iteratedFDerivNorm j β w ≤ max (Cβ j) 0 := (hCβ' j w hw).trans (by
          have := hle1 w hw; have := le_max_right (Cβ j) 0; nlinarith [Real.exp_pos (1 / 3 * w.re)])
        have h5 := mul_le_mul_of_nonneg_left (hB w hw) (norm_nonneg Y)
        linarith
      have h6 := mul_le_mul_of_nonneg_left (hTj w hw) (norm_nonneg (CylinderHigherDerivBounds.reSmulRight E))
      have h7 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (CylinderHigherDerivBounds.imSmulRight E))
      linarith
  choose Bb hBb using hBj
  refine ⟨fun j => max (Bb j) (Cβ j), fun j w hw => ?_, fun j w hw => ?_⟩
  · simp only [zero_mul, Real.exp_zero, mul_one]
    exact (hBb j w hw).trans (le_max_left _ _)
  · exact (hCβ j w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end
end CylinderHigherDerivBounds
end MonopoleEquations
