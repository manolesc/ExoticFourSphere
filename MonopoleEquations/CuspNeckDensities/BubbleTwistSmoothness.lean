import MonopoleEquations.CuspNeckDensities.BubbleTwistLinearFractional
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace BubbleTwistSmoothness
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_div_of_ne_zero {f g : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (h : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => f y / g y) x := by
  have := hf.mul (hg.inv h)
  simpa [div_eq_mul_inv] using this

theorem contDiffAt_exp_ofReal_mul_I {θ : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ θ x) :
    ContDiffAt ℝ ∞ (fun y => exp ((θ y : ℂ) * I)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => (θ y : ℂ)) x := by
    have := ofRealCLM.contDiff.contDiffAt.comp x h
    simpa [Function.comp_def] using this
  exact (h1.mul contDiffAt_const).cexp
end

theorem contDiffAt_twistCoordinate {η₀ : ℂ} (h : 2 * η₀ + 1 ≠ 0) : ContDiffAt ℝ ∞ twistCoordinate η₀ := by
  have : ContDiffAt ℝ ∞ (fun η : ℂ => (2 * η - 1) / (2 * η + 1)) η₀ :=
    contDiffAt_div_of_ne_zero (by fun_prop) (by fun_prop) h
  exact this

def twistCoordinateInv (η : ℂ) : ℂ := (2 * η + 1) / (2 * η - 1)

theorem contDiffAt_twistCoordinateInv {η₀ : ℂ} (h : 2 * η₀ - 1 ≠ 0) : ContDiffAt ℝ ∞ twistCoordinateInv η₀ := by
  have : ContDiffAt ℝ ∞ (fun η : ℂ => (2 * η + 1) / (2 * η - 1)) η₀ :=
    contDiffAt_div_of_ne_zero (by fun_prop) (by fun_prop) h
  exact this

def twistAwayFromHalf (bt : ℝ → ℝ) (q : ℝ × ℂ) : ℂ := (1 + twistCoordinate q.2 * exp ((q.1 * bt (logNorm (twistCoordinate q.2)) : ℝ) * I)) /
  (2 * (1 - twistCoordinate q.2 * exp ((q.1 * bt (logNorm (twistCoordinate q.2)) : ℝ) * I)))

def twistNearHalf (q : ℝ × ℂ) : ℂ := (1 + twistCoordinate q.2 * exp ((q.1 * (π / 2) : ℝ) * I)) /
  (2 * (1 - twistCoordinate q.2 * exp ((q.1 * (π / 2) : ℝ) * I)))

def twistNearNegHalf (q : ℝ × ℂ) : ℂ := (twistCoordinateInv q.2 + exp ((q.1 * -(π / 2) : ℝ) * I)) /
  (2 * (twistCoordinateInv q.2 - exp ((q.1 * -(π / 2) : ℝ) * I)))

theorem contDiffAt_twistAwayFromHalf (t : TwistFunctions) (a₀ : ℝ) (η₀ : ℂ) (h1 : 2 * η₀ + 1 ≠ 0) (h2 : 2 * η₀ - 1 ≠ 0) :
    ContDiffAt ℝ ∞ (twistAwayFromHalf t.radialTwist) (a₀, η₀) := by
  have hv0 : twistCoordinate η₀ ≠ 0 := div_ne_zero h2 h1
  have hvv : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => twistCoordinate q.2) (a₀, η₀) :=
    (contDiffAt_twistCoordinate h1).comp (a₀, η₀) contDiffAt_snd
  have hlg : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => logNorm (twistCoordinate q.2)) (a₀, η₀) :=
    (hvv.norm ℝ hv0).log (norm_ne_zero_iff.2 hv0)
  have hθ : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 * t.radialTwist (logNorm (twistCoordinate q.2))) (a₀, η₀) :=
    contDiffAt_fst.mul (t.contDiff_radialTwist.contDiffAt.comp (a₀, η₀) hlg)
  have hw := hvv.mul (contDiffAt_exp_ofReal_mul_I hθ)
  have hne : 2 * (1 - twistCoordinate η₀ * exp ((a₀ * t.radialTwist (logNorm (twistCoordinate η₀)) : ℝ) * I)) ≠ 0 :=
    mul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm (twistCoordinate_mul_twistRotationFactor_ne_one t a₀ η₀ h1)))
  exact contDiffAt_div_of_ne_zero (contDiffAt_const.add hw) (contDiffAt_const.mul (contDiffAt_const.sub hw)) hne

theorem bubbleTwist_eventuallyEq_twistAwayFromHalf (t : TwistFunctions) (a₀ : ℝ) (η₀ : ℂ) (h1 : 2 * η₀ + 1 ≠ 0) :
    (fun q : ℝ × ℂ => bubbleTwist t.radialTwist q.1 q.2) =ᶠ[𝓝 (a₀, η₀)] twistAwayFromHalf t.radialTwist := by
  have hc : Continuous (fun η : ℂ => 2 * η + 1) := by fun_prop
  filter_upwards [(continuous_snd.tendsto (a₀, η₀)).eventually (hc.continuousAt.eventually_ne h1)]
    with q hq
  rw [bubbleTwist, if_neg hq]; rfl

theorem contDiffAt_twistNearHalf (a₀ : ℝ) (η₀ : ℂ) (h2 : 2 * η₀ - 1 = 0) : ContDiffAt ℝ ∞ twistNearHalf (a₀, η₀) := by
  have h1 : 2 * η₀ + 1 ≠ 0 := by
    rw [show 2 * η₀ + 1 = (2 * η₀ - 1) + 2 by ring, h2]; norm_num
  have hv0 : twistCoordinate η₀ = 0 := by rw [twistCoordinate, h2, zero_div]
  have hvv : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => twistCoordinate q.2) (a₀, η₀) :=
    (contDiffAt_twistCoordinate h1).comp (a₀, η₀) contDiffAt_snd
  have hθ : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 * (π / 2)) (a₀, η₀) :=
    contDiffAt_fst.mul contDiffAt_const
  have hw := hvv.mul (contDiffAt_exp_ofReal_mul_I hθ)
  have hne : 2 * (1 - twistCoordinate η₀ * exp ((a₀ * (π / 2) : ℝ) * I)) ≠ 0 := by
    rw [hv0]; norm_num
  exact contDiffAt_div_of_ne_zero (contDiffAt_const.add hw) (contDiffAt_const.mul (contDiffAt_const.sub hw)) hne

theorem bubbleTwist_eventuallyEq_twistNearHalf (t : TwistFunctions) (a₀ : ℝ) (η₀ : ℂ) (h2 : 2 * η₀ - 1 = 0) :
    (fun q : ℝ × ℂ => bubbleTwist t.radialTwist q.1 q.2) =ᶠ[𝓝 (a₀, η₀)] twistNearHalf := by
  have h1 : 2 * η₀ + 1 ≠ 0 := by
    rw [show 2 * η₀ + 1 = (2 * η₀ - 1) + 2 by ring, h2]; norm_num
  have hv0 : twistCoordinate η₀ = 0 := by rw [twistCoordinate, h2, zero_div]
  have hc : Continuous (fun η : ℂ => 2 * η + 1) := by fun_prop
  have hlt : ‖twistCoordinate η₀‖ < Real.exp (-2) := by rw [hv0, norm_zero]; positivity
  have hP : ∀ᶠ η in 𝓝 η₀, 2 * η + 1 ≠ 0 ∧ ‖twistCoordinate η‖ < Real.exp (-2) :=
    (hc.continuousAt.eventually_ne h1).and ((contDiffAt_twistCoordinate h1).continuousAt.norm.eventually (gt_mem_nhds hlt))
  filter_upwards [(continuous_snd.tendsto (a₀, η₀)).eventually hP] with q hq
  obtain ⟨hq1, hq2⟩ := hq
  rw [bubbleTwist, if_neg hq1, twistNearHalf]
  by_cases hv : twistCoordinate q.2 = 0
  · rw [hv]; simp
  · have hb : t.radialTwist (logNorm (twistCoordinate q.2)) = π / 2 := by
      have hl : logNorm (twistCoordinate q.2) ≤ -2 := by
        unfold logNorm; rw [Real.log_le_iff_le_exp (norm_pos_iff.2 hv)]; exact hq2.le
      have := t.radialTwist_neg (logNorm (twistCoordinate q.2))
      rw [t.radialTwist_eq_neg_pi_div_two _ (by linarith)] at this; linarith
    rw [hb]

theorem contDiffAt_twistNearNegHalf (a₀ : ℝ) (η₀ : ℂ) (h1 : 2 * η₀ + 1 = 0) : ContDiffAt ℝ ∞ twistNearNegHalf (a₀, η₀) := by
  have h2 : 2 * η₀ - 1 ≠ 0 := by
    rw [show 2 * η₀ - 1 = (2 * η₀ + 1) - 2 by ring, h1]; norm_num
  have hu0 : twistCoordinateInv η₀ = 0 := by rw [twistCoordinateInv, h1, zero_div]
  have huu : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => twistCoordinateInv q.2) (a₀, η₀) :=
    (contDiffAt_twistCoordinateInv h2).comp (a₀, η₀) contDiffAt_snd
  have hθ : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 * -(π / 2)) (a₀, η₀) :=
    contDiffAt_fst.mul contDiffAt_const
  have he := contDiffAt_exp_ofReal_mul_I hθ
  have hne : 2 * (twistCoordinateInv η₀ - exp ((a₀ * -(π / 2) : ℝ) * I)) ≠ 0 := by
    rw [hu0, zero_sub]; exact mul_ne_zero two_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _))
  exact contDiffAt_div_of_ne_zero (huu.add he) (contDiffAt_const.mul (huu.sub he)) hne

theorem bubbleTwist_eventuallyEq_twistNearNegHalf (t : TwistFunctions) (a₀ : ℝ) (η₀ : ℂ) (h1 : 2 * η₀ + 1 = 0) :
    (fun q : ℝ × ℂ => bubbleTwist t.radialTwist q.1 q.2) =ᶠ[𝓝 (a₀, η₀)] twistNearNegHalf := by
  have h2 : 2 * η₀ - 1 ≠ 0 := by
    rw [show 2 * η₀ - 1 = (2 * η₀ + 1) - 2 by ring, h1]; norm_num
  have hu0 : twistCoordinateInv η₀ = 0 := by rw [twistCoordinateInv, h1, zero_div]
  have hc : Continuous (fun η : ℂ => 2 * η - 1) := by fun_prop
  have hlt : ‖twistCoordinateInv η₀‖ < Real.exp (-2) := by rw [hu0, norm_zero]; positivity
  have hP : ∀ᶠ η in 𝓝 η₀, 2 * η - 1 ≠ 0 ∧ ‖twistCoordinateInv η‖ < Real.exp (-2) :=
    (hc.continuousAt.eventually_ne h2).and ((contDiffAt_twistCoordinateInv h2).continuousAt.norm.eventually (gt_mem_nhds hlt))
  filter_upwards [(continuous_snd.tendsto (a₀, η₀)).eventually hP] with q hq
  obtain ⟨hq1, hq2⟩ := hq
  have hE : ‖exp ((q.1 * -(π / 2) : ℝ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have he1 : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.2 (show (-2 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hue : twistCoordinateInv q.2 - exp ((q.1 * -(π / 2) : ℝ) * I) ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h, hE] at hq2; linarith
  rw [twistNearNegHalf]
  by_cases hq : 2 * q.2 + 1 = 0
  · have hu : twistCoordinateInv q.2 = 0 := by rw [twistCoordinateInv, hq, zero_div]
    rw [bubbleTwist, if_pos hq]
    rw [hu] at hue ⊢
    rw [eq_div_iff (mul_ne_zero two_ne_zero hue)]
    linear_combination (-exp ((q.1 * -(π / 2) : ℝ) * I)) * hq
  · have hu0 : twistCoordinateInv q.2 ≠ 0 := div_ne_zero hq hq1
    have hv : twistCoordinate q.2 = (twistCoordinateInv q.2)⁻¹ := by rw [twistCoordinate, twistCoordinateInv, inv_div]
    have hb : t.radialTwist (logNorm (twistCoordinate q.2)) = -(π / 2) := by
      apply t.radialTwist_eq_neg_pi_div_two
      have hl : Real.log ‖twistCoordinateInv q.2‖ ≤ -2 := by
        rw [Real.log_le_iff_le_exp (norm_pos_iff.2 hu0)]; exact hq2.le
      rw [hv, logNorm, norm_inv, Real.log_inv]; linarith
    rw [bubbleTwist, if_neg hq, hb, hv]
    set E := exp ((q.1 * -(π / 2) : ℝ) * I) with hEdef
    have e1 : 1 + (twistCoordinateInv q.2)⁻¹ * E = (twistCoordinateInv q.2 + E) * (twistCoordinateInv q.2)⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hu0]; ring
    have e2 : 2 * (1 - (twistCoordinateInv q.2)⁻¹ * E) = 2 * (twistCoordinateInv q.2 - E) * (twistCoordinateInv q.2)⁻¹ := by
      rw [mul_assoc, sub_mul, mul_inv_cancel₀ hu0]; ring
    rw [e1, e2, mul_div_mul_right _ _ (inv_ne_zero hu0)]

theorem contDiff_bubbleTwist (t : TwistFunctions) : ContDiff ℝ ∞ (fun q : ℝ × ℂ => bubbleTwist t.radialTwist q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨a₀, η₀⟩
  by_cases h1 : 2 * η₀ + 1 = 0
  · exact (contDiffAt_twistNearNegHalf a₀ η₀ h1).congr_of_eventuallyEq (bubbleTwist_eventuallyEq_twistNearNegHalf t a₀ η₀ h1)
  by_cases h2 : 2 * η₀ - 1 = 0
  · exact (contDiffAt_twistNearHalf a₀ η₀ h2).congr_of_eventuallyEq (bubbleTwist_eventuallyEq_twistNearHalf t a₀ η₀ h2)
  · exact (contDiffAt_twistAwayFromHalf t a₀ η₀ h1 h2).congr_of_eventuallyEq (bubbleTwist_eventuallyEq_twistAwayFromHalf t a₀ η₀ h1)

end BubbleTwistSmoothness
end MonopoleEquations
