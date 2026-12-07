import MonopoleEquations.WeightedAnalysis.CircleOperator
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleOperatorCoercivity
open WeightedPuncturedPlane

def rotationByAngle (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp θ)

theorem rotationByAngle_apply (θ : ℝ) (z : ℂ) : rotationByAngle θ z = Complex.exp (θ * Complex.I) * z := by
  simp [rotationByAngle, Circle.coe_exp]

theorem norm_rotationByAngle (θ : ℝ) (z : ℂ) : ‖rotationByAngle θ z‖ = ‖z‖ := (rotationByAngle θ).norm_map z

theorem rotationByAngle_zero (z : ℂ) : rotationByAngle 0 z = z := by simp [rotationByAngle_apply]

theorem rotationByAngle_pi (z : ℂ) : rotationByAngle Real.pi z = -z := by simp [rotationByAngle_apply, Complex.exp_pi_mul_I]

theorem hasDerivAt_rotationByAngle (θ : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => rotationByAngle t z) (Complex.I * rotationByAngle θ z) θ := by
  simp_rw [rotationByAngle_apply]
  have := ((Complex.hasDerivAt_exp _).comp θ
    ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I)).mul_const z
  refine this.congr_deriv ?_
  simp only [id, Complex.ofReal_one, one_mul]; ring

theorem contDiff_rotationByAngle (z : ℂ) : ContDiff ℝ ∞ fun t : ℝ => rotationByAngle t z := by
  simp_rw [rotationByAngle_apply]
  exact (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).mul contDiff_const

theorem continuous_rotationByAngle_uncurry : Continuous fun p : ℝ × ℂ => rotationByAngle p.1 p.2 := by
  simp_rw [rotationByAngle_apply]
  fun_prop

theorem integrable_and_integral_rotation_average {F : ℂ → ℝ} (hF : Integrable F) :
    Integrable (fun z => ∫ θ in Set.Ioc 0 Real.pi, F (rotationByAngle θ z)) ∧
      ∫ z, (∫ θ in Set.Ioc 0 Real.pi, F (rotationByAngle θ z)) = Real.pi * ∫ z, F z := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  have hΦ : MeasurePreserving (fun p : ℝ × ℂ => (id p.1, rotationByAngle p.1 p.2)) (μ.prod volume)
      (μ.prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id μ) continuous_rotationByAngle_uncurry.measurable
      (Filter.Eventually.of_forall fun θ => (rotationByAngle θ).measurePreserving.map_eq)
  have hint : Integrable (fun p : ℝ × ℂ => F (rotationByAngle p.1 p.2)) (μ.prod volume) :=
    hΦ.integrable_comp_of_integrable (g := fun p : ℝ × ℂ => F p.2) (hF.comp_snd μ)
  refine ⟨hint.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun θ z => F (rotationByAngle θ z)) hint]
  have : ∀ θ : ℝ, ∫ z, F (rotationByAngle θ z) = ∫ z, F z := fun θ =>
    (rotationByAngle θ).measurePreserving.integral_comp (rotationByAngle θ).toHomeomorph.measurableEmbedding F
  simp_rw [this]
  rw [integral_const, smul_eq_mul]
  congr 1
  simp [μ, Measure.real, Real.pi_pos.le]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem norm_sq_apply_of_comp_self_eq_neg_one {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hsq : J ∘L J = -1) (v : W) :
    ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : J (J v) = -v := by simpa using congrArg (fun T : W →L[ℝ] W => T v) hsq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ]
  simp [h1]

theorem norm_sq_le_integral_circleOperator {σ J Λ : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hsq : J ∘L J = -1) {C0 : ℝ}
    (hC0 : ∀ u : ℝ → W, ContDiff ℝ 1 u → u 0 = σ (u Real.pi) →
      ‖u 0‖ ^ 2 ≤ C0 * ∫ θ in (0 : ℝ)..Real.pi, ‖deriv u θ - (-(J ∘L Λ)) (u θ)‖ ^ 2)
    {f : ℂ → W} (hsm : ContDiffOn ℝ ∞ f originComplement) (hs : ∀ z, f z = σ (f (-z))) {z : ℂ} (hz : z ≠ 0) :
    ‖f z‖ ^ 2 ≤ C0 * (‖z‖ ^ 2 *
      ∫ θ in Set.Ioc 0 Real.pi, ‖circleOperator J Λ f (rotationByAngle θ z)‖ ^ 2 / ‖rotationByAngle θ z‖ ^ 2) := by
  have hOm : ∀ θ, rotationByAngle θ z ∈ originComplement := fun θ => by
    show rotationByAngle θ z ≠ 0
    rw [← norm_ne_zero_iff, norm_rotationByAngle]; exact norm_ne_zero_iff.2 hz
  have hu : ContDiff ℝ 1 (fun θ => f (rotationByAngle θ z)) :=
    (hsm.comp_contDiff (contDiff_rotationByAngle z) hOm).of_le (WithTop.coe_le_coe.2 le_top)
  have hder : ∀ θ, deriv (fun θ => f (rotationByAngle θ z)) θ = angularDeriv f (rotationByAngle θ z) := fun θ => by
    have hfd : HasFDerivAt f (fderiv ℝ f (rotationByAngle θ z)) (rotationByAngle θ z) :=
      ((hsm.contDiffAt (isOpen_puncturedPlane.mem_nhds (hOm θ))).differentiableAt (by norm_num)).hasFDerivAt
    exact (hfd.comp_hasDerivAt θ (hasDerivAt_rotationByAngle θ z)).deriv
  have h := hC0 _ hu (by simp only [rotationByAngle_zero, rotationByAngle_pi]; exact hs z)
  simp only [rotationByAngle_zero] at h
  convert h using 2
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  rw [hder θ, norm_rotationByAngle, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))]
  have h1 : ∀ v : W, J (J v) = -v := fun v => by
    simpa using congrArg (fun T : W →L[ℝ] W => T v) hsq
  rw [← norm_sq_apply_of_comp_self_eq_neg_one hJ hsq]
  congr 2
  simp [circleOperator, h1]
end CircleOperatorCoercivity
end MonopoleEquations
