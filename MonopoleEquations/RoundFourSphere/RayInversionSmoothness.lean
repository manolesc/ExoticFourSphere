import MonopoleEquations.RoundFourSphere.SegmentTransportAlongRays
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RayTransportFromInfinity
variable {r s : ℕ}

def raySmoothDomain (R : ℝ) : Set (ℝ × (RealFourSpace × RealFourSpace)) := {p | p.1 • p.2.1 + R • p.2.2 ≠ 0}
def rayInversionMap (R : ℝ) (p : ℝ × (RealFourSpace × RealFourSpace)) : RealFourSpace := p.1 • quaternionNegInv (p.1 • p.2.1 + R • p.2.2)
def potentialAlongRayInversion (A : GaugePotential r s) (R : ℝ) (p : ℝ × (RealFourSpace × RealFourSpace)) : InfinitesimalGaugeAlgebra r s :=
  contract (fderiv ℝ (rayInversionMap R) p ((1 : ℝ), (0 : RealFourSpace × RealFourSpace))) (A (rayInversionMap R p))
def potentialAlongRay (A : GaugePotential r s) (Y θ : RealFourSpace) (R τ : ℝ) : InfinitesimalGaugeAlgebra r s := contract (deriv (rayInChartAtInfinity Y θ R) τ) (A (rayInChartAtInfinity Y θ R τ))

theorem continuous_contract {W X : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace X]
    {f : X → RealFourSpace} {g : X → CotangentTensor W} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => contract (f t) (g t) :=
  contDiff_contract.continuous.comp (hf.prodMk hg)

theorem isOpen_raySmoothDomain (R : ℝ) : IsOpen (raySmoothDomain R) :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem contDiffOn_rayInversionMap [Fact NegInvPullbackIsConformal] (R : ℝ) : ContDiffOn ℝ ∞ (rayInversionMap R) (raySmoothDomain R) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × (RealFourSpace × RealFourSpace) => p.1 • p.2.1 + R • p.2.2) := by fun_prop
  exact contDiffOn_fst.smul (contDiffOn_quaternionNegInv_and_involutive.1.comp h.contDiffOn fun p hp => hp)

theorem contDiffOn_potentialAlongRayInversion [Fact NegInvPullbackIsConformal] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (R : ℝ) :
    ContDiffOn ℝ ∞ (potentialAlongRayInversion A R) (raySmoothDomain R) := by
  have h1 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (rayInversionMap R) p ((1 : ℝ), (0 : RealFourSpace × RealFourSpace))) (raySmoothDomain R) :=
    ((contDiffOn_rayInversionMap R).fderiv_of_isOpen (isOpen_raySmoothDomain R) (by simp)).clm_apply contDiffOn_const
  exact contDiff_contract.comp_contDiffOn (h1.prodMk (hA.comp_contDiffOn (contDiffOn_rayInversionMap R)))

theorem rayInChartAtInfinity_eq_rayInversionMap (Y θ : RealFourSpace) (R : ℝ) : rayInChartAtInfinity Y θ R = fun τ => rayInversionMap R (τ, (Y, θ)) :=
  funext fun τ => rayInChartAtInfinity_eq Y θ R τ

theorem deriv_rayInChartAtInfinity [Fact NegInvPullbackIsConformal] {Y θ : RealFourSpace} {R τ : ℝ} (h : (τ, (Y, θ)) ∈ raySmoothDomain R) :
    deriv (rayInChartAtInfinity Y θ R) τ = fderiv ℝ (rayInversionMap R) (τ, (Y, θ)) ((1 : ℝ), (0 : RealFourSpace × RealFourSpace)) := by
  have hd : DifferentiableAt ℝ (rayInversionMap R) (τ, (Y, θ)) :=
    ((contDiffOn_rayInversionMap R).contDiffAt ((isOpen_raySmoothDomain R).mem_nhds h)).differentiableAt (by simp)
  have hi : HasDerivAt (fun t : ℝ => (t, (Y, θ))) ((1 : ℝ), (0 : RealFourSpace × RealFourSpace)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (Y, θ))
  rw [rayInChartAtInfinity_eq_rayInversionMap]
  exact (hd.hasFDerivAt.comp_hasDerivAt τ hi).deriv

theorem potentialAlongRay_eq_potentialAlongRayInversion [Fact NegInvPullbackIsConformal] (A : GaugePotential r s) {Y θ : RealFourSpace} {R τ : ℝ} (h : (τ, (Y, θ)) ∈ raySmoothDomain R) :
    potentialAlongRay A Y θ R τ = potentialAlongRayInversion A R (τ, (Y, θ)) := by
  rw [potentialAlongRay, deriv_rayInChartAtInfinity h, rayInChartAtInfinity_eq]; rfl

theorem pos_of_norm_lt_mul_norm {Y θ : RealFourSpace} {R : ℝ} (hR : ‖Y‖ < R * ‖θ‖) : 0 < R := by
  by_contra h; push Not at h
  nlinarith [norm_nonneg Y, norm_nonneg θ]

theorem mem_raySmoothDomain {Y θ : RealFourSpace} {R τ : ℝ} (hR : ‖Y‖ < R * ‖θ‖) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (τ, (Y, θ)) ∈ raySmoothDomain R := by
  show τ • Y + R • θ ≠ 0
  intro h0
  have e : R • θ = -(τ • Y) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h0
  have := congrArg norm e
  rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (pos_of_norm_lt_mul_norm hR).le,
    Real.norm_of_nonneg hτ.1] at this
  nlinarith [norm_nonneg Y, hτ.2]

theorem continuousOn_potentialAlongRay [Fact NegInvPullbackIsConformal] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) {Y θ : RealFourSpace} {R : ℝ}
    (hR : ‖Y‖ < R * ‖θ‖) : ContinuousOn (potentialAlongRay A Y θ R) (Icc 0 1) := by
  have h : ContinuousOn (fun τ : ℝ => potentialAlongRayInversion A R (τ, (Y, θ))) (Icc 0 1) :=
    (contDiffOn_potentialAlongRayInversion hA R).continuousOn.comp (by fun_prop : Continuous fun τ : ℝ => (τ, (Y, θ))).continuousOn
      fun τ hτ => mem_raySmoothDomain hR hτ
  exact h.congr fun τ hτ => potentialAlongRay_eq_potentialAlongRayInversion A (mem_raySmoothDomain hR hτ)

theorem hasDerivAt_rayInChartAtInfinity [Fact NegInvPullbackIsConformal] {Y θ : RealFourSpace} {R τ : ℝ} (hτ : 0 < τ) (hne : Y + (R / τ) • θ ≠ 0) :
    HasDerivAt (rayInChartAtInfinity Y θ R) (fderiv ℝ quaternionNegInv (Y + (R / τ) • θ) ((-(R / τ ^ 2)) • θ)) τ := by
  have hq : DifferentiableAt ℝ quaternionNegInv (Y + (R / τ) • θ) :=
    (contDiffOn_quaternionNegInv_and_involutive.1.contDiffAt (isOpen_compl_singleton.mem_nhds hne)).differentiableAt (by simp)
  have h0 : HasDerivAt (fun t : ℝ => R / t) (-(R / τ ^ 2)) τ := by
    have h := (hasDerivAt_inv hτ.ne').const_mul R
    have e1 : (fun y : ℝ => R * y⁻¹) = fun t => R / t := by funext t; rw [div_eq_mul_inv]
    have e2 : R * -(τ ^ 2)⁻¹ = -(R / τ ^ 2) := by ring
    rw [e1, e2] at h; exact h
  have h1 : HasDerivAt (fun t : ℝ => Y + (R / t) • θ) ((-(R / τ ^ 2)) • θ) τ :=
    (h0.smul_const θ).const_add Y
  have h2 := hq.hasFDerivAt.comp_hasDerivAt τ h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hτ] with t ht using rayInChartAtInfinity_of_pos Y θ R ht

end RayTransportFromInfinity
end MonopoleEquations
