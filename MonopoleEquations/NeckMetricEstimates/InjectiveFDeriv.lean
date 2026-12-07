import MonopoleEquations.NeckMetricEstimates.ScaledChart
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open scoped ContDiff Topology ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BaseCoordinateInvertibility

theorem isInvertible_of_injective (f : ℂ →L[ℝ] ℂ) (h : Function.Injective f) : f.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (f : ℂ →ₗ[ℝ] ℂ) h).toContinuousLinearEquiv, by ext1 v; rfl⟩

theorem injective_of_surjective (f : ℂ →L[ℝ] ℂ) (h : Function.Surjective f) : Function.Injective f :=
  (LinearMap.injective_iff_surjective (f := (f : ℂ →ₗ[ℝ] ℂ))).2 h

def HasInjectiveFDerivAt (f : ℂ → ℂ) (x : ℂ) : Prop := ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' x ∧ Function.Injective f'

theorem HasInjectiveFDerivAt.comp {f g : ℂ → ℂ} {x : ℂ} (hg : HasInjectiveFDerivAt g (f x)) (hf : HasInjectiveFDerivAt f x) : HasInjectiveFDerivAt (g ∘ f) x := by
  obtain ⟨g', hg, ig⟩ := hg
  obtain ⟨f', hf, i_f⟩ := hf
  exact ⟨g'.comp f', hg.comp x hf, ig.comp i_f⟩

theorem HasInjectiveFDerivAt.congr_of_eventuallyEq {f g : ℂ → ℂ} {x : ℂ} (hf : HasInjectiveFDerivAt f x) (h : ∀ᶠ y in 𝓝 x, f y = g y) : HasInjectiveFDerivAt g x := by
  obtain ⟨f', hf, i⟩ := hf
  exact ⟨f', hf.congr_of_eventuallyEq (h.mono fun y hy => hy.symm), i⟩

theorem HasInjectiveFDerivAt.continuousAt {f : ℂ → ℂ} {x : ℂ} (hf : HasInjectiveFDerivAt f x) : ContinuousAt f x := by
  obtain ⟨f', hf, -⟩ := hf
  exact hf.continuousAt

theorem HasInjectiveFDerivAt.of_hasDerivAt_ne_zero {f : ℂ → ℂ} {f' x : ℂ} (h : HasDerivAt f f' x) (h0 : f' ≠ 0) : HasInjectiveFDerivAt f x :=
  ⟨f' • (1 : ℂ →L[ℝ] ℂ), h.complexToReal_fderiv, fun v w hvw => by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at hvw
    exact mul_left_cancel₀ h0 hvw⟩

theorem HasInjectiveFDerivAt.conj (x : ℂ) : HasInjectiveFDerivAt (fun y => conj y) x :=
  ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ), Complex.conjCLE.hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp), fun a b h => Complex.conjCLE.injective h⟩

theorem HasInjectiveFDerivAt.sub_const (x l : ℂ) : HasInjectiveFDerivAt (fun y => y - l) x := (HasInjectiveFDerivAt.of_hasDerivAt_ne_zero ((hasDerivAt_id x).sub_const l) one_ne_zero).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

theorem HasInjectiveFDerivAt.exp (x : ℂ) : HasInjectiveFDerivAt Complex.exp x := HasInjectiveFDerivAt.of_hasDerivAt_ne_zero (Complex.hasDerivAt_exp x) (Complex.exp_ne_zero x)

theorem HasInjectiveFDerivAt.mul_const (x K : ℂ) (hK : K ≠ 0) : HasInjectiveFDerivAt (fun y => y * K) x := HasInjectiveFDerivAt.of_hasDerivAt_ne_zero (hasDerivAt_mul_const K) hK

theorem HasInjectiveFDerivAt.localCoordAtOne_of_add_one_ne_zero (w : ℂ) (hw : w + 1 ≠ 0) : HasInjectiveFDerivAt localCoordAtOne w := by
  have h := (((hasDerivAt_id w).sub_const 1).const_mul 2).div ((hasDerivAt_id w).add_const 1) (by simpa using hw)
  refine (HasInjectiveFDerivAt.of_hasDerivAt_ne_zero h ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [id]
  refine div_ne_zero ?_ (pow_ne_zero _ hw)
  ring_nf; norm_num

def bubbleLinearFractional (a t : ℂ) : ℂ := (2 * t - a) / (2 * t + a)

theorem HasInjectiveFDerivAt.bubbleLinearFractional_of_ne_zero (a t : ℂ) (ha : a ≠ 0) (ht : 2 * t + a ≠ 0) : HasInjectiveFDerivAt (bubbleLinearFractional a) t := by
  have h := ((((hasDerivAt_id t).const_mul 2).sub_const a)).div (((hasDerivAt_id t).const_mul 2).add_const a)
    (by simpa using ht)
  refine (HasInjectiveFDerivAt.of_hasDerivAt_ne_zero h ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp only [id]
  refine div_ne_zero ?_ (pow_ne_zero _ ht)
  ring_nf
  exact mul_ne_zero ha (by norm_num)

theorem injective_of_exp_comp_eventuallyEq {ζ c : ℂ → ℂ} {z : ℂ} {ζ' : ℂ →L[ℝ] ℂ} (hζ : HasFDerivAt ζ ζ' z) (hc : HasInjectiveFDerivAt c z)
    (h : ∀ᶠ y in 𝓝 z, Complex.exp (ζ y) = c y) : Function.Injective ζ' := by
  obtain ⟨c', hc', ic⟩ := hc
  have h1 : HasFDerivAt (Complex.exp ∘ ζ) ((Complex.exp (ζ z) • (1 : ℂ →L[ℝ] ℂ)).comp ζ') z :=
    (Complex.hasDerivAt_exp (ζ z)).complexToReal_fderiv.comp z hζ
  have h2 : HasFDerivAt c ((Complex.exp (ζ z) • (1 : ℂ →L[ℝ] ℂ)).comp ζ') z :=
    h1.congr_of_eventuallyEq (h.mono fun y hy => hy.symm)
  have h3 := h2.unique hc'
  intro v w hvw
  apply ic
  rw [← h3]
  simp [hvw]

theorem surjective_fderiv_of_comp_eventuallyEq_analytic {Z ψ G : ℂ → ℂ} {z0 : ℂ} (hZ : DifferentiableAt ℝ Z (ψ z0)) (hψ : DifferentiableAt ℝ ψ z0)
    (hG : AnalyticAt ℂ G z0) (hG0 : deriv G z0 ≠ 0) (h : ∀ᶠ y in 𝓝 z0, Z (ψ y) = G y) :
    Function.Surjective (fderiv ℝ Z (ψ z0)) := by
  have h1 : HasFDerivAt (Z ∘ ψ) ((fderiv ℝ Z (ψ z0)).comp (fderiv ℝ ψ z0)) z0 :=
    hZ.hasFDerivAt.comp z0 hψ.hasFDerivAt
  have h2 : HasFDerivAt G (deriv G z0 • (1 : ℂ →L[ℝ] ℂ)) z0 :=
    hG.differentiableAt.hasDerivAt.complexToReal_fderiv
  have h3 : HasFDerivAt G ((fderiv ℝ Z (ψ z0)).comp (fderiv ℝ ψ z0)) z0 :=
    h1.congr_of_eventuallyEq (h.mono fun y hy => hy.symm)
  have h4 := h3.unique h2
  intro w
  refine ⟨fderiv ℝ ψ z0 (w / deriv G z0), ?_⟩
  have := congrArg (fun T : ℂ →L[ℝ] ℂ => T (w / deriv G z0)) h4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    smul_eq_mul] at this
  rw [this]
  simp [mul_div_cancel₀, hG0]

theorem injective_fderiv_of_eventuallyEq_analytic_comp {Z ζ G : ℂ → ℂ} {z : ℂ} {ζ' : ℂ →L[ℝ] ℂ} (hZ : DifferentiableAt ℝ Z z)
    (hG : AnalyticAt ℂ G (Z z)) (hζ : HasFDerivAt ζ ζ' z) (hi : Function.Injective ζ')
    (h : ∀ᶠ y in 𝓝 z, ζ y = G (Z y)) : Function.Injective (fderiv ℝ Z z) := by
  have h1 : HasFDerivAt (G ∘ Z) ((deriv G (Z z) • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ Z z)) z :=
    hG.differentiableAt.hasDerivAt.complexToReal_fderiv.comp z hZ.hasFDerivAt
  have h2 : HasFDerivAt ζ ((deriv G (Z z) • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ Z z)) z :=
    h1.congr_of_eventuallyEq h
  have h3 := hζ.unique h2
  intro v w hvw
  apply hi
  rw [h3]
  simp [hvw]

end MonopoleEquations.BaseCoordinateInvertibility
