import MonopoleEquations.WeightedAnalysis.TorusExpAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolarRotationInner
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem hasDerivAt_polarPoint (r θ : ℝ) : HasDerivAt (polarPoint r) (Complex.I * polarPoint r θ) θ := by
  have h := (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).cexp.const_mul (r : ℂ)
  have e : (r : ℂ) * (Complex.exp (((id θ : ℝ) : ℂ) * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I)) =
      Complex.I * polarPoint r θ := by
    simp only [id, polarPoint, Complex.ofReal_one, one_mul]; ring
  exact h.congr_deriv e

theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  simp [polarPoint, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

theorem polarPoint_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : polarPoint r θ ≠ 0 := by
  intro h; have := norm_polarPoint hr.le θ; rw [h, norm_zero] at this; linarith

theorem polarPoint_zero (r : ℝ) : polarPoint r 0 = r := by simp [polarPoint]

theorem polarPoint_pi (r : ℝ) : polarPoint r Real.pi = -(r : ℂ) := by
  simp [polarPoint, Complex.exp_pi_mul_I]

theorem arg_polarPoint {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : Complex.arg (polarPoint r θ) = θ := by
  rw [polarPoint, Complex.arg_real_mul _ hr, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩]

theorem hasDerivAt_couplingScale_adjointAction_polarPoint (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (a : GaugeFactor 2 2 → ℝ) (ζ : ℂ → GaugeAlgebra) (r θ : ℝ)
    (hd : DifferentiableAt ℝ ζ (polarPoint r θ)) :
    HasDerivAt (fun θ => InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.adjointAction (torusExp y (-θ)) (ζ (polarPoint r θ))))
      (InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.adjointAction (torusExp y (-θ))
        (fderiv ℝ ζ (polarPoint r θ) (Complex.I * polarPoint r θ) - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ζ (polarPoint r θ))))) θ := by
  have hz := hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarPoint r θ)
  have hg : HasDerivAt (fun θ => torusExp y (-θ)) (-(InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y (-θ))) θ := by
    have := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 y (-θ)).scomp θ (hasDerivAt_neg θ)
    rw [neg_one_smul] at this
    exact this
  have hAd := ((InfinitesimalGaugeAlgebra.contDiff_adjointAction (r := 2) (s := 2)).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ hg
  have hv := (InfinitesimalGaugeAlgebra.couplingScale a).hasFDerivAt.comp_hasDerivAt θ (hAd.clm_apply hz)
  have hc := torusExp_mul_toGaugeAlgebra_comm hA y (-θ)
  have key : (InfinitesimalGaugeAlgebra.couplingScale a) (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (torusExp y (-θ)) (-(InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y (-θ))) (ζ (polarPoint r θ)) +
      InfinitesimalGaugeAlgebra.adjointAction (torusExp y (-θ)) (fderiv ℝ ζ (polarPoint r θ) (Complex.I * polarPoint r θ))) =
      InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.adjointAction (torusExp y (-θ))
        (fderiv ℝ ζ (polarPoint r θ) (Complex.I * polarPoint r θ) - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ζ (polarPoint r θ)))) := by
    rw [fderiv_adjointAction_of_commute _ _ _ hc, map_sub, neg_add_eq_sub]
  exact hv.congr_deriv key

theorem sq_norm_mul_add_couplingWeightedInner_eq (t : GaugeFactor 2 2 → ℝ) (L : ℂ →L[ℝ] GaugeAlgebra) (Y ξ : GaugeAlgebra) (z : ℂ) (hz : z ≠ 0) :
    ‖z‖ ^ 2 * (couplingWeightedInner t (L 1 + InfinitesimalGaugeAlgebra.bracket ((z.im / ‖z‖ ^ 2) • Y) ξ) (L 1 + InfinitesimalGaugeAlgebra.bracket ((z.im / ‖z‖ ^ 2) • Y) ξ) +
      couplingWeightedInner t (L Complex.I + InfinitesimalGaugeAlgebra.bracket (-(z.re / ‖z‖ ^ 2) • Y) ξ) (L Complex.I + InfinitesimalGaugeAlgebra.bracket (-(z.re / ‖z‖ ^ 2) • Y) ξ)) =
    couplingWeightedInner t (L z) (L z) + couplingWeightedInner t (L (Complex.I * z) - InfinitesimalGaugeAlgebra.bracket Y ξ) (L (Complex.I * z) - InfinitesimalGaugeAlgebra.bracket Y ξ) := by
  have e1 : L z = z.re • L 1 + z.im • L Complex.I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have e2 : L (Complex.I * z) = (-z.im) • L 1 + z.re • L Complex.I := by
    conv_lhs => rw [show Complex.I * z = (-z.im) • (1 : ℂ) + z.re • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn0 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    rw [← hn]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hz)
  rw [e1, e2, hn]
  simp only [couplingWeightedInner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [map_smul, ContinuousLinearMap.smul_apply, map_neg, ContinuousLinearMap.neg_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp
  ring

theorem coshWeight_le_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1 / 2) : coshWeight z ≤ 8 / 7 := by
  have h1 := Real.cosh_le_exp_half_sq z.re
  have h2 := Real.cosh_le_exp_half_sq z.im
  have hn : z.re ^ 2 + z.im ^ 2 < 1 / 4 := by
    have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← this]; nlinarith [norm_nonneg z]
  have h3 : Real.exp (1 / 8) < 1 / (1 - 1 / 8) := Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  calc coshWeight z = Real.cosh z.re * Real.cosh z.im := rfl
    _ ≤ Real.exp (z.re ^ 2 / 2) * Real.exp (z.im ^ 2 / 2) :=
        mul_le_mul h1 h2 (Real.cosh_pos _).le (Real.exp_pos _).le
    _ = Real.exp ((z.re ^ 2 + z.im ^ 2) / 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (1 / 8) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 8 / 7 := by linarith

end PolarRotationInner
end MonopoleEquations
