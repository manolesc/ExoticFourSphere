import MonopoleEquations.RadialAndCylinderGauges.PolarIntegralBounds
open scoped Real Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace DbarSupEstimate
open PlanarFieldEquations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialDeriv (f : ℂ → E) (z : ℂ) (r θ : ℝ) : E := Real.cos θ • derivAlongReal f (polarPoint z r θ) + Real.sin θ • derivAlongImag f (polarPoint z r θ)
def angularDerivDivRadius (f : ℂ → E) (z : ℂ) (r θ : ℝ) : E := (-Real.sin θ) • derivAlongReal f (polarPoint z r θ) + Real.cos θ • derivAlongImag f (polarPoint z r θ)

lemma hasDerivAt_comp_polarPoint_radius {f : ℂ → E} (hf : Differentiable ℝ f) (z : ℂ) (r θ : ℝ) :
    HasDerivAt (fun r => f (polarPoint z r θ)) (radialDeriv f z r θ) r := by
  have hP : HasDerivAt (fun r : ℝ => polarPoint z r θ) ((Real.cos θ : ℂ) + Real.sin θ * Complex.I) r := by
    simp only [polarPoint_apply]
    have := (((hasDerivAt_id r).ofReal_comp).mul_const
      ((Real.cos θ : ℂ) + Real.sin θ * Complex.I)).const_add z
    simpa using this
  refine ((hf (polarPoint z r θ)).hasFDerivAt.comp_hasDerivAt r hP).congr_deriv ?_
  have e : ((Real.cos θ : ℂ) + Real.sin θ * Complex.I) = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    simp [Complex.real_smul]
  rw [e, map_add, map_smul, map_smul]; rfl

lemma hasDerivAt_comp_polarPoint_angle {f : ℂ → E} (hf : Differentiable ℝ f) (z : ℂ) (r θ : ℝ) :
    HasDerivAt (fun θ => f (polarPoint z r θ)) (r • angularDerivDivRadius f z r θ) θ := by
  have hP : HasDerivAt (fun θ : ℝ => polarPoint z r θ)
      ((r : ℂ) * (-(Real.sin θ : ℂ) + Real.cos θ * Complex.I)) θ := by
    simp only [polarPoint_apply]
    have := ((((Real.hasDerivAt_cos θ).ofReal_comp).add
      (((Real.hasDerivAt_sin θ).ofReal_comp).mul_const Complex.I)).const_mul (r : ℂ)).const_add z
    simpa using this
  refine ((hf (polarPoint z r θ)).hasFDerivAt.comp_hasDerivAt θ hP).congr_deriv ?_
  have e : ((r : ℂ) * (-(Real.sin θ : ℂ) + Real.cos θ * Complex.I)) =
      (r * -Real.sin θ) • (1 : ℂ) + (r * Real.cos θ) • Complex.I := by
    simp [Complex.real_smul]; ring
  rw [e, map_add, map_smul, map_smul, angularDerivDivRadius, smul_add, smul_smul, smul_smul]; rfl

lemma continuous_derivAlongReal {f : ℂ → E} (hf : ContDiff ℝ 1 f) : Continuous (derivAlongReal f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_derivAlongImag {f : ℂ → E} (hf : ContDiff ℝ 1 f) : Continuous (derivAlongImag f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_radialDeriv_uncurry {f : ℂ → E} (hf : ContDiff ℝ 1 f) (z : ℂ) :
    Continuous (fun p : ℝ × ℝ => radialDeriv f z p.1 p.2) := by
  have h1 := continuous_derivAlongReal hf; have h2 := continuous_derivAlongImag hf
  unfold radialDeriv; fun_prop

lemma continuous_angularDerivDivRadius_uncurry {f : ℂ → E} (hf : ContDiff ℝ 1 f) (z : ℂ) :
    Continuous (fun p : ℝ × ℝ => angularDerivDivRadius f z p.1 p.2) := by
  have h1 := continuous_derivAlongReal hf; have h2 := continuous_derivAlongImag hf
  unfold angularDerivDivRadius; fun_prop

lemma norm_apply_of_isOrthogonalComplexStructure {J : E →L[ℝ] E} (hJ : PlanarFieldEquations.IsOrthogonalComplexStructure J) (v : E) : ‖J v‖ = ‖v‖ := by
  have h : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ.2, hJ.1, inner_neg_right, neg_neg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma radialDeriv_sub_angularDerivDivRadius_eq {J : E →L[ℝ] E} (hJ : PlanarFieldEquations.IsOrthogonalComplexStructure J) (f : ℂ → E) (z : ℂ) (r θ : ℝ) :
    radialDeriv f z r θ - J (angularDerivDivRadius f z r θ) =
      Real.cos θ • PlanarFieldEquations.dbar J f (polarPoint z r θ) + Real.sin θ • J (PlanarFieldEquations.dbar J f (polarPoint z r θ)) := by
  simp only [radialDeriv, angularDerivDivRadius, PlanarFieldEquations.dbar, map_add, map_sub, map_smul, hJ.1]
  module

lemma norm_radialDeriv_sub_angularDerivDivRadius_le {J : E →L[ℝ] E} (hJ : PlanarFieldEquations.IsOrthogonalComplexStructure J) (f : ℂ → E) (z : ℂ) (r θ : ℝ) :
    ‖radialDeriv f z r θ - J (angularDerivDivRadius f z r θ)‖ ≤ 2 * ‖PlanarFieldEquations.dbar J f (polarPoint z r θ)‖ := by
  rw [radialDeriv_sub_angularDerivDivRadius_eq hJ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_apply_of_isOrthogonalComplexStructure hJ, Real.norm_eq_abs, Real.norm_eq_abs]
  have := Real.abs_cos_le_one θ; have := Real.abs_sin_le_one θ
  have := norm_nonneg (PlanarFieldEquations.dbar J f (polarPoint z r θ))
  nlinarith

lemma integral_radialDeriv_sq_eq_neg [CompleteSpace E] {f : ℂ → E} (hf : ContDiff ℝ 1 f) (z : ℂ) (θ U : ℝ) (hU : f (polarPoint z (U ^ 2) θ) = 0) :
    ∫ u in (0:ℝ)..U, (2 * u) • radialDeriv f z (u ^ 2) θ = - f z := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => f (polarPoint z (u ^ 2) θ)) ((2 * u) • radialDeriv f z (u ^ 2) θ) u := by
    intro u
    refine ((hasDerivAt_comp_polarPoint_radius hfd z (u ^ 2) θ).scomp u (hasDerivAt_pow 2 u)).congr_deriv ?_
    simp
  have hc : Continuous (fun u : ℝ => (2 * u) • radialDeriv f z (u ^ 2) θ) :=
    (continuous_const.mul continuous_id).smul
      ((continuous_radialDeriv_uncurry hf z).comp (f := fun u : ℝ => (u ^ 2, θ)) (by fun_prop))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  simp [hU, polarPoint_zero]

lemma integral_angularDerivDivRadius_eq_zero [CompleteSpace E] {f : ℂ → E} (hf : ContDiff ℝ 1 f) (z : ℂ) (u : ℝ) :
    ∫ θ in (-π)..π, (2 * u) • angularDerivDivRadius f z (u ^ 2) θ = 0 := by
  rw [intervalIntegral.integral_smul]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hc : Continuous (fun θ : ℝ => (u ^ 2) • angularDerivDivRadius f z (u ^ 2) θ) :=
    continuous_const.smul ((continuous_angularDerivDivRadius_uncurry hf z).comp (f := fun θ : ℝ => (u ^ 2, θ)) (by fun_prop))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (fun θ _ => hasDerivAt_comp_polarPoint_angle hfd z (u ^ 2) θ) (hc.intervalIntegrable _ _)
  beta_reduce at h
  have hper : polarPoint z (u ^ 2) π = polarPoint z (u ^ 2) (-π) := by simp [polarPoint_apply]
  rw [hper, sub_self, intervalIntegral.integral_smul] at h
  rw [(smul_eq_zero.1 h).resolve_left (pow_ne_zero 2 hu), smul_zero]

lemma norm_le_integral_norm_dbar_polar [CompleteSpace E] {J : E →L[ℝ] E} (hJ : PlanarFieldEquations.IsOrthogonalComplexStructure J) {f : ℂ → E} (hf : ContDiff ℝ 1 f)
    (z : ℂ) {U : ℝ} (hU0 : 0 ≤ U) (hU : ∀ θ, f (polarPoint z (U ^ 2) θ) = 0) :
    ‖f z‖ ≤ ∫ θ in (-π)..π, ∫ u in (0:ℝ)..U, 4 * u * ‖PlanarFieldEquations.dbar J f (polarPoint z (u ^ 2) θ)‖ := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have cA := continuous_radialDeriv_uncurry hf z
  have cB := continuous_angularDerivDivRadius_uncurry hf z
  have hdb : Continuous (PlanarFieldEquations.dbar J f) := by
    unfold PlanarFieldEquations.dbar; have := continuous_derivAlongReal hf; have := continuous_derivAlongImag hf; fun_prop
  have h1 : Continuous (fun p : ℝ × ℝ => radialDeriv f z (p.2 ^ 2) p.1) :=
    cA.comp (f := fun p : ℝ × ℝ => (p.2 ^ 2, p.1)) (by fun_prop)
  have h2 : Continuous (fun p : ℝ × ℝ => angularDerivDivRadius f z (p.2 ^ 2) p.1) :=
    cB.comp (f := fun p : ℝ × ℝ => (p.2 ^ 2, p.1)) (by fun_prop)
  have c0 : Continuous (fun p : ℝ × ℝ => (2 * p.2) • radialDeriv f z (p.2 ^ 2) p.1) := by fun_prop
  have c2 : Continuous (fun p : ℝ × ℝ => (2 * p.2) • angularDerivDivRadius f z (p.2 ^ 2) p.1) := by fun_prop
  have e1 : ∀ θ, ∫ u in (0:ℝ)..U, (2 * u) • (radialDeriv f z (u ^ 2) θ - J (angularDerivDivRadius f z (u ^ 2) θ)) =
      - f z - J (∫ u in (0:ℝ)..U, (2 * u) • angularDerivDivRadius f z (u ^ 2) θ) := by
    intro θ
    have s0 : Continuous (fun u : ℝ => (2 * u) • radialDeriv f z (u ^ 2) θ) :=
      c0.comp (f := fun u : ℝ => (θ, u)) (by fun_prop)
    have s2 : Continuous (fun u : ℝ => (2 * u) • angularDerivDivRadius f z (u ^ 2) θ) :=
      c2.comp (f := fun u : ℝ => (θ, u)) (by fun_prop)
    have iJ : IntervalIntegrable (fun u : ℝ => J ((2 * u) • angularDerivDivRadius f z (u ^ 2) θ)) volume 0 U :=
      (J.continuous.comp s2).intervalIntegrable _ _
    rw [← integral_radialDeriv_sq_eq_neg hf z θ U (hU θ), ← ContinuousLinearMap.intervalIntegral_comp_comm J (s2.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub (s0.intervalIntegrable _ _) iJ]
    congr 1; ext u; rw [map_smul, smul_sub]
  have cI : Continuous (fun θ => ∫ u in (0:ℝ)..U, (2 * u) • angularDerivDivRadius f z (u ^ 2) θ) :=
    continuous_intervalIntegral_of_continuous_uncurry (F := fun θ u => (2 * u) • angularDerivDivRadius f z (u ^ 2) θ) c2 0 U
  have key : ∫ θ in (-π)..π, ∫ u in (0:ℝ)..U, (2 * u) • (radialDeriv f z (u ^ 2) θ - J (angularDerivDivRadius f z (u ^ 2) θ)) =
      (2 * π) • (- f z) := by
    have iJ : IntervalIntegrable (fun θ : ℝ => J (∫ u in (0:ℝ)..U, (2 * u) • angularDerivDivRadius f z (u ^ 2) θ)) volume (-π) π :=
      (J.continuous.comp cI).intervalIntegrable _ _
    simp_rw [e1]
    rw [intervalIntegral.integral_sub intervalIntegrable_const iJ,
      intervalIntegral.integral_const, ContinuousLinearMap.intervalIntegral_comp_comm J (cI.intervalIntegrable _ _),
      intervalIntegral_intervalIntegral_comm hpi hU0 (F := fun θ u => (2 * u) • angularDerivDivRadius f z (u ^ 2) θ) c2]
    simp only [integral_angularDerivDivRadius_eq_zero hf z, intervalIntegral.integral_zero, map_zero, sub_zero]
    congr 1; ring
  have hnorm : ‖f z‖ ≤ ‖∫ θ in (-π)..π, ∫ u in (0:ℝ)..U,
      (2 * u) • (radialDeriv f z (u ^ 2) θ - J (angularDerivDivRadius f z (u ^ 2) θ))‖ := by
    rw [key, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    have := norm_nonneg (f z); have := Real.pi_gt_three; nlinarith
  refine hnorm.trans ?_
  have cR : Continuous (fun θ => ∫ u in (0:ℝ)..U, 4 * u * ‖PlanarFieldEquations.dbar J f (polarPoint z (u ^ 2) θ)‖) :=
    continuous_intervalIntegral_of_continuous_uncurry (F := fun θ u => 4 * u * ‖PlanarFieldEquations.dbar J f (polarPoint z (u ^ 2) θ)‖) (by fun_prop) 0 U
  refine intervalIntegral.norm_integral_le_of_norm_le hpi (Eventually.of_forall fun θ _ => ?_)
    (cR.intervalIntegrable _ _)
  have s1 : Continuous (fun u : ℝ => 4 * u * ‖PlanarFieldEquations.dbar J f (polarPoint z (u ^ 2) θ)‖) := by fun_prop
  refine intervalIntegral.norm_integral_le_of_norm_le hU0 (Eventually.of_forall fun u hu => ?_)
    (s1.intervalIntegrable _ _)
  rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.1])]
  have := norm_radialDeriv_sub_angularDerivDivRadius_le hJ f z (u ^ 2) θ
  calc 2 * u * ‖radialDeriv f z (u ^ 2) θ - J (angularDerivDivRadius f z (u ^ 2) θ)‖
      ≤ 2 * u * (2 * ‖PlanarFieldEquations.dbar J f (polarPoint z (u ^ 2) θ)‖) :=
        mul_le_mul_of_nonneg_left this (by linarith [hu.1])
    _ = _ := by ring

end DbarSupEstimate
end MonopoleEquations
