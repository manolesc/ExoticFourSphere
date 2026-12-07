import MonopoleEquations.WeightedAnalysis.AnticommutingAdjointNormBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimates
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem radial_adjoint_firstOrderOperator_eq_of_lengthScale_eq_norm (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (horth : ∀ i j, γs i ∘L γ j = if i = j then 1 else 0) (B : ℂ → W →L[ℝ] W') (f : ℂ → W)
    (z : ℂ) (hz : z ≠ 0) (hl : lengthScale z = ‖z‖) :
    (z.re / ‖z‖) • γs 0 (firstOrderOperator γ B f z) + (z.im / ‖z‖) • γs 1 (firstOrderOperator γ B f z) =
      fderiv ℝ f z z + ((z.re / ‖z‖) • γs 0 ∘L B z + (z.im / ‖z‖) • γs 1 ∘L B z) (f z) := by
  have hz' : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
  have hdec : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  have hD : fderiv ℝ f z z = z.re • fderiv ℝ f z 1 + z.im • fderiv ℝ f z Complex.I := by
    have := congrArg (fderiv ℝ f z) hdec
    rw [map_add, map_smul, map_smul] at this
    exact this
  have hx : z.re / ‖z‖ * ‖z‖ = z.re := div_mul_cancel₀ _ hz'
  have hy : z.im / ‖z‖ * ‖z‖ = z.im := div_mul_cancel₀ _ hz'
  rw [hD]
  simp only [firstOrderOperator, hl, Fin.sum_univ_two, coordDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_smul, adjoint_apply_apply_eq_ite γ γs horth, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  simp only [smul_add, smul_smul, hx, hy]
  simp
  abel

theorem adjoint_firstOrderOperator_eq_of_lengthScale_eq_one (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (horth : ∀ i j, γs i ∘L γ j = if i = j then 1 else 0) (B : ℂ → W →L[ℝ] W') (f : ℂ → W)
    (z : ℂ) (hl : lengthScale z = 1)
    (h0 : γs 0 ∘L B z = -(Real.tanh z.re / 2) • (1 : W →L[ℝ] W))
    (h1 : γs 1 ∘L B z = -(Real.tanh z.im / 2) • (1 : W →L[ℝ] W)) :
    γs 0 (firstOrderOperator γ B f z) = fderiv ℝ f z 1 - (Real.tanh z.re / 2) • f z ∧
    γs 1 (firstOrderOperator γ B f z) = fderiv ℝ f z Complex.I - (Real.tanh z.im / 2) • f z := by
  have e0 := congrArg (fun T => T (f z)) h0
  have e1 := congrArg (fun T => T (f z)) h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply] at e0 e1
  simp only [firstOrderOperator, hl, one_smul, Fin.sum_univ_two, coordDirection, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, adjoint_apply_apply_eq_ite γ γs horth, e0, e1]
  simp only [show ((0 : Fin 2) = 1) = False by decide, show ((1 : Fin 2) = 0) = False by decide,
    if_false, if_true, add_zero, zero_add, neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_⟩ <;> first | trivial | rfl

end FirstOrderOperatorEstimates
end MonopoleEquations
