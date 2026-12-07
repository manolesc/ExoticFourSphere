import MonopoleEquations.RoundFourSphere.ModuliChartStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedSquareIntegral

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem integrable_inv_pow_four_mul_of_abs_le (g : RealFourSpace → ℝ) (hg : Continuous g) (hb : ∀ y, |g y| ≤ 1 + ‖y‖ ^ 2) :
    Integrable (fun y => (roundConformalFactor y ^ 4)⁻¹ * g y) := by
  have h6 : ((Module.finrank ℝ RealFourSpace : ℕ) : ℝ) < 6 := by simp; norm_num
  refine ((integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure RealFourSpace)) h6).const_mul 16).mono' ?_
    (Eventually.of_forall fun y => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact ((continuous_const.add ((continuous_norm).pow 2)).div_const 2 |>.pow 4 |>.inv₀
      fun y => (pow_pos (roundConformalFactor_pos y) 4).ne').mul hg
  · have ht : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have e1 : ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(6 : ℝ) / 2) = ((1 + ‖y‖ ^ 2) ^ 3)⁻¹ := by
      rw [show (-(6 : ℝ) / 2) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (pow_pos (roundConformalFactor_pos y) 4))]
    have hp : roundConformalFactor y ^ 4 = (1 + ‖y‖ ^ 2) ^ 4 / 16 := by unfold roundConformalFactor; ring
    rw [hp, inv_div]
    calc 16 / (1 + ‖y‖ ^ 2) ^ 4 * |g y| ≤ 16 / (1 + ‖y‖ ^ 2) ^ 4 * (1 + ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hb y) (by positivity)
      _ = 16 * ((1 + ‖y‖ ^ 2) ^ 3)⁻¹ := by field_simp

theorem continuous_inv_pow_four_mul (g : RealFourSpace → ℝ) (hg : Continuous g) : Continuous (fun y => (roundConformalFactor y ^ 4)⁻¹ * g y) := by
  refine Continuous.mul ?_ hg
  exact ((continuous_const.add ((continuous_norm).pow 2)).div_const 2 |>.pow 4 |>.inv₀
      fun y => (pow_pos (roundConformalFactor_pos y) 4).ne')

theorem norm_le_one_add_sq (y : RealFourSpace) : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]

theorem abs_apply_le_one_add_norm_sq (y : RealFourSpace) (j : Fin 4) : |y j| ≤ 1 + ‖y‖ ^ 2 := by
  refine le_trans ?_ (norm_le_one_add_sq y)
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j

theorem exists_continuousLinearMap_continuousMap_of_bounded {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (F : unitInterval → E →L[ℝ] W) (hc : ∀ x, Continuous fun σ => F σ x) (C : ℝ)
    (hC : ∀ σ, ‖F σ‖ ≤ C) : ∃ L : E →L[ℝ] C(unitInterval, W), ∀ x σ, L x σ = F σ x := by
  let L0 : E →ₗ[ℝ] C(unitInterval, W) :=
    { toFun := fun x => ⟨fun σ => F σ x, hc x⟩
      map_add' := fun x y => by ext σ; simp
      map_smul' := fun c x => by ext σ; simp }
  refine ⟨L0.mkContinuous (max C 0) fun x => ?_, fun x σ => rfl⟩
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun σ => ?_
  show ‖F σ x‖ ≤ max C 0 * ‖x‖
  exact ((F σ).le_opNorm x).trans (mul_le_mul_of_nonneg_right ((hC σ).trans (le_max_left _ _))
    (norm_nonneg _))

variable {r s : ℕ}

def ambientAlgebraStarCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => Prod.ext (funext fun i => by ext <;> simp)
      (funext fun i => by apply Complex.ext <;> simp) }

theorem contDiff_adjointAction : ContDiff ℝ ∞ (fun g : GaugeAmbientAlgebra r s => InfinitesimalGaugeAlgebra.adjointAction g) := by
  show ContDiff ℝ ∞ fun g : GaugeAmbientAlgebra r s =>
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) g (star g) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra
  refine contDiff_const.clm_comp (ContDiff.clm_comp ?_ contDiff_const)
  exact (contDiff_const.clm_apply contDiff_id).clm_apply (ambientAlgebraStarCLM (r := r) (s := s)).contDiff

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem selfDualTensorMap_apply (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap, piLpCLM]

theorem contDiff_selfDualTensorMap_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (f : E → W →L[ℝ] W') (w : E → SelfDualTensor W) (hf : ContDiff ℝ n f) (hw : ContDiff ℝ n w) :
    ContDiff ℝ n fun x => selfDualTensorMap 1 (f x) (w x) := by
  refine (contDiff_piLp 2).2 fun a => ?_
  have e : (fun x => (selfDualTensorMap 1 (f x) (w x)).ofLp a) = fun x => ∑ b, conjImMatrix 1 a b • f x (w x b) :=
    funext fun x => selfDualTensorMap_apply 1 (f x) (w x) a
  rw [e]
  exact ContDiff.sum fun b _ => (hf.clm_apply ((contDiff_piLp 2).1 hw b)).const_smul _
end

end WeightedSquareIntegral
end MonopoleEquations
