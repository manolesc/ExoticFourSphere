import MonopoleEquations.RoundFourSphere.FirstOrderOperatorIntegrationByParts
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointL2Kernel

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem integrable_one_add_norm_sq_inv_pow {n : ℕ} (hn : 3 ≤ n) :
    Integrable (fun y : RealFourSpace => ((1 + ‖y‖ ^ 2)⁻¹) ^ n) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := integrable_rpow_neg_one_add_norm_sq (E := RealFourSpace) (μ := (volume : Measure RealFourSpace)) (r := 2 * n)
    (by simp; linarith)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [show -(2 * (n : ℝ)) / 2 = -(n : ℝ) by ring, Real.rpow_neg (by positivity), Real.rpow_natCast,
    inv_pow]

theorem integrable_norm_sq_of_le_decay {u : RealFourSpace → W} (hu : Continuous u) {n : ℕ} (hn : 3 ≤ n) {C : ℝ}
    (hC : ∀ y, ‖u y‖ ^ 2 ≤ C * ((1 + ‖y‖ ^ 2)⁻¹) ^ n) : Integrable fun y => ‖u y‖ ^ 2 :=
  ((integrable_one_add_norm_sq_inv_pow hn).const_mul C).mono' (hu.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (by positivity)]; exact hC y)

theorem integrable_norm_sq_clm_apply (L : W →L[ℝ] W') {u : RealFourSpace → W} (hu : Continuous u)
    (iu : Integrable fun y => ‖u y‖ ^ 2) : Integrable fun y => ‖L (u y)‖ ^ 2 :=
  (iu.const_mul (‖L‖ ^ 2)).mono' ((L.continuous.comp hu).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2)

theorem norm_mul_inner_le {c : ℝ} {M : ℝ} (hM : |c| ≤ M) (f g : W) :
    ‖c * ⟪f, g⟫‖ ≤ M * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_real_inner_le_norm f g
  have h2 : ‖f‖ * ‖g‖ ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
    nlinarith [sq_nonneg (‖f‖ - ‖g‖), norm_nonneg f, norm_nonneg g]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  calc |c| * |⟪f, g⟫| ≤ M * (‖f‖ * ‖g‖) := mul_le_mul hM h1 (abs_nonneg _) hM0
    _ ≤ M * (‖f‖ ^ 2 + ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hM0

theorem integrable_mul_inner {c : RealFourSpace → ℝ} {f g : RealFourSpace → W} (hc : AEStronglyMeasurable c volume) {M : ℝ}
    (hM : ∀ y, |c y| ≤ M) (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (if2 : Integrable fun y => ‖f y‖ ^ 2) (ig2 : Integrable fun y => ‖g y‖ ^ 2) :
    Integrable fun y => c y * ⟪f y, g y⟫ :=
  ((if2.add ig2).const_mul M).mono' (hc.mul (hf.inner hg))
    (Eventually.of_forall fun y => norm_mul_inner_le (hM y) (f y) (g y))

theorem norm_integral_mul_inner_le {c : RealFourSpace → ℝ} {f g : RealFourSpace → W} {M : ℝ} (hM : ∀ y, |c y| ≤ M)
    (if2 : Integrable fun y => ‖f y‖ ^ 2) (ig2 : Integrable fun y => ‖g y‖ ^ 2) :
    ‖∫ y, c y * ⟪f y, g y⟫‖ ≤ M * ∫ y, (‖f y‖ ^ 2 + ‖g y‖ ^ 2) := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((if2.add ig2).const_mul M)
    (Eventually.of_forall fun y => norm_mul_inner_le (hM y) (f y) (g y))

theorem integrable_inner {f g : RealFourSpace → W} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (if2 : Integrable fun y => ‖f y‖ ^ 2)
    (ig2 : Integrable fun y => ‖g y‖ ^ 2) : Integrable fun y => ⟪f y, g y⟫ := by
  simpa using integrable_mul_inner (c := fun _ => (1 : ℝ)) aestronglyMeasurable_const
    (M := 1) (fun _ => by simp) hf hg if2 ig2

end ChiralAdjointL2Kernel
end MonopoleEquations
