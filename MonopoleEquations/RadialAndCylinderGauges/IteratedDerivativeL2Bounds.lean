import MonopoleEquations.RadialAndCylinderGauges.BumpCutoffIteratedDerivBounds
import MonopoleEquations.RadialAndCylinderGauges.IteratedDerivativeSquareSums
import MonopoleEquations.RadialAndCylinderGauges.RecursiveSquareInequality
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.PlanarIteratedPartialDerivSum

theorem tsupport_iteratedPartialDeriv_subset {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] :
    ∀ (τ : List Bool) (g : ℂ → A), tsupport (iteratedPartialDeriv τ g) ⊆ tsupport g
  | [], _ => subset_rfl
  | b :: τ, g => (tsupport_iteratedPartialDeriv_subset τ (partialDeriv b g)).trans (tsupport_fderiv_apply_subset ℝ _)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sqNormIteratedDerivSum_nonneg (g : ℂ → E) (n : ℕ) : 0 ≤ sqNormIteratedDerivSum g n :=
  sumBoolTuples_nonneg _ _ fun _ => integral_nonneg fun _ => sq_nonneg _

theorem sqNormIteratedDerivSum_succ_sq_le (hD : DbarIntegralIdentities) (g : ℂ → E) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (k : ℕ) :
    sqNormIteratedDerivSum g (k + 1) ^ 2 ≤ 8 * sqNormIteratedDerivSum g k * sqNormIteratedDerivSum g (k + 2) :=
  sq_le_eight_mul_mul_of_forall_le _ _ _ (sqNormIteratedDerivSum_nonneg g _) (sqNormIteratedDerivSum_nonneg g _) (sqNormIteratedDerivSum_nonneg g _)
    fun l hl => sqNormIteratedDerivSum_succ_le hD g hg hgs k l hl

theorem integral_norm_sq_iteratedFDeriv_le (g : ℂ → E) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (n : ℕ) :
    ∫ z, ‖iteratedFDeriv ℝ n g z‖ ^ 2 ≤ 2 ^ n * sqNormIteratedDerivSum g n := by
  have hI : ∀ τ, Integrable (fun z => ‖iteratedPartialDeriv τ g z‖ ^ 2) := fun τ =>
    integrable_norm_sq_of_hasCompactSupport (contDiff_iteratedPartialDeriv τ hg).continuous (hasCompactSupport_iteratedPartialDeriv τ hgs)
  obtain ⟨hint, heq⟩ := integrable_and_integral_sumBoolTuples n (fun τ z => ‖iteratedPartialDeriv τ g z‖ ^ 2) hI
  have hD : Integrable (fun z => ‖iteratedFDeriv ℝ n g z‖ ^ 2) :=
    integrable_norm_sq_of_hasCompactSupport (hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)) (hgs.iteratedFDeriv n)
  calc ∫ z, ‖iteratedFDeriv ℝ n g z‖ ^ 2 ≤ ∫ z, 2 ^ n * sumBoolTuples n (fun τ => ‖iteratedPartialDeriv τ g z‖ ^ 2) := by
        refine integral_mono hD (hint.const_mul _) fun z => ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedFDeriv_le_sumBoolTuples n g hg z) 2).trans (sq_sumBoolTuples_le n _)
    _ = 2 ^ n * sqNormIteratedDerivSum g n := by rw [integral_const_mul, heq]; rfl

theorem sqNormIteratedDerivSum_le_of_norm_iteratedFDeriv_le (g : ℂ → E) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (z₀ : ℂ)
    (hsupp : tsupport g ⊆ ball z₀ 1) (m : ℕ) (c : ℝ)
    (hc : ∀ y ∈ ball z₀ 1, ‖iteratedFDeriv ℝ m g y‖ ≤ c) :
    sqNormIteratedDerivSum g m ≤ 2 ^ m * (c ^ 2 * volume.real (ball (0 : ℂ) 1)) := by
  rw [sqNormIteratedDerivSum, ← sumBoolTuples_const]
  refine sumBoolTuples_mono m _ _ fun τ hτ => ?_
  have hz : ∀ z, z ∉ ball z₀ 1 → ‖iteratedPartialDeriv τ g z‖ ^ 2 = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsupp (tsupport_iteratedPartialDeriv_subset τ g h)))]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hV : volume.real (ball z₀ 1) = volume.real (ball (0 : ℂ) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  calc ∫ z in ball z₀ 1, ‖iteratedPartialDeriv τ g z‖ ^ 2 ≤ ∫ z in ball z₀ 1, c ^ 2 := by
        refine setIntegral_mono_on (integrable_norm_sq_of_hasCompactSupport (contDiff_iteratedPartialDeriv τ hg).continuous (hasCompactSupport_iteratedPartialDeriv τ hgs)).integrableOn
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun y hy => ?_
        have h1 := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv τ g hg y
        rw [hτ] at h1
        exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans (hc y hy)) 2
    _ = _ := by rw [setIntegral_const, smul_eq_mul, hV, mul_comm]

end

end MonopoleEquations.PlanarIteratedPartialDerivSum
