import MonopoleEquations.WeightedAnalysis.MollifierCommutatorDerivativeL2Bound
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace PlanarMollifierCommutator
open WeightedPuncturedPlane

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem scaledJetNormSq_nonneg (k : ℕ) (h : ℂ → V) (z : ℂ) : 0 ≤ scaledJetNormSq k h z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weightedNormIntegrand_nonneg (hG : ∀ z, 1 ≤ slowWeight z) (p : ℝ) (k : ℕ) (h : ℂ → V) (z : ℂ) : 0 ≤ weightedNormIntegrand p k h z :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hG z]) _) (scaledJetNormSq_nonneg k h z)) (sq_nonneg _)

theorem scaledJetNormSq_le_sum {z : ℂ} (h0 : 0 ≤ lengthScale z) (h1 : lengthScale z ≤ 1) (k : ℕ) (h : ℂ → V) :
    scaledJetNormSq k h z ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j h z‖ ^ 2 := by
  unfold scaledJetNormSq
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow]
  have : (lengthScale z ^ j) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg h0 j) (pow_le_one₀ h0 h1)
  exact mul_le_of_le_one_left (sq_nonneg _) this

theorem lengthScale_pow_mul_sum_le_scaledJetNormSq {z : ℂ} (h0 : 0 ≤ lengthScale z) (h1 : lengthScale z ≤ 1) (k : ℕ) (h : ℂ → V) :
    lengthScale z ^ (2 * k) * ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j h z‖ ^ 2 ≤ scaledJetNormSq k h z := by
  unfold scaledJetNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := by simp at hj; omega
  have : lengthScale z ^ (2 * k) ≤ lengthScale z ^ (2 * j) := pow_le_pow_of_le_one h0 h1 (by omega)
  calc lengthScale z ^ (2 * k) * ‖iteratedFDeriv ℝ j h z‖ ^ 2 ≤ lengthScale z ^ (2 * j) * ‖iteratedFDeriv ℝ j h z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = (lengthScale z ^ j * ‖iteratedFDeriv ℝ j h z‖) ^ 2 := by ring

theorem scaledJetNormSq_eq_zero_of_eventuallyEq_zero (hJ : ScaledJetCalculus) (k : ℕ) (h : ℂ → V) (z : ℂ) (hev : h =ᶠ[𝓝 z] 0) : scaledJetNormSq k h z = 0 := by
  rw [(hJ V V V k).2.1 h 0 z hev]
  simp [scaledJetNormSq]

end
end PlanarMollifierCommutator
end MonopoleEquations
