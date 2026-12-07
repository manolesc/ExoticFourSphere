import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
open scoped ContDiff Topology Real
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

def sincSum (y : ℝ) : ℝ := Real.sinc (π * y) + Real.sinc (π * (1 - y))

def sincLogProfile (y : ℝ) : ℝ := -2 * Real.log y - Real.log (sincSum y)

structure SincLogProfileProperties : Prop where
  contDiff_sincSum : ContDiff ℝ ∞ sincSum
  sincSum_pos : ∀ y, -1 < y → y < 2 → 0 < sincSum y
  sincSum_one_sub : ∀ y, sincSum (1 - y) = sincSum y
  sincSum_zero_and_sincSum_one : sincSum 0 = 1 ∧ sincSum 1 = 1
  exists_pos_le_sincSum_le_two : ∃ c > 0, ∀ y ∈ Icc (-1 / 2 : ℝ) (3 / 2), c ≤ sincSum y ∧ sincSum y ≤ 2
  sincSum_eq_sin_div : ∀ y, y ≠ 0 → y ≠ 1 → sincSum y = Real.sin (π * y) / (π * y * (1 - y))
  eq_neg_log_sub_log_sinc : ∀ y, 0 < y → y < 2 → sincLogProfile y = -Real.log y - Real.log (Real.sinc (π * (1 - y)))
  contDiffOn : ContDiffOn ℝ ∞ sincLogProfile (Ioo 0 2)
  sincLogProfile_one : sincLogProfile 1 = 0
  add_apply_one_sub : ∀ y, 0 < y → y < 1 → sincLogProfile y + sincLogProfile (1 - y) = -2 * Real.log (Real.sin (π * y) / π)
  deriv_le_neg_inv : ∀ y, 0 < y → y ≤ 1 → deriv sincLogProfile y ≤ -1 / y
  inv_sq_le_deriv_deriv : ∀ y, 0 < y → y < 2 → 1 / y ^ 2 ≤ deriv (deriv sincLogProfile) y
  exists_abs_deriv_le_deriv_deriv_le : ∃ C, ∀ y, 0 < y → y ≤ 3 / 2 → |deriv sincLogProfile y| ≤ C / y ∧ deriv (deriv sincLogProfile) y ≤ C / y ^ 2
  deriv_deriv_add_deriv_deriv_one_sub : ∀ y, 0 < y → y < 1 → deriv (deriv sincLogProfile) y + deriv (deriv sincLogProfile) (1 - y) = 2 * (π / Real.sin (π * y)) ^ 2
  hasUniformDerivBounds_rescaled : ∀ k : ℕ, HasUniformDerivBounds k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) 1
    fun y₀ t => sincLogProfile (y₀ * t) + 2 * Real.log y₀
  hasUniformDerivBounds_log_sincSum_rescaled : ∀ k : ℕ, HasUniformDerivBounds k (fun _ : Ioc (0 : ℝ) 1 => Icc (1 / 2 : ℝ) (3 / 2)) (fun y₀ => y₀)
    fun y₀ t => Real.log (sincSum (y₀ * t))

structure IsNeckCoordinate (G Gi : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G (Ioo 0 1)
  deriv_pos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < deriv G y
  strictMonoOn : StrictMonoOn G (Ioo 0 1)
  apply_one_sub : ∀ y, G (1 - y) = -G y
  apply_eq_neg_inv_of_le : ∀ y, 0 < y → y ≤ 1 / 4 → G y = -1 / y
  contDiff_inverse : ContDiff ℝ ∞ Gi
  inverse_mem_Ioo : ∀ t, Gi t ∈ Ioo (0 : ℝ) 1
  inverse_apply_apply : ∀ y ∈ Ioo (0 : ℝ) 1, Gi (G y) = y
  apply_inverse_apply : ∀ t, G (Gi t) = t
  inverse_neg : ∀ t, Gi (-t) = 1 - Gi t
  inverse_eq_neg_inv_of_le : ∀ t, t ≤ -4 → Gi t = -1 / t

def ExistsNeckCoordinate : Prop := ∃ G Gi, IsNeckCoordinate G Gi

def neckRescale (G Gi : ℝ → ℝ) (A A' x : ℝ) : ℝ := A' * Gi (A' / A * G (x / A))

def NeckRescaleProperties : Prop := ∀ G Gi, IsNeckCoordinate G Gi →
  (∀ A A' x, 0 < A → 0 < A' → x ∈ Ioo 0 A → neckRescale G Gi A A' x ∈ Ioo 0 A' ∧
    neckRescale G Gi A A x = x ∧ neckRescale G Gi A A' (A - x) = A' - neckRescale G Gi A A' x ∧
    (∀ A'', 0 < A'' → neckRescale G Gi A' A'' (neckRescale G Gi A A' x) = neckRescale G Gi A A'' x) ∧
    (x ≤ A / 4 → x ≤ A' / 4 → neckRescale G Gi A A' x = x) ∧ 0 < deriv (neckRescale G Gi A A') x) ∧
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => neckRescale G Gi p.1 p.2.1 p.2.2)
    {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.1} ∧
  ∀ (K : ℝ) (k : ℕ), 1 ≤ K → ∃ c > 0,
    HasUniformDerivBounds k (fun p : {p : ℝ × ℝ × ℝ // 0 < p.1 ∧ p.1 ≤ K * p.2.1 ∧ p.2.1 ≤ K * p.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 2 / 3 * p.1} =>
        closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) 1
      (fun p t => neckRescale G Gi (p.1.1 * t.1) (p.1.2.1 * t.2.1) (p.1.2.2 * t.2.2) / p.1.2.2) ∧
    ∀ A A' x, 0 < A → A ≤ 2 * K * A' → A' ≤ 2 * K * A → 0 < x → x ≤ 5 / 6 * A →
      c ≤ deriv (neckRescale G Gi A A') x ∧ c * x ≤ neckRescale G Gi A A' x

def ExistsSmoothParametricInverse : Prop := ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (a b : E → ℝ) (f : E × ℝ → ℝ), IsOpen U → ContinuousOn a U → ContinuousOn b U →
    ContDiffOn ℝ ∞ f {p | p.1 ∈ U ∧ a p.1 < p.2 ∧ p.2 < b p.1} →
    (∀ p ∈ U, ∀ x ∈ Ioo (a p) (b p), 0 < deriv (fun y => f (p, y)) x) →
  ∃ g : E × ℝ → ℝ, IsOpen {q : E × ℝ | q.1 ∈ U ∧ ∃ x ∈ Ioo (a q.1) (b q.1), f (q.1, x) = q.2} ∧
    ContDiffOn ℝ ∞ g {q | q.1 ∈ U ∧ ∃ x ∈ Ioo (a q.1) (b q.1), f (q.1, x) = q.2} ∧
    ∀ p ∈ U, ∀ x ∈ Ioo (a p) (b p), g (p, f (p, x)) = x

end MonopoleEquations
