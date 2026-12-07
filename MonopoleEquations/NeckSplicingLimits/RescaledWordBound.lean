import MonopoleEquations.NeckSplicingLimits.IteratedCovariantDerivBounds

open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledWordBounds

def rescaledWordBound (Kw M : ℕ → ℝ) : ℕ → ℝ
  | 0 => Kw 0 ^ 2
  | m + 1 => |Kw m| * (1 + ∑ i ∈ Finset.range (m + 1), |M i|)

theorem sq_mul_pow_mul_le_rescaledWordBound (lam q : ℝ) (m k : ℕ) (Kw M jv : ℕ → ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hm : m ≤ k + 1) (hq' : 0 ≤ q) (hq0 : m = 0 → q ≤ Kw 0 ^ 2)
    (hq : ∀ m', m = m' + 1 → q ≤ Kw m' * (1 + ∑ i ∈ Finset.range (m' + 1), jv i))
    (hj0 : ∀ i, 0 ≤ jv i) (hM : ∀ i ≤ k, lam ^ (2 * i + 4) * jv i ≤ M i) :
    lam ^ 2 * (lam ^ (2 * m) * q) ≤ rescaledWordBound Kw M m := by
  have hsq : lam ^ 2 ≤ 1 := pow_le_one₀ hl0 hl1
  cases m with
  | zero =>
    simp only [rescaledWordBound, mul_zero, pow_zero, one_mul]
    exact (mul_le_of_le_one_left hq' hsq).trans (hq0 rfl)
  | succ m' =>
    simp only [rescaledWordBound]
    have hS : 0 ≤ ∑ i ∈ Finset.range (m' + 1), jv i := Finset.sum_nonneg fun i _ => hj0 i
    have h1 : q ≤ |Kw m'| * (1 + ∑ i ∈ Finset.range (m' + 1), jv i) :=
      (hq m' rfl).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have hL : lam ^ 2 * (lam ^ (2 * (m' + 1)) * q) = lam ^ (2 * m' + 4) * q := by ring
    have hp : 0 ≤ lam ^ (2 * m' + 4) := pow_nonneg hl0 _
    have hp1 : lam ^ (2 * m' + 4) ≤ 1 := pow_le_one₀ hl0 hl1
    have h2 : ∀ i ∈ Finset.range (m' + 1), lam ^ (2 * m' + 4) * jv i ≤ |M i| := by
      intro i hi
      have hi' : i ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have he : lam ^ (2 * m' + 4) * jv i = lam ^ (2 * (m' - i)) * (lam ^ (2 * i + 4) * jv i) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      rw [he]
      exact pow_mul_le_abs_of_le hl0 hl1 (hM i (by omega)) (mul_nonneg (pow_nonneg hl0 _) (hj0 i))
    have h3 : lam ^ (2 * m' + 4) * (1 + ∑ i ∈ Finset.range (m' + 1), jv i) ≤
        1 + ∑ i ∈ Finset.range (m' + 1), |M i| := by
      rw [mul_add, mul_one, Finset.mul_sum]
      exact add_le_add hp1 (Finset.sum_le_sum h2)
    rw [hL]
    calc lam ^ (2 * m' + 4) * q ≤ lam ^ (2 * m' + 4) * (|Kw m'| * (1 + ∑ i ∈ Finset.range (m' + 1), jv i)) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = |Kw m'| * (lam ^ (2 * m' + 4) * (1 + ∑ i ∈ Finset.range (m' + 1), jv i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

theorem le_one_add_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b) : a ≤ 1 + b := by
  nlinarith [sq_nonneg (a - 1)]

end RescaledWordBounds
end MonopoleEquations
