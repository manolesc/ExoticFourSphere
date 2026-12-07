import Mathlib

noncomputable section
namespace MonopoleEquations
namespace AnnulusDecayBarrier

lemma neg_mul_sq_le_sub_mul_div (q k G Lf lap d t s ε N w : ℝ) (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 < t) (hs : 0 ≤ s)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hN : 0 < N) (hw0 : 0 < w) (hw : q ^ 2 ≤ w)
    (hNw : N ^ 2 * s ^ 2 ≤ w) (hd0 : 0 ≤ d)
    (hG : G ≤ q ^ 2 * (16 / 5 * k ^ 2 + 80 * d ^ 2)) (hLf : 2 * k ^ 2 - 2 * q * lap ≤ Lf)
    (hlap : lap ≤ ε * q * t ^ 2 + ε * k * t + s * t ^ 2) (hd : d ≤ ε * q * t + s * t) :
    -((111 * ε + 2 * N⁻¹ + 96 * N⁻¹ ^ 2) * w * t ^ 2) ≤ Lf - 3 / 5 * (G / w) := by
  have hX : 0 ≤ 16 / 5 * k ^ 2 + 80 * d ^ 2 := by positivity
  have hGw : G / w ≤ 16 / 5 * k ^ 2 + 80 * d ^ 2 := by
    rw [div_le_iff₀ hw0]
    nlinarith
  have hd2 : d ^ 2 ≤ 2 * ε ^ 2 * q ^ 2 * t ^ 2 + 2 * s ^ 2 * t ^ 2 := by
    have h1 : d ^ 2 ≤ (ε * q * t + s * t) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    nlinarith [sq_nonneg (ε * q * t - s * t)]
  have hql : q * lap ≤ ε * q ^ 2 * t ^ 2 + ε * q * k * t + q * s * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlap hq
    nlinarith
  have h1 : 2 * ε * q * k * t ≤ 2 / 25 * k ^ 2 + 25 / 2 * ε ^ 2 * q ^ 2 * t ^ 2 := by
    nlinarith [sq_nonneg (k - 25 / 2 * ε * q * t)]
  have ht2 : 0 ≤ t ^ 2 := by positivity
  have hA : ε * q ^ 2 * t ^ 2 ≤ ε * w * t ^ 2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hε0) ht2
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  have hB : ε ^ 2 * q ^ 2 * t ^ 2 ≤ ε * w * t ^ 2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul hεε hw (sq_nonneg q) hε0) ht2
  have hqs : N * (q * s) ≤ w := by
    have hp : 0 ≤ N * (q * s) := by positivity
    by_contra hc
    rw [not_le] at hc
    have : w * w < (N * (q * s)) * (N * (q * s)) := mul_self_lt_mul_self hw0.le hc
    have h2 : (N * (q * s)) * (N * (q * s)) = (N ^ 2 * s ^ 2) * q ^ 2 := by ring
    have h3 : (N ^ 2 * s ^ 2) * q ^ 2 ≤ w * w := mul_le_mul hNw hw (sq_nonneg q) hw0.le
    linarith
  have hNi : 0 < N⁻¹ := inv_pos.2 hN
  have hC : q * s * t ^ 2 ≤ N⁻¹ * w * t ^ 2 := by
    have : q * s ≤ N⁻¹ * w := by
      rw [← div_eq_inv_mul, le_div_iff₀ hN]; linarith
    exact mul_le_mul_of_nonneg_right this ht2
  have hD : s ^ 2 * t ^ 2 ≤ N⁻¹ ^ 2 * w * t ^ 2 := by
    have : s ^ 2 ≤ N⁻¹ ^ 2 * w := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
    exact mul_le_mul_of_nonneg_right this ht2
  have hGw' : 3 / 5 * (G / w) ≤ 48 / 25 * k ^ 2 + 48 * d ^ 2 := by linarith
  have hE : 0 ≤ ε * w * t ^ 2 := by positivity
  linarith

end AnnulusDecayBarrier
end MonopoleEquations
