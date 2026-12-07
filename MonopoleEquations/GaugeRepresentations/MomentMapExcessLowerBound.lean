import Mathlib
namespace MonopoleEquations.ComplexCrossProductInequalities

theorem excess_lowerBound_of_le (a b A B E C D F σ : ℝ) (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hσ : 0 ≤ σ) (h1 : a = A + B + E) (h2 : a = C + D + F)
    (hs : 50000 * σ ≤ a ^ 2) (hb : a ≤ 4 * b) (hb3 : b ≤ 3 * a) (hE' : 2 * b ^ 2 * E ≤ a * σ)
    (hF' : 2 * b ^ 2 * F ≤ a * σ) (hBD : B * D ≤ 2 * a * (E + F))
    (h3 : b ^ 2 ≤ 3 * (σ / 2 + 2 * D * A + 2 * B * C)) (hle : B ≤ D) :
    0 ≤ 2 * (a + b) * (A - E + C - F - a) + 2000000 * σ ∧
      (b * ((A - E - C + F) / 2) ≤ 1 / 512 * (a + b) ^ 2 →
        1 / 8 * (a + b) ^ 2 ≤ 2 * (a + b) * (A - E + C - F - a) + 2000000 * σ) := by
  have hb2 : a ^ 2 ≤ 16 * b ^ 2 := by nlinarith
  have e1 : a * E ≤ 8 * σ := by
    have : a * (a * E) ≤ a * (8 * σ) := by nlinarith [mul_le_mul_of_nonneg_right hb2 hE]
    exact le_of_mul_le_mul_left this ha
  have e2 : a * F ≤ 8 * σ := by
    have : a * (a * F) ≤ a * (8 * σ) := by nlinarith [mul_le_mul_of_nonneg_right hb2 hF]
    exact le_of_mul_le_mul_left this ha
  have e3 : B * D ≤ 32 * σ := by nlinarith
  have e4 : D * A ≤ D * a := mul_le_mul_of_nonneg_left (by linarith) hD
  have e5 : B * C ≤ D * a := mul_le_mul hle (by linarith) hC hD
  have e6 : a ≤ 384 * D := by
    have : a * a ≤ a * (384 * D) := by nlinarith
    exact le_of_mul_le_mul_left this ha
  have e7 : a * B ≤ 12288 * σ := by nlinarith [mul_le_mul_of_nonneg_right e6 hB]
  obtain ⟨y, hy⟩ : ∃ y, y = B + 2 * E + F := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  have e8 : a * y ≤ 12312 * σ := by rw [hy]; nlinarith
  have e9 : y ≤ a / 4 := by
    have : a * y ≤ a * (a / 4) := by nlinarith
    exact le_of_mul_le_mul_left this ha
  have e10 : A - E + C - F - a = C - y := by linarith
  have e11 : (a + b) * y ≤ 4 * a * y := mul_le_mul_of_nonneg_right (by linarith) hy0
  have hS : 0 < a + b := by linarith
  have e12 : 0 ≤ (a + b) * C := mul_nonneg hS.le hC
  have e13 : 2 * (a + b) * C ≤ 2 * (a + b) * (A - E + C - F - a) + 2000000 * σ := by
    rw [e10]; nlinarith
  refine ⟨by linarith, fun hth => ?_⟩
  by_cases hc : a / 4 ≤ C
  · have : (a + b) * ((a + b) / 16) ≤ (a + b) * C := mul_le_mul_of_nonneg_left (by linarith) hS.le
    nlinarith
  · exfalso
    have t1 : a / 2 ≤ A - E - C + F := by linarith
    have t2 : a / 4 * (a / 2) ≤ b * (A - E - C + F) :=
      mul_le_mul (by linarith) t1 (by linarith) (by linarith)
    have t3 : (a + b) ^ 2 ≤ (4 * a) ^ 2 := pow_le_pow_left₀ hS.le (by linarith) 2
    nlinarith [mul_pos ha ha]

theorem sq_excess_lowerBound (a b A B E C D F σ R P Q W : ℝ) (hb0 : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hσ : 0 ≤ σ) (hR : 0 ≤ R)
    (h1 : a = A + B + E) (h2 : a = C + D + F)
    (hM : (A - E + C - F) ^ 2 + R = 4 * a ^ 2 - P - Q - 2 * W) (hP : a * P ≤ a * W) (hQ : a * Q ≤ a * W)
    (hW : 4 * W ≤ 2 * σ + 4 * b ^ 2) (hE' : 2 * b ^ 2 * E ≤ a * σ)
    (hF' : 2 * b ^ 2 * F ≤ a * σ) (hBD : B * D ≤ 2 * a * (E + F))
    (h3 : b ^ 2 ≤ 3 * (σ / 2 + 2 * D * A + 2 * B * C)) :
    0 ≤ (A - E + C - F + b) ^ 2 + R + (1 + 2000000) * σ - (a + b) ^ 2 ∧
      (|b * ((A - E - C + F) / 2)| ≤ 1 / 512 * (a + b) ^ 2 →
        1 / 8 * (a + b) ^ 2 ≤ (A - E + C - F + b) ^ 2 + R + (1 + 2000000) * σ - (a + b) ^ 2) := by
  have ha0 : 0 ≤ a := by linarith
  have hS := sq_nonneg (a + b)
  have k1 : D * A ≤ D * a := mul_le_mul_of_nonneg_left (by linarith) hD
  have k2 : C * B ≤ C * a := mul_le_mul_of_nonneg_left (by linarith) hC
  have k3 : (D + C) * a ≤ a * a := mul_le_mul_of_nonneg_right (by linarith) ha0
  have k4 : b ^ 2 ≤ 3 / 2 * σ + 6 * a ^ 2 := by linarith
  by_cases hs : a ^ 2 ≤ 50000 * σ
  · have : (a + b) ^ 2 ≤ 700003 * σ := by linarith [sq_nonneg (a - b)]
    have := sq_nonneg (A - E + C - F + b)
    exact ⟨by linarith, fun _ => by linarith⟩
  push Not at hs
  have ha : 0 < a := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h] at hs; linarith
    · exact h
  by_cases hb : 4 * b ≤ a
  · have p1 : P ≤ W := le_of_mul_le_mul_left hP ha
    have p2 : Q ≤ W := le_of_mul_le_mul_left hQ ha
    have p3 : 16 * b ^ 2 ≤ a ^ 2 := by linarith [pow_le_pow_left₀ (by linarith) hb 2]
    have p4 : b * (-(2 * a)) ≤ b * (A - E + C - F) := mul_le_mul_of_nonneg_left (by linarith) hb0
    have p5 : 4 * b * a ≤ a * a := mul_le_mul_of_nonneg_right hb ha0
    have p6 : (A - E + C - F + b) ^ 2 = (A - E + C - F) ^ 2 + 2 * (b * (A - E + C - F)) + b ^ 2 := by ring
    have p7 : (a + b) ^ 2 = a ^ 2 + 2 * (b * a) + b ^ 2 := by ring
    have p8 : 1 / 8 * (a + b) ^ 2 ≤ (A - E + C - F + b) ^ 2 + R + (1 + 2000000) * σ - (a + b) ^ 2 := by
      rw [p6, p7]; linarith [sq_nonneg a]
    exact ⟨by linarith, fun _ => p8⟩
  push Not at hb
  have hb3 : b ≤ 3 * a := by
    have h9 : b ^ 2 ≤ (3 * a) ^ 2 := by linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring, sq_nonneg a]
    exact (abs_le_of_sq_le_sq' h9 (by linarith)).2
  have q : 2 * (a + b) * (A - E + C - F - a) + 2000000 * σ ≤
      (A - E + C - F + b) ^ 2 + R + (1 + 2000000) * σ - (a + b) ^ 2 := by
    have : (A - E + C - F + b) ^ 2 - (a + b) ^ 2 =
        2 * (a + b) * (A - E + C - F - a) + (A - E + C - F - a) ^ 2 := by ring
    have := sq_nonneg (A - E + C - F - a)
    linarith
  rcases le_total B D with hle | hle
  · obtain ⟨r1, r2⟩ := excess_lowerBound_of_le a b A B E C D F σ ha hA hB hE hC hD hF hσ h1 h2 hs.le hb.le hb3 hE' hF' hBD h3 hle
    exact ⟨by linarith, fun h => (r2 (abs_le.1 h).2).trans q⟩
  · obtain ⟨r1, r2⟩ := excess_lowerBound_of_le a b C D F A B E σ ha hC hD hF hA hB hE hσ h2 h1 hs.le hb.le hb3 hF' hE'
      (by linarith) (by linarith) hle
    have r3 : C - F + A - E - a = A - E + C - F - a := by ring
    rw [r3] at r1 r2
    exact ⟨by linarith, fun h => (r2 (by linarith [(abs_le.1 h).1])).trans q⟩

end MonopoleEquations.ComplexCrossProductInequalities
