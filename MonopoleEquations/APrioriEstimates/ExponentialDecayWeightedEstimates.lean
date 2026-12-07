import Mathlib
namespace MonopoleEquations
namespace ExponentialDecayWeight

theorem mul_mul_le_sq_add_sq (c x y : ℝ) {η : ℝ} (h : 0 < η) : c * x * y ≤ η / 4 * x ^ 2 + c ^ 2 / η * y ^ 2 := by
  have e : η / 4 * x ^ 2 + c ^ 2 / η * y ^ 2 - c * x * y = (η * x - 2 * c * y) ^ 2 / (4 * η) := by
    field_simp; ring
  have : 0 ≤ (η * x - 2 * c * y) ^ 2 / (4 * η) := by positivity
  linarith

theorem exists_linear_combination_coercive {m1 m2 m3 K1 K2 K3 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hK1 : 0 < K1)
    (hK2 : 0 < K2) (hK3 : 0 < K3) : ∃ Λ > 0, ∃ s > 0, ∃ t > 0, ∃ m0 > 0, ∃ L > 0, t ≤ 1 ∧
    ∀ a b r n γ e X Y Z : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ γ →
    m1 * (a ^ 2 + r ^ 2) ≤ X + K1 * (a * n + t * (a ^ 2 + b ^ 2 + r ^ 2) + a * γ) →
    m2 * n ^ 2 ≤ Y + K2 * (a * e + t * (a ^ 2 + b ^ 2 + r ^ 2) + (a + b) * γ) →
    m3 * b ^ 2 ≤ Z + K3 * (r ^ 2 + b * γ) →
    m0 * (a ^ 2 + b ^ 2 + r ^ 2) ≤ X + Λ * Y + s * Z + L * (γ ^ 2 + e ^ 2) := by
  obtain ⟨Λ, hΛ, eΛ⟩ : ∃ Λ > 0, Λ * m2 = K1 ^ 2 / m1 :=
    ⟨K1 ^ 2 / m1 / m2, by positivity, by field_simp⟩
  obtain ⟨s, hs, es⟩ : ∃ s > 0, s * K3 = m1 / 4 := ⟨m1 / 4 / K3, by positivity, by field_simp⟩
  obtain ⟨m0, hm0, h01, h02⟩ : ∃ m0 > 0, m0 ≤ m1 / 2 ∧ m0 ≤ s * m3 :=
    ⟨min (m1 / 2) (s * m3), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t > 0, t ≤ 1 ∧ (K1 + Λ * K2) * t ≤ m0 / 4 := by
    refine ⟨min 1 (m0 / 4 / (K1 + Λ * K2)), by positivity, min_le_left _ _, ?_⟩
    have h := min_le_right 1 (m0 / 4 / (K1 + Λ * K2))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨M, hM, eM⟩ : ∃ M > 0, M = K1 + Λ * K2 + m1 / 4 := ⟨_, by positivity, rfl⟩
  refine ⟨Λ, hΛ, s, hs, t, ht, m0 / 2, by positivity, 2 * (M ^ 2 / m0) + (Λ * K2) ^ 2 / m1,
    by positivity, ht1, fun a b r n γ e X Y Z ha hb hγ h1 h2 h3 => ?_⟩
  have y1 := mul_mul_le_sq_add_sq K1 a n hm1
  have y2 := mul_mul_le_sq_add_sq (Λ * K2) a e hm1
  have y3 := mul_mul_le_sq_add_sq M a γ hm0
  have y4 := mul_mul_le_sq_add_sq M b γ hm0
  have h2' := mul_le_mul_of_nonneg_left h2 hΛ.le
  have h3' := mul_le_mul_of_nonneg_left h3 hs.le
  have hN : 0 ≤ a ^ 2 + b ^ 2 + r ^ 2 := by positivity
  have ht3 := mul_le_mul_of_nonneg_right ht2 hN
  have p1 : 0 ≤ m1 * (a * γ) := by positivity
  have p2 : 0 ≤ K1 * (b * γ) := by positivity
  have p3 := mul_le_mul_of_nonneg_right h01 (sq_nonneg a)
  have p4 := mul_le_mul_of_nonneg_right h01 (sq_nonneg r)
  have p5 := mul_le_mul_of_nonneg_right h02 (sq_nonneg b)
  have p6 : 0 ≤ M ^ 2 / m0 * e ^ 2 := by positivity
  have p7 : 0 ≤ (Λ * K2) ^ 2 / m1 * γ ^ 2 := by positivity
  have p8 : 0 ≤ m1 * r ^ 2 := by positivity
  have p9 : 0 ≤ m0 * r ^ 2 := by positivity
  have e1 : Λ * (m2 * n ^ 2) = K1 ^ 2 / m1 * n ^ 2 := by rw [← eΛ]; ring
  have e2 : s * (Z + K3 * (r ^ 2 + b * γ)) = s * Z + m1 / 4 * (r ^ 2 + b * γ) := by rw [← es]; ring
  have e3 : M * a * γ = K1 * (a * γ) + Λ * K2 * (a * γ) + m1 / 4 * (a * γ) := by rw [eM]; ring
  have e4 : M * b * γ = K1 * (b * γ) + Λ * K2 * (b * γ) + m1 / 4 * (b * γ) := by rw [eM]; ring
  rw [e1] at h2'
  rw [e2] at h3'
  generalize K1 ^ 2 / m1 = u1 at *
  generalize M ^ 2 / m0 = u2 at *
  generalize (Λ * K2) ^ 2 / m1 = u3 at *
  linarith

theorem weighted_source_estimate {m K C' t A B p l μ θ k c χ g dS iS : ℝ} (hK : 0 < K) (hC : 0 < C') (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hp : 0 ≤ p) (hμ : 0 ≤ μ) (hc : 0 ≤ c) (hχ : 0 ≤ χ) (hg : 0 ≤ g)
    (h : m * (A ^ 2 + l ^ 2 * p ^ 2) ≤ -dS + K * A * (θ * μ + k * p))
    (hi : |iS| ≤ 2 * χ * g * (K * A * p))
    (H1 : θ * μ ≤ C' * (c * μ) + t * (l * p)) (H2 : k * p ≤ t * (l * p)) :
    m * ((χ * A) ^ 2 + (χ * (l * p)) ^ 2) ≤ -(χ ^ 2 * dS + iS) + K * (C' + 2) * (χ * A * (χ * c * μ) +
      t * ((χ * A) ^ 2 + (χ * B) ^ 2 + (χ * (l * p)) ^ 2) + χ * A * (g * p)) := by
  have h1 : K * A * (θ * μ + k * p) ≤ K * A * (C' * (c * μ) + 2 * t * (l * p)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 0 ≤ K * t * (A - l * p) ^ 2 := by positivity
  have h3 : m * (A ^ 2 + l ^ 2 * p ^ 2) ≤ -dS + K * C' * (A * (c * μ)) + K * t * (A ^ 2 + (l * p) ^ 2) := by
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg χ)
  have h5 := (abs_le.1 hi).2
  have p1 : 0 ≤ K * (χ * A * (χ * c * μ)) := by positivity
  have p2 : 0 ≤ K * C' * (χ * A * (g * p)) := by positivity
  have p3 : 0 ≤ K * (C' + 1) * t * ((χ * A) ^ 2 + (χ * (l * p)) ^ 2) := by positivity
  have p4 : 0 ≤ K * (C' + 2) * t * (χ * B) ^ 2 := by positivity
  nlinarith

theorem weighted_gradNormSq_estimate {m K D B p l θ k ph χ g dG iG : ℝ} (hm : 0 < m) (hK : 0 < K) (hD : 0 < D)
    (hB : 0 ≤ B) (hp : 0 ≤ p) (hχ : 0 ≤ χ) (hg : 0 ≤ g)
    (h : m * B ^ 2 + (m * l ^ 2 - K * (θ ^ 2 + k ^ 2 + ph)) * p ^ 2 ≤ dG)
    (hi : |iG| ≤ 2 * χ * g * (2 * p * B)) (H3 : θ ^ 2 + k ^ 2 + ph ≤ D * l ^ 2) :
    m * (χ * B) ^ 2 ≤ (χ ^ 2 * dG + iG) + (K * D + 4) * ((χ * (l * p)) ^ 2 + χ * B * (g * p)) := by
  have h1 := mul_le_mul_of_nonneg_left H3 (show 0 ≤ K * p ^ 2 by positivity)
  have h2 : 0 ≤ m * l ^ 2 * p ^ 2 := by positivity
  have h3 : m * B ^ 2 ≤ dG + K * D * (l * p) ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg χ)
  have h5 := (abs_le.1 hi).1
  have p1 : 0 ≤ (χ * (l * p)) ^ 2 := by positivity
  have p2 : 0 ≤ K * D * (χ * B * (g * p)) := by positivity
  nlinarith

theorem nonlinear_terms_le_of_small {t A B p l k ph ε : ℝ} (ht1 : t ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p) (hl : 1 ≤ l)
    (hε : 0 ≤ ε) (hεt : ε ≤ t) (hpt : p ≤ t) (hk : k ≤ ε) (hph : ph ≤ 2 * ε) :
    l ^ 2 * p ^ 4 + ph * p ^ 2 + k * (A + B * p) ≤ ε * A + 4 * t * (B ^ 2 + (l * p) ^ 2) := by
  have ht : 0 ≤ t := hε.trans hεt
  have hq : p ≤ l * p := by nlinarith
  have hq2 : p ^ 2 ≤ (l * p) ^ 2 := by nlinarith
  have h1 : p ^ 2 ≤ t := by nlinarith
  have h2 : l ^ 2 * p ^ 4 ≤ t * (l * p) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (l * p)); nlinarith
  have h3 : ph * p ^ 2 ≤ 2 * t * (l * p) ^ 2 :=
    mul_le_mul (by linarith) hq2 (sq_nonneg _) (by positivity)
  have h4 : k * (A + B * p) ≤ ε * (A + B * p) := mul_le_mul_of_nonneg_right hk (by positivity)
  have h5 : ε * (B * p) ≤ t * (B ^ 2 + (l * p) ^ 2) :=
    mul_le_mul hεt (by nlinarith [sq_nonneg (B - p)]) (by positivity) ht
  have h6 : 0 ≤ t * B ^ 2 := by positivity
  nlinarith

set_option maxHeartbeats 800000 in
theorem weighted_nonlinear_estimate {m K E t A B p l μ k ph ε w c χ g gc dJ iJ : ℝ} (hm : 0 < m) (hK : 0 < K) (hE : 0 < E)
    (ht1 : t ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p) (hl : 1 ≤ l) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hχ : 0 ≤ χ) (hg : 0 ≤ g) (hgc : 0 ≤ gc) (hw : 0 ≤ w)
    (hε : 0 ≤ ε) (hεt : ε ≤ t) (hpt : p ≤ t)
    (h : w * (m * l ^ 2 * μ ^ 2) ≤ dJ + K * w * (l ^ 2 * p ^ 4 + ph * p ^ 2 + k * (A + B * p)))
    (hi : |iJ| ≤ 2 * χ * c * (g + χ * gc) * (K * w * (A + B) * p))
    (H4 : c = 0 ∨ (w ≤ E ∧ E⁻¹ ≤ w ∧ k ≤ ε ∧ ph ≤ 2 * ε)) (H5 : gc * p ≤ t * (l * p)) :
    m * E⁻¹ * (χ * c * μ) ^ 2 ≤ ((χ * c) ^ 2 * dJ + iJ) + 6 * K * E * (χ * A * (χ * c * ε) +
      t * ((χ * A) ^ 2 + (χ * B) ^ 2 + (χ * (l * p)) ^ 2) + (χ * A + χ * B) * (g * p)) := by
  have ht : 0 ≤ t := hε.trans hεt
  have h5 := (abs_le.1 hi).1
  rcases H4 with rfl | ⟨w1, w2, hk, hph⟩
  · have : 0 ≤ 6 * K * E * (χ * A * (χ * 0 * ε) +
      t * ((χ * A) ^ 2 + (χ * B) ^ 2 + (χ * (l * p)) ^ 2) + (χ * A + χ * B) * (g * p)) := by positivity
    nlinarith
  have s0 := nonlinear_terms_le_of_small ht1 hA hB hp hl hε hεt hpt hk hph
  have s1 : K * w * (l ^ 2 * p ^ 4 + ph * p ^ 2 + k * (A + B * p)) ≤
      K * E * (ε * A + 4 * t * (B ^ 2 + (l * p) ^ 2)) :=
    (mul_le_mul_of_nonneg_left s0 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w1 hK.le) (by positivity))
  have s2 : E⁻¹ * (m * μ ^ 2) ≤ w * (m * l ^ 2 * μ ^ 2) := by
    refine mul_le_mul w2 ?_ (by positivity) hw
    have : 0 ≤ m * μ ^ 2 * (l ^ 2 - 1) := mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  have s3 := mul_le_mul_of_nonneg_left (s2.trans (h.trans (add_le_add_right s1 dJ))) (sq_nonneg (χ * c))
  have c2 : c ^ 2 ≤ c := by nlinarith
  have s4 : (χ * c) ^ 2 * (K * E * (ε * A + 4 * t * (B ^ 2 + (l * p) ^ 2))) ≤
      K * E * (χ * A * (χ * c * ε)) + 4 * K * E * t * ((χ * B) ^ 2 + (χ * (l * p)) ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ K * E * χ ^ 2 * ε * A by positivity)
    have a2 := mul_le_mul_of_nonneg_left (c2.trans hc1)
      (show 0 ≤ K * E * χ ^ 2 * (4 * t * (B ^ 2 + (l * p) ^ 2)) by positivity)
    linarith
  have s5 : 2 * χ * c * (g + χ * gc) * (K * w * (A + B) * p) ≤
      2 * K * E * ((χ * A + χ * B) * (g * p)) +
        2 * K * E * t * ((χ * A) ^ 2 + (χ * B) ^ 2 + (χ * (l * p)) ^ 2) := by
    have a0 : c * w ≤ E := (mul_le_of_le_one_left hw hc1).trans w1
    have a1 := mul_le_mul_of_nonneg_left a0
      (show 0 ≤ 2 * χ * (g + χ * gc) * (K * (A + B) * p) by positivity)
    have a2 := mul_le_mul_of_nonneg_left H5 (show 0 ≤ 2 * χ ^ 2 * K * E * (A + B) by positivity)
    have a3 : (A + B) * (l * p) ≤ A ^ 2 + B ^ 2 + (l * p) ^ 2 := by
      nlinarith [sq_nonneg (A - l * p), sq_nonneg (B - l * p)]
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 2 * χ ^ 2 * K * E * t by positivity)
    linarith
  have p1 : 0 ≤ K * E * (χ * A * (χ * c * ε)) := by positivity
  have p2 : 0 ≤ K * E * t * (χ * A) ^ 2 := by positivity
  have p3 : 0 ≤ K * E * ((χ * A + χ * B) * (g * p)) := by positivity
  linarith

end ExponentialDecayWeight
end MonopoleEquations
