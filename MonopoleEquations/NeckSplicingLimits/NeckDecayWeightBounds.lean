import MonopoleEquations.NeckSplicingLimits.CovariantDerivativeSquareBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckDecayBound

theorem neckWeight_nonneg_and_le_two {θ a b t : ℝ} (hθ : 0 < θ) (ha : 0 < a) (h1 : a < t) (h2 : t < b) :
    0 ≤ neckWeight θ a b t ∧ neckWeight θ a b t ≤ 2 := by
  have ht : 0 < t := ha.trans h1
  have hb : 0 < b := ht.trans h2
  have a1 := Real.rpow_le_one (x := a / t) (by positivity) ((div_le_one ht).2 h1.le) hθ.le
  have a2 := Real.rpow_le_one (x := t / b) (by positivity) ((div_le_one hb).2 h2.le) hθ.le
  unfold neckWeight
  exact ⟨by positivity, by linarith⟩

theorem rpow_one_sub_four_eq_one_div_pow_three {t : ℝ} (ht : 0 < t) : t ^ ((1:ℝ) - 4) = 1 / t ^ 3 := by
  rw [show (1:ℝ) - 4 = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast, one_div]

theorem rpow_one_sub_three_eq_one_div_sq {t : ℝ} (ht : 0 < t) : t ^ ((1:ℝ) - 3) = 1 / t ^ 2 := by
  rw [show (1:ℝ) - 3 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast, one_div]

theorem pointwise_bound_le_of_small_radius {S c0 G K2 η' ε t X Y J Hs : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hS0 : 0 ≤ S)
    (hSt : t * (16 * S + 16) ≤ ε) (hc00 : 0 ≤ c0) (hc0 : c0 * (2 * η') ≤ ε / 2) (hG : 0 ≤ G)
    (hK2 : 0 ≤ K2) (hη' : 0 ≤ η') (hX : 0 ≤ X) (hY : 0 ≤ Y) (hJ0 : 0 ≤ J) (hJ : √J ≤ 2 * η' / t ^ 2)
    (hHs : Hs ≤ K2 * (1 + J)) :
    S / 4 * X + c0 * (2 * η' / t ^ 2) * X + G * √Hs + 16 * S * Y ≤
      ε * X / t ^ 2 + ε * √(Y ^ 2) / t + (K2 + G * √K2 * (1 + 2 * η')) * (1 / t ^ 3) := by
  rw [Real.sqrt_sq hY]
  have ht2 : 0 < t ^ 2 := by positivity
  have ht3 : 0 < t ^ 3 := by positivity
  have hq1 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have hq2 : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht1
  have hq3 : t ^ 2 ≤ t := by nlinarith
  have e1 : S / 4 * X ≤ ε / 2 * X / t ^ 2 := by
    rw [le_div_iff₀ ht2]
    have : S / 4 * t ^ 2 ≤ ε / 2 := by nlinarith
    nlinarith
  have e2 : c0 * (2 * η' / t ^ 2) * X ≤ ε / 2 * X / t ^ 2 := by
    rw [mul_div_assoc', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ht2.le
    nlinarith
  have e3 : 16 * S * Y ≤ ε * Y / t := by
    rw [le_div_iff₀ ht]
    nlinarith
  have s1 : √Hs ≤ √K2 * (1 + √J) := by
    calc √Hs ≤ √(K2 * (1 + J)) := Real.sqrt_le_sqrt hHs
      _ = √K2 * √(1 + J) := Real.sqrt_mul hK2 _
      _ ≤ √K2 * (1 + √J) := by
        gcongr
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt hJ0, Real.sqrt_nonneg J]
  have s2 : 1 + √J ≤ (1 + 2 * η') * (1 / t ^ 3) := by
    have h1 : 1 ≤ 1 / t ^ 3 := by rw [le_div_iff₀ ht3]; linarith
    have h2 : 2 * η' / t ^ 2 ≤ 2 * η' * (1 / t ^ 3) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) ht3 hq1
    nlinarith
  have e4 : G * √Hs ≤ (K2 + G * √K2 * (1 + 2 * η')) * (1 / t ^ 3) := by
    have hk : 0 ≤ K2 * (1 / t ^ 3) := by positivity
    calc G * √Hs ≤ G * (√K2 * ((1 + 2 * η') * (1 / t ^ 3))) := by
          gcongr
          exact s1.trans (mul_le_mul_of_nonneg_left s2 (Real.sqrt_nonneg _))
      _ ≤ _ := by nlinarith
  have : ε / 2 * X / t ^ 2 + ε / 2 * X / t ^ 2 = ε * X / t ^ 2 := by ring
  linarith

theorem decay_bound_le_mul_neckWeight {Cc m₁ m₂ B T η a b t : ℝ} (hCc : 0 ≤ Cc) (hm1 : 0 ≤ m₁) (hm2 : 0 ≤ m₂)
    (hB : 0 ≤ B) (hT : 1 ≤ T) (ha : 0 < a) (h1 : T * a < t) (h2 : t < b / T)
    (hTc : Cc * (m₁ + m₂) ≤ η / 2 * T ^ (1/4 : ℝ)) (hBb : Cc * B * b ≤ η / 2) (hη : 0 ≤ η) :
    Cc * (m₁ * (a / t) ^ (1/4 : ℝ) + m₂ * (t / b) ^ (7/4 : ℝ) + B * t ^ (1 : ℝ)) ≤
      η * neckWeight (1/4) (T * a) (b / T) t := by
  have hT0 : 0 < T := by linarith
  have ht : 0 < t := lt_trans (by positivity) h1
  have hbT : 0 < b / T := ht.trans h2
  have hb : 0 < b := by
    have := hbT; rw [div_pos_iff] at this
    rcases this with h | h
    · exact h.1
    · linarith [h.2]
  set u := (T * a / t) ^ (1/4 : ℝ) with hu
  set v := (t / (b / T)) ^ (1/4 : ℝ) with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  set p := T ^ (1/4 : ℝ) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : 1 ≤ p := Real.one_le_rpow hT (by norm_num)
  have ea : (a / t) ^ (1/4 : ℝ) = u / p := by
    rw [hu, hp, ← Real.div_rpow (by positivity) hT0.le]
    congr 1; field_simp
  have etb : t / b = (t / (b / T)) / T := by field_simp
  have eb : (t / b) ^ (7/4 : ℝ) ≤ v / p := by
    have hx1 : t / b ≤ 1 := by
      rw [div_le_one hb]
      have : b / T ≤ b := div_le_self hb.le hT
      linarith
    calc (t / b) ^ (7/4 : ℝ) ≤ (t / b) ^ (1/4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hx1 (by norm_num)
      _ = v / p := by rw [etb, Real.div_rpow (by positivity) hT0.le]
  have ec : t ^ (1 : ℝ) ≤ b * v := by
    rw [Real.rpow_one]
    have hx1 : t / (b / T) ≤ 1 := (div_le_one hbT).2 h2.le
    have hx : t / (b / T) ≤ v := by
      have := Real.rpow_le_rpow_of_exponent_ge (x := t / (b / T)) (by positivity) hx1
        (show (1/4 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have : t = b / T * (t / (b / T)) := by field_simp
    rw [this]
    have : b / T ≤ b := div_le_self hb.le hT
    calc b / T * (t / (b / T)) ≤ b / T * v := by gcongr
      _ ≤ b * v := by gcongr
  have hom : neckWeight (1/4) (T * a) (b / T) t = u + v := rfl
  rw [hom, ea]
  have k1 : Cc * (m₁ + m₂) / p ≤ η / 2 := by rw [div_le_iff₀ hp0]; linarith
  calc Cc * (m₁ * (u / p) + m₂ * (t / b) ^ (7/4 : ℝ) + B * t ^ (1 : ℝ))
      ≤ Cc * (m₁ * (u / p) + m₂ * (v / p) + B * (b * v)) := by gcongr
    _ = Cc * (m₁ * u + m₂ * v) / p + Cc * B * b * v := by field_simp
    _ ≤ Cc * ((m₁ + m₂) * (u + v)) / p + η / 2 * v := by
        gcongr
        · nlinarith
    _ = Cc * (m₁ + m₂) / p * (u + v) + η / 2 * v := by ring
    _ ≤ η / 2 * (u + v) + η / 2 * v := by gcongr
    _ ≤ η * (u + v) := by nlinarith
end NeckDecayBound
end MonopoleEquations
