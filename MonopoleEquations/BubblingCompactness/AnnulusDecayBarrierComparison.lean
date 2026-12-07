import MonopoleEquations.BubblingCompactness.AnnulusDecayElementaryInequality
noncomputable section
namespace MonopoleEquations
namespace AnnulusDecayBarrier

lemma two_div_five_mul_decayConstant_le (εA : ℝ) (hεA : 0 < εA) :
    2 / 5 * (111 * min 1 (εA / 333) + 2 * (300 / εA + 1)⁻¹ + 96 * (300 / εA + 1)⁻¹ ^ 2) ≤ εA := by
  have hN : 0 < 300 / εA + 1 := by positivity
  have h1 : (300 / εA + 1)⁻¹ ≤ εA / 300 := by
    rw [inv_le_comm₀ hN (by positivity), inv_div]
    have : 300 / εA < 300 / εA + 1 := by linarith
    linarith
  have h0 : 0 ≤ 300 / εA := by positivity
  have h2 : (300 / εA + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h3 : 0 ≤ (300 / εA + 1)⁻¹ := by positivity
  have h4 : (300 / εA + 1)⁻¹ ^ 2 ≤ (300 / εA + 1)⁻¹ := by nlinarith
  have h5 : min 1 (εA / 333) ≤ εA / 333 := min_le_right _ _
  nlinarith

lemma neg_mul_div_sq_le_of_barrier (εA σ q h G Lu ip lap dn r B δ : ℝ) (hεA : 0 < εA) (hσ : 0 < σ) (hq : 0 ≤ q)
    (hh : 0 ≤ h) (hr : 0 < r) (hB : 0 ≤ B)
    (hLu : Lu = 2 / 5 * (σ + q ^ 2) ^ ((2 / 5 : ℝ) - 1) * (2 * h + 2 * ip) +
      2 / 5 * (2 / 5 - 1) * (σ + q ^ 2) ^ ((2 / 5 : ℝ) - 2) * G)
    (hG : G ≤ q ^ 2 * (16 / 5 * h + 80 * dn ^ 2)) (hdn0 : 0 ≤ dn) (hip : -(q * lap) ≤ ip)
    (hdn : dn ≤ min 1 (εA / 333) * q / r + B * r ^ (δ - 3))
    (hlap : lap ≤ min 1 (εA / 333) * q / r ^ 2 + min 1 (εA / 333) * √h / r + B * r ^ (δ - 4))
    (hbar : ((300 / εA + 1) ^ 2 * B ^ 2) ^ (2 / 5 : ℝ) * r ^ ((2 * δ - 4) * (2 / 5)) ≤
      (σ + q ^ 2) ^ (2 / 5 : ℝ)) :
    -(εA * (σ + q ^ 2) ^ (2 / 5 : ℝ) / r ^ 2) ≤ Lu := by
  set ε := min 1 (εA / 333) with hεdef
  set N := 300 / εA + 1 with hNdef
  set w := σ + q ^ 2 with hwdef
  have hw0 : 0 < w := by positivity
  have hN0 : 0 < N := by positivity
  have hε0 : 0 ≤ ε := le_min zero_le_one (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  set t := r⁻¹ with htdef
  have ht : 0 < t := inv_pos.2 hr
  set s := B * r ^ (δ - 2) with hsdef
  have hrp : 0 < r ^ (δ - 2) := Real.rpow_pos_of_pos hr _
  have hs : 0 ≤ s := mul_nonneg hB hrp.le
  have e3 : B * r ^ (δ - 3) = s * t := by
    rw [show δ - 3 = (δ - 2) - 1 by ring, Real.rpow_sub_one hr.ne', hsdef, htdef]; ring
  have e4 : B * r ^ (δ - 4) = s * t ^ 2 := by
    rw [show δ - 4 = (δ - 2) - 2 by ring, Real.rpow_sub hr, Real.rpow_two, hsdef, htdef]; ring
  have es2 : s ^ 2 = B ^ 2 * r ^ (2 * δ - 4) := by
    have : (r ^ (δ - 2)) ^ 2 = r ^ (2 * δ - 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    rw [hsdef, mul_pow, this]
  have hNw : N ^ 2 * s ^ 2 ≤ w := by
    have hX : 0 ≤ N ^ 2 * B ^ 2 * r ^ (2 * δ - 4) := by positivity
    have : (N ^ 2 * B ^ 2) ^ (2 / 5 : ℝ) * r ^ ((2 * δ - 4) * (2 / 5)) =
        (N ^ 2 * B ^ 2 * r ^ (2 * δ - 4)) ^ (2 / 5 : ℝ) := by
      rw [Real.mul_rpow (x := N ^ 2 * B ^ 2) (y := r ^ (2 * δ - 4)) (by positivity)
        (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    rw [this] at hbar
    have := (Real.rpow_le_rpow_iff hX hw0.le (by norm_num : (0 : ℝ) < 2 / 5)).1 hbar
    rw [es2]; linarith
  set k := √h with hkdef
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hkh : k ^ 2 = h := Real.sq_sqrt hh
  have hc := neg_mul_sq_le_sub_mul_div q k G (2 * h + 2 * ip) lap dn t s ε N w hq hk ht hs hε0 hε1 hN0 hw0
    (by rw [hwdef]; linarith) hNw hdn0 (by rw [hkh]; exact hG) (by rw [hkh]; linarith)
    (by rw [e4] at hlap
        calc lap ≤ _ := hlap
          _ = ε * q * t ^ 2 + ε * k * t + s * t ^ 2 := by rw [htdef]; ring)
    (by rw [e3] at hdn
        calc dn ≤ _ := hdn
          _ = ε * q * t + s * t := by rw [htdef]; ring)
  have ew1 : w ^ ((2 / 5 : ℝ) - 2) = w ^ ((2 / 5 : ℝ) - 1) / w := by
    rw [show (2 / 5 : ℝ) - 2 = ((2 / 5 : ℝ) - 1) - 1 by ring, Real.rpow_sub_one hw0.ne']
  have ew2 : w ^ (2 / 5 : ℝ) = w ^ ((2 / 5 : ℝ) - 1) * w := by
    rw [Real.rpow_sub_one hw0.ne']; field_simp
  have hP : 0 < w ^ ((2 / 5 : ℝ) - 1) := Real.rpow_pos_of_pos hw0 _
  have hLu' : Lu = 2 / 5 * w ^ ((2 / 5 : ℝ) - 1) * (2 * h + 2 * ip - 3 / 5 * (G / w)) := by
    rw [hLu, ew1]; field_simp; ring
  have hcn := two_div_five_mul_decayConstant_le εA hεA
  have hc0 : 0 ≤ 111 * ε + 2 * N⁻¹ + 96 * N⁻¹ ^ 2 := by positivity
  rw [hLu', ew2]
  have hm := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 / 5 * w ^ ((2 / 5 : ℝ) - 1))
  have ht2 : t ^ 2 = 1 / r ^ 2 := by rw [htdef, inv_pow, one_div]
  have hQ : 0 ≤ w ^ ((2 / 5 : ℝ) - 1) * w / r ^ 2 := by positivity
  have key : -(εA * (w ^ ((2 / 5 : ℝ) - 1) * w) / r ^ 2) ≤
      2 / 5 * w ^ ((2 / 5 : ℝ) - 1) * -((111 * ε + 2 * N⁻¹ + 96 * N⁻¹ ^ 2) * w * t ^ 2) := by
    rw [ht2]
    have : 2 / 5 * w ^ ((2 / 5 : ℝ) - 1) * -((111 * ε + 2 * N⁻¹ + 96 * N⁻¹ ^ 2) * w * (1 / r ^ 2)) =
        -((2 / 5 * (111 * ε + 2 * N⁻¹ + 96 * N⁻¹ ^ 2)) * (w ^ ((2 / 5 : ℝ) - 1) * w / r ^ 2)) := by
      ring
    rw [this]
    have : εA * (w ^ ((2 / 5 : ℝ) - 1) * w) / r ^ 2 = εA * (w ^ ((2 / 5 : ℝ) - 1) * w / r ^ 2) := by
      ring
    rw [this]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hcn hQ)
  linarith

end AnnulusDecayBarrier
end MonopoleEquations
