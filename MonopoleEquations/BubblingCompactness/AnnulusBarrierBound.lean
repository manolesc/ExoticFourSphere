import MonopoleEquations.BubblingCompactness.AnnulusBarrierComparison
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusBarrier

theorem rpow_mul_sq_rpow_sub_one_eq_div_rpow {a r α : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    a ^ (2 - α) * (r ^ 2) ^ (α / 2 - 1) = (a / r) ^ (2 - α) := by
  have h : 2 * (α / 2 - 1) = -(2 - α) := by ring
  rw [sq_rpow_eq_rpow_two_mul hr, h, Real.rpow_neg hr.le, Real.div_rpow ha hr.le, div_eq_mul_inv]

theorem rpow_mul_sq_rpow_neg_half_eq_div_rpow {b r α : ℝ} (hb : 0 ≤ b) (hr : 0 < r) :
    b ^ α * (r ^ 2) ^ (-(α / 2)) = (b / r) ^ α := by
  have h : 2 * (-(α / 2)) = -α := by ring
  rw [sq_rpow_eq_rpow_two_mul hr, h, Real.rpow_neg hr.le, Real.div_rpow hb hr.le, div_eq_mul_inv]

theorem sq_rpow_half_eq_rpow {r β : ℝ} (hr : 0 < r) : (r ^ 2) ^ (β / 2) = r ^ β := by
  rw [sq_rpow_eq_rpow_two_mul hr]; congr 1; ring

end AnnulusBarrier

open AnnulusBarrier in
theorem annulusBarrierBound_of_frameSumSecondDerivRules [Fact FrameSumSecondDerivRules] : AnnulusBarrierBound := by
  intro K α hα0 hα1
  have hL : FrameSumSecondDerivRules := Fact.out
  have hK1 : 1 ≤ max K 1 := one_le_max_one K
  have hK1p : 0 < max K 1 := by linarith
  have hc : 0 < α * (2 - α) := mul_pos hα0 (by linarith)
  refine ⟨α * (2 - α) / (4 * max K 1 ^ 2), α * (2 - α) / (256 * max K 1 ^ 4), max K 1 ^ 4,
    by positivity, by positivity, by positivity, ?_⟩
  intro e u z a b B β M₁ M₂ ha hab hb0 hB0 hM1 hM₂nonneg hβ1 hβ2 he hFB hu hsub hbd1 hbd2 y hy
  set K1 := max K 1 with hK1def
  have hb : 128 * K1 ^ 4 * b ≤ α * (2 - α) / 2 := by
    rw [le_div_iff₀ (by positivity)] at hb0
    nlinarith
  have hε : α * (2 - α) / (4 * K1 ^ 2) * (2 * K1 ^ 2) ≤ α * (2 - α) / 2 :=
    le_of_eq (by field_simp; ring)
  have hb2 : 0 < 2 * b := by linarith
  have hz : z ∈ ball z (2 * b) := mem_ball_self hb2
  have hT := he.isInvertible z hz
  have hbds := norm_coframe_frame_fderiv_le_max hFB hz
  have hQB := norm_sub_sq_le_and_frameDistSq_le_mul hT hbds.1 hbds.2.1
  have hK2 : 1 ≤ K1 ^ 2 := one_le_pow₀ hK1
  have hq : ∀ y : RealFourSpace, 0 < ‖y - z‖ → 0 < frameDistSq e z y := fun y hy =>
    frameDistSq_pos hT (fun h => by rw [h, sub_self, norm_zero] at hy; exact lt_irrefl _ hy)
  have lowp : ∀ y : RealFourSpace, 0 < ‖y - z‖ → ∀ p : ℝ, -1 ≤ p → p ≤ 0 →
      (‖y - z‖ ^ 2) ^ p ≤ K1 ^ 2 * frameDistSq e z y ^ p := fun y hy p h1 h2 =>
    rpow_le_mul_rpow_of_le_mul (hq y hy) (by positivity) hK2 h1 h2 (hQB y).2
  have upp : ∀ y : RealFourSpace, 0 < ‖y - z‖ → ∀ p : ℝ, -1 ≤ p → p ≤ 0 →
      frameDistSq e z y ^ p ≤ K1 ^ 2 * (‖y - z‖ ^ 2) ^ p := fun y hy p h1 h2 =>
    rpow_le_mul_rpow_of_le_mul (by positivity) (hq y hy) hK2 h1 h2 (hQB y).1
  set A1 := K1 ^ 2 * (M₁ * a ^ (2 - α))
  set A2 := K1 ^ 2 * (M₂ * b ^ α)
  set A3 := K1 ^ 2 * B
  have hMa : 0 ≤ M₁ * a ^ (2 - α) := mul_nonneg hM1 (Real.rpow_nonneg ha.le _)
  have hcoef_nonneg : 0 ≤ M₂ * b ^ α := mul_nonneg hM₂nonneg (Real.rpow_nonneg (by linarith) _)
  have hA1 : 0 ≤ A1 := mul_nonneg (by positivity) hMa
  have hA2 : 0 ≤ A2 := mul_nonneg (by positivity) hcoef_nonneg
  have hA3 : 0 ≤ A3 := mul_nonneg (by positivity) hB0
  have parts : ∀ (y : RealFourSpace) (η : ℝ), 0 < ‖y - z‖ → 0 < η →
      0 ≤ A1 * frameDistSq e z y ^ (α / 2 - 1) ∧ 0 ≤ A2 * frameDistSq e z y ^ (-(α / 2)) ∧
      0 ≤ A3 * frameDistSq e z y ^ (β / 2) ∧ 0 ≤ η * frameDistSq e z y ^ (-(1 / 2 : ℝ)) := fun y η hy hη =>
    ⟨mul_nonneg hA1 (Real.rpow_pos_of_pos (hq y hy) _).le,
     mul_nonneg hA2 (Real.rpow_pos_of_pos (hq y hy) _).le,
     mul_nonneg hA3 (Real.rpow_pos_of_pos (hq y hy) _).le,
     mul_nonneg hη.le (Real.rpow_pos_of_pos (hq y hy) _).le⟩
  have term_low : ∀ (y : RealFourSpace) (A M p : ℝ), 0 < ‖y - z‖ → 0 ≤ M → -1 ≤ p → p ≤ 0 →
      M * (‖y - z‖ ^ 2) ^ p ≤ K1 ^ 2 * M * frameDistSq e z y ^ p := fun y A M p hy hM h1 h2 => by
    have := mul_le_mul_of_nonneg_left (lowp y hy p h1 h2) hM
    linarith
  have hyr : 0 < ‖y - z‖ := by have := (mem_annulus_iff.mp hy).1; linarith
  have main : ∀ η : ℝ, 0 < η → u y ≤ K1 ^ 4 * (M₁ * (a / ‖y - z‖) ^ (2 - α) +
      M₂ * (b / ‖y - z‖) ^ α + B * ‖y - z‖ ^ β) + η * frameDistSq e z y ^ (-(1 / 2 : ℝ)) := by
    intro η hη
    have hcmp := le_barrier_of_subsolution hL ha hab hα0 hα1 hβ1 hβ2 hA1 hA2 hA3 hη he hFB hu hb hε hsub
      (fun y' hy' => by
        have hr' : 0 < ‖y' - z‖ := by have := (mem_annulus_iff.mp hy').1; linarith
        have hp := parts y' η hr' hη
        have t := term_low y' 0 B (β / 2) hr' hB0 (by linarith) (by linarith)
        rw [sq_rpow_half_eq_rpow hr'] at t
        unfold barrier
        have : K1 ^ 2 * B * frameDistSq e z y' ^ (β / 2) = A3 * frameDistSq e z y' ^ (β / 2) := rfl
        linarith)
      (fun y' hy' => by
        have hr' : 0 < ‖y' - z‖ := by rw [hy']; exact ha
        have hp := parts y' η hr' hη
        have t := term_low y' 0 (M₁ * a ^ (2 - α)) (α / 2 - 1) hr' hMa
          (by linarith) (by linarith)
        rw [mul_assoc, rpow_mul_sq_rpow_sub_one_eq_div_rpow ha.le hr', hy', div_self ha.ne', Real.one_rpow, mul_one] at t
        have : K1 ^ 2 * (M₁ * a ^ (2 - α)) * frameDistSq e z y' ^ (α / 2 - 1) =
          A1 * frameDistSq e z y' ^ (α / 2 - 1) := rfl
        unfold barrier
        linarith [hbd1 y' hy'])
      (fun y' hy' => by
        have hr' : 0 < ‖y' - z‖ := by rw [hy']; linarith
        have hp := parts y' η hr' hη
        have t := term_low y' 0 (M₂ * b ^ α) (-(α / 2)) hr' hcoef_nonneg
          (by linarith) (by linarith)
        rw [mul_assoc, rpow_mul_sq_rpow_neg_half_eq_div_rpow (by linarith) hr', hy', div_self (by linarith), Real.one_rpow,
          mul_one] at t
        have : K1 ^ 2 * (M₂ * b ^ α) * frameDistSq e z y' ^ (-(α / 2)) =
          A2 * frameDistSq e z y' ^ (-(α / 2)) := rfl
        unfold barrier
        linarith [hbd2 y' hy'])
      y hy
    refine hcmp.trans ?_
    unfold barrier
    have u1 := mul_le_mul_of_nonneg_left (upp y hyr (α / 2 - 1) (by linarith) (by linarith))
      hMa
    have u2 := mul_le_mul_of_nonneg_left (upp y hyr (-(α / 2)) (by linarith) (by linarith))
      hcoef_nonneg
    have u3 := mul_le_mul_of_nonneg_left (upp y hyr (β / 2) (by linarith) (by linarith)) hB0
    have hrw₁ : M₁ * a ^ (2 - α) * (K1 ^ 2 * (‖y - z‖ ^ 2) ^ (α / 2 - 1)) =
        K1 ^ 2 * (M₁ * (a / ‖y - z‖) ^ (2 - α)) := by
      rw [← rpow_mul_sq_rpow_sub_one_eq_div_rpow ha.le hyr]; ring
    have hrw₂ : M₂ * b ^ α * (K1 ^ 2 * (‖y - z‖ ^ 2) ^ (-(α / 2))) =
        K1 ^ 2 * (M₂ * (b / ‖y - z‖) ^ α) := by
      rw [← rpow_mul_sq_rpow_neg_half_eq_div_rpow (by linarith) hyr]; ring
    have hmul : B * (K1 ^ 2 * (‖y - z‖ ^ 2) ^ (β / 2)) = K1 ^ 2 * (B * ‖y - z‖ ^ β) := by
      rw [sq_rpow_half_eq_rpow hyr]; ring
    rw [hrw₁] at u1; rw [hrw₂] at u2; rw [hmul] at u3
    have w1 : A1 * frameDistSq e z y ^ (α / 2 - 1) ≤ K1 ^ 4 * (M₁ * (a / ‖y - z‖) ^ (2 - α)) := by
      have := mul_le_mul_of_nonneg_left u1 (by positivity : (0:ℝ) ≤ K1 ^ 2)
      calc _ = K1 ^ 2 * (M₁ * a ^ (2 - α) * frameDistSq e z y ^ (α / 2 - 1)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have w2 : A2 * frameDistSq e z y ^ (-(α / 2)) ≤ K1 ^ 4 * (M₂ * (b / ‖y - z‖) ^ α) := by
      have := mul_le_mul_of_nonneg_left u2 (by positivity : (0:ℝ) ≤ K1 ^ 2)
      calc _ = K1 ^ 2 * (M₂ * b ^ α * frameDistSq e z y ^ (-(α / 2))) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have w3 : A3 * frameDistSq e z y ^ (β / 2) ≤ K1 ^ 4 * (B * ‖y - z‖ ^ β) := by
      have := mul_le_mul_of_nonneg_left u3 (by positivity : (0:ℝ) ≤ K1 ^ 2)
      calc _ = K1 ^ 2 * (B * frameDistSq e z y ^ (β / 2)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    nlinarith [w1, w2, w3]
  by_contra hlt
  push_neg at hlt
  set X := K1 ^ 4 * (M₁ * (a / ‖y - z‖) ^ (2 - α) + M₂ * (b / ‖y - z‖) ^ α + B * ‖y - z‖ ^ β)
  have hQp : 0 < frameDistSq e z y ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (hq y hyr) _
  have hd : 0 < u y - X := by linarith
  have := main ((u y - X) / (2 * frameDistSq e z y ^ (-(1 / 2 : ℝ)))) (by positivity)
  have e1 : (u y - X) / (2 * frameDistSq e z y ^ (-(1 / 2 : ℝ))) * frameDistSq e z y ^ (-(1 / 2 : ℝ)) =
      (u y - X) / 2 := by field_simp
  linarith

instance instFactAnnulusBarrierBound [Fact FrameSumSecondDerivRules] : Fact AnnulusBarrierBound := ⟨annulusBarrierBound_of_frameSumSecondDerivRules⟩

end MonopoleEquations
