import MonopoleEquations.BubblingCompactness.JetDensityRescaling
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace RescaledJetBoundInduction
open JetBoundInduction

def SmallEnergyDyadicBallBound (K : ℝ) (C : ℕ → ℝ → ℝ) (k j : ℕ) (M : ℝ) : Prop :=
  ∀ (e : Frame) (jf : ℕ → RealFourSpace → ℝ) (t : ℝ), 0 < t → t ≤ 1 → FrameBoundedOn e (ball 0 1) 1 K →
    JetDensityInequalities C k e (ball 0 1) t jf → (∀ y ∈ ball (0 : RealFourSpace) 1, jf 0 y ≤ t ^ 4) →
    ∀ i ≤ j, ∀ y ∈ ball (0 : RealFourSpace) ((1 / 2) ^ j), jf i y ≤ M * t ^ 4

theorem smallEnergyDyadicBallBound_zero (K : ℝ) (C : ℕ → ℝ → ℝ) (k : ℕ) : SmallEnergyDyadicBallBound K C k 0 1 := by
  intro e jf t _ _ _ _ h0 i hi y hy
  obtain rfl : i = 0 := by omega
  rw [pow_zero] at hy
  rw [one_mul]
  exact h0 y hy

theorem normalized_jet_estimates_of_jetDensityInequalities {C : ℕ → ℝ → ℝ} {k : ℕ} {e : Frame} {S : Set RealFourSpace} {jf : ℕ → RealFourSpace → ℝ}
    (j : ℕ) (hj : j + 1 ≤ k) (M B m t sv : ℝ) (z : RealFourSpace) (hB : JetDensityInequalities C k e S t jf) (hM : 1 ≤ M)
    (hB1 : max (C j 1) 0 * M ^ (2 * j + 6) ≤ B)
    (hB2 : max (C (j + 1) 1) 0 * (M ^ (2 * (j + 1) + 6) + 1) ≤ B)
    (hz : z ∈ S) (hm : 0 < m) (hm1 : m ≤ 1) (hs0 : 0 ≤ sv) (hts : t ≤ sv) (hs1 : sv ≤ 1)
    (hsm : sv ^ (2 * j + 4) = m) (hIH : ∀ i ≤ j, jf i z ≤ M * m) :
    0 ≤ m⁻¹ * jf j z ∧ m⁻¹ * jf j z ≤ M ∧ 0 ≤ m⁻¹ * jf (j + 1) z ∧
      0 ≤ m⁻¹ * jf (j + 1 + 1) z ∧
      m⁻¹ * jf (j + 1) z - B ≤ frameSumSecondDeriv e (fun y => m⁻¹ * jf j y) z ∧
      m⁻¹ * jf (j + 1 + 1) z - B * (1 + m⁻¹ * jf (j + 1) z * √(m⁻¹ * jf (j + 1) z))
        ≤ frameSumSecondDeriv e (fun y => m⁻¹ * jf (j + 1) y) z ∧
      frameGradientSq e (fun y => m⁻¹ * jf j y) z ≤ 4 * (m⁻¹ * jf j z) * (m⁻¹ * jf (j + 1) z) ∧
      frameGradientSq e (fun y => m⁻¹ * jf (j + 1) y) z ≤
        4 * (m⁻¹ * jf (j + 1) z) * (m⁻¹ * jf (j + 1 + 1) z) := by
  have hM0 : 0 ≤ M := by linarith
  have hT0 : 0 ≤ M * sv := mul_nonneg hM0 hs0
  have htT : t ≤ M * sv := hts.trans (le_mul_of_one_le_left hs0 hM)
  have hlow : ∀ n ≤ j, jf n z ≤ (M * sv) ^ (2 * n + 4) := fun n hn =>
    calc jf n z ≤ M * m := hIH n hn
      _ = M * sv ^ (2 * j + 4) := by rw [hsm]
      _ ≤ (M * sv) ^ (2 * n + 4) := mul_pow_le_mul_pow_of_one_le n j hM hs0 hs1 hn
  have hLf0 := hB.le_frameSumSecondDeriv j (by omega) 1 one_pos z hz (M * sv) htT hlow
  have hQf : 0 ≤ (M * sv) ^ (2 * j + 6) := pow_nonneg hT0 _
  have hLf : (2 - 1) * jf (j + 1) z - max (C j 1) 0 * (M * sv) ^ (2 * j + 6) ≤ frameSumSecondDeriv e (jf j) z := by
    have := mul_le_mul_of_nonneg_right (le_max_left (C j 1) 0) hQf
    linarith
  have hjn : 0 ≤ jf (j + 1) z := hB.nonneg (j + 1) z hz
  obtain ⟨σ, hσ0, hσ⟩ := exists_nonneg_pow_eq (jf (j + 1) z) hjn (2 * j + 6) (by omega)
  have hT20 : 0 ≤ max (M * sv) σ := le_max_of_le_right hσ0
  have hlow2 : ∀ n ≤ j + 1, jf n z ≤ (max (M * sv) σ) ^ (2 * n + 4) := by
    intro n hn
    rcases Nat.lt_or_ge n (j + 1) with hn' | hn'
    · exact (hlow n (by omega)).trans (pow_le_pow_left₀ hT0 (le_max_left _ _) _)
    · obtain rfl : n = j + 1 := by omega
      calc jf (j + 1) z = σ ^ (2 * j + 6) := hσ.symm
        _ ≤ (max (M * sv) σ) ^ (2 * j + 6) := pow_le_pow_left₀ hσ0 (le_max_right _ _) _
        _ = (max (M * sv) σ) ^ (2 * (j + 1) + 4) := by ring_nf
  have hLg0 := hB.le_frameSumSecondDeriv (j + 1) hj 1 one_pos z hz (max (M * sv) σ)
    (htT.trans (le_max_left _ _)) hlow2
  have hQg : 0 ≤ (max (M * sv) σ) ^ (2 * (j + 1) + 6) := pow_nonneg hT20 _
  have hLg : (2 - 1) * jf (j + 1 + 1) z - max (C (j + 1) 1) 0 * (max (M * sv) σ) ^ (2 * (j + 1) + 6)
      ≤ frameSumSecondDeriv e (jf (j + 1)) z := by
    have := mul_le_mul_of_nonneg_right (le_max_left (C (j + 1) 1) 0) hQg
    linarith
  have hg0 : 0 ≤ m⁻¹ * jf (j + 1) z := mul_nonneg (inv_nonneg.2 hm.le) hjn
  have hσm : σ ^ (2 * j + 6) = m * (m⁻¹ * jf (j + 1) z) := by
    rw [hσ]; field_simp
  have hQ : (max (M * sv) σ) ^ (2 * (j + 1) + 6) ≤ M ^ (2 * (j + 1) + 6) * m +
      m * (1 + m⁻¹ * jf (j + 1) z * √(m⁻¹ * jf (j + 1) z)) := by
    refine (max_pow_le_pow_add_pow _ _ hT0 hσ0 _).trans (add_le_add ?_ ?_)
    · rw [← hsm]; exact mul_pow_le_pow_mul_pow_of_le j _ hM0 hs0 hs1 (by omega)
    · rw [show 2 * (j + 1) + 6 = 2 * j + 8 by ring]
      exact pow_le_mul_one_add_mul_sqrt_of_pow_eq j hm hm1 hg0 hσ0 hσm
  have hu : 1 ≤ 1 + m⁻¹ * jf (j + 1) z * √(m⁻¹ * jf (j + 1) z) := by
    have := mul_nonneg hg0 (Real.sqrt_nonneg (m⁻¹ * jf (j + 1) z)); linarith
  refine ⟨mul_nonneg (inv_nonneg.2 hm.le) (hB.nonneg j z hz), ?_, hg0,
    mul_nonneg (inv_nonneg.2 hm.le) (hB.nonneg (j + 1 + 1) z hz), ?_, ?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hm]
    calc jf j z ≤ M * m := hIH j le_rfl
      _ = m * M := mul_comm _ _
  · rw [frameSumSecondDeriv_const_mul]
    refine inv_mul_sub_le_inv_mul_of_le hm hLf ?_ (le_max_right _ _) hB1
    rw [← hsm]; exact mul_pow_le_pow_mul_pow_of_le j _ hM0 hs0 hs1 (by omega)
  · rw [frameSumSecondDeriv_const_mul]
    exact inv_mul_sub_mul_le_inv_mul_of_le hm hLg hQ hu (le_max_right _ _) (pow_nonneg hM0 _) hB2
  · rw [frameGradientSq_const_mul]; exact inv_sq_mul_le_four_mul_inv_mul_of_le (hB.frameGradientSq_le j (by omega) z hz)
  · rw [frameGradientSq_const_mul]; exact inv_sq_mul_le_four_mul_inv_mul_of_le (hB.frameGradientSq_le (j + 1) hj z hz)

end RescaledJetBoundInduction
end MonopoleEquations
