import MonopoleEquations.BubblingCompactness.SmallEnergyDyadicBallBound
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace RescaledJetBoundInduction
open JetBoundInduction

theorem smallEnergyDyadicBallBound_succ (hShi : GradientInteriorEstimate) (K : ℝ) (C : ℕ → ℝ → ℝ) (k j : ℕ) (hj : j + 1 ≤ k) (M : ℝ)
    (hM : 1 ≤ M) (h : SmallEnergyDyadicBallBound K C k j M) : ∃ M', 1 ≤ M' ∧ SmallEnergyDyadicBallBound K C k (j + 1) M' := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max (C j 1) 0 * M ^ (2 * j + 6) +
      max (C (j + 1) 1) 0 * (M ^ (2 * (j + 1) + 6) + 1) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by linarith
  have hB1 : max (C j 1) 0 * M ^ (2 * j + 6) ≤ B := by
    rw [hB]; exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (by positivity))
  have hB2 : max (C (j + 1) 1) 0 * (M ^ (2 * (j + 1) + 6) + 1) ≤ B := by
    rw [hB]; exact le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) (by positivity))
  obtain ⟨Cs, _, hCs⟩ := hShi K M B
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2) ^ (j + 1) := ⟨_, rfl⟩
  refine ⟨max M (Cs / ρ ^ 2), le_max_of_le_left hM, ?_⟩
  intro e jf t ht ht1 hFr hBs h0 i hi y hy
  have hIH := h e jf t ht ht1 hFr hBs h0
  have hball : ball (0 : RealFourSpace) ((1 / 2) ^ (j + 1)) ⊆ ball 0 ((1 / 2) ^ j) :=
    ball_subset_ball (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hm : 0 < t ^ 4 := by positivity
  rcases Nat.lt_or_ge i (j + 1) with hij | hij
  · exact (hIH i (by omega) y (hball hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hm.le)
  obtain rfl : i = j + 1 := by omega
  rw [← hρ] at hy
  have hsub : ball y ρ ⊆ ball (0 : RealFourSpace) ((1 / 2) ^ j) := by
    intro z hz
    rw [mem_ball] at hz hy ⊢
    calc dist z 0 ≤ dist z y + dist y 0 := dist_triangle _ _ _
      _ < ρ + ρ := add_lt_add hz hy
      _ = (1 / 2) ^ j := by rw [hρ]; ring
  have hsub1 : ball (0 : RealFourSpace) ((1 / 2) ^ j) ⊆ ball 0 1 :=
    ball_subset_ball (pow_le_one₀ (by norm_num) (by norm_num))
  have hsubU : ball y ρ ⊆ ball 0 1 := hsub.trans hsub1
  obtain ⟨sv, hs0, hts, hs1, hsv⟩ := exists_pow_succ_succ_eq_sq t ht ht1 j
  have hsm : sv ^ (2 * j + 4) = t ^ 4 := by
    rw [show 2 * j + 4 = (j + 2) * 2 by ring, pow_mul, hsv]; ring
  have hm1 : t ^ 4 ≤ 1 := pow_le_one₀ ht.le ht1
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have key := hCs e (fun z => (t ^ 4)⁻¹ * jf j z) (fun z => (t ^ 4)⁻¹ * jf (j + 1) z)
    (fun z => (t ^ 4)⁻¹ * jf (j + 1 + 1) z) y ρ hρ0 hρ1 (isSmoothOn_ball_of_subset hBs.frame_isSmoothOn hsubU)
    (frameBoundedOn_mono hFr hsubU) (contDiffOn_const.mul ((hBs.contDiffOn j).mono hsubU))
    (contDiffOn_const.mul ((hBs.contDiffOn (j + 1)).mono hsubU)) (fun z hz =>
      normalized_jet_estimates_of_jetDensityInequalities j hj M B (t ^ 4) t sv z hBs hM hB1 hB2 (hsubU hz) hm hm1 hs0.le hts hs1 hsm
        fun i hi => hIH i hi z (hsub hz))
  have key2 := (inv_mul_le_iff₀ hm).1 key
  calc jf (j + 1) y ≤ t ^ 4 * (Cs / ρ ^ 2) := key2
    _ = Cs / ρ ^ 2 * t ^ 4 := mul_comm _ _
    _ ≤ max M (Cs / ρ ^ 2) * t ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le

theorem exists_smallEnergyDyadicBallBound (hShi : GradientInteriorEstimate) (K : ℝ) (C : ℕ → ℝ → ℝ) (k : ℕ) :
    ∀ j ≤ k, ∃ M, 1 ≤ M ∧ SmallEnergyDyadicBallBound K C k j M := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨1, le_rfl, smallEnergyDyadicBallBound_zero K C k⟩
  | succ j ih =>
    intro hj
    obtain ⟨M, hM, h⟩ := ih (by omega)
    exact smallEnergyDyadicBallBound_succ hShi K C k j hj M hM h

end RescaledJetBoundInduction
end MonopoleEquations
