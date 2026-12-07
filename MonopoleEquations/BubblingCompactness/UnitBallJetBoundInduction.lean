import MonopoleEquations.BubblingCompactness.UnitBallJetBound
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace JetBoundInduction

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem unitBallJetBound_succ (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) (hShi : GradientInteriorEstimate)
    (hJB : JetNormSqSecondDerivLowerBound) (K : ℝ) (j : ℕ) (C : ℝ) (hC : 1 ≤ C) (h : UnitBallJetBound P τ K j C) :
    ∃ C', 1 ≤ C' ∧ UnitBallJetBound P τ K (j + 1) C' := by
  obtain ⟨Cf, hCf0, hCf⟩ := hJB r s V P τ hP j 1 one_pos
  obtain ⟨Cg, hCg0, hCg⟩ := hJB r s V P τ hP (j + 1) 1 one_pos
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Cf * C ^ (2 * j + 6) + Cg * (C ^ (2 * (j + 1) + 6) + 1) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by linarith
  have hB1 : Cf * C ^ (2 * j + 6) ≤ B := by
    rw [hB]; exact le_add_of_nonneg_right (mul_nonneg hCg0.le (by positivity))
  have hB2 : Cg * (C ^ (2 * (j + 1) + 6) + 1) ≤ B := by
    rw [hB]; exact le_add_of_nonneg_left (mul_nonneg hCf0.le (by positivity))
  obtain ⟨Cs, _, hCs⟩ := hShi K C B
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2) ^ (j + 1) := ⟨_, rfl⟩
  refine ⟨max C (Cs / ρ ^ 2), le_max_of_le_left hC, ?_⟩
  intro D t hD ht ht1 hU hFr hBgOn h0 i hi y hy
  have hBgOn3 : D.BackgroundJetBoundOn P τ (j + 3) (ball 0 1) t := fun z hz =>
    ⟨backgroundJetBound_mono_order (hBgOn z hz).1 (by omega), (hBgOn z hz).2⟩
  have hIH := h D t hD ht ht1 hU hFr hBgOn3 h0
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
  have hsubU : ball y ρ ⊆ D.domain := (hsub.trans hsub1).trans hU
  obtain ⟨sv, hs0, hts, hs1, hsv⟩ := exists_pow_succ_succ_eq_sq t ht ht1 j
  have hsm : sv ^ (2 * j + 4) = t ^ 4 := by
    rw [show 2 * j + 4 = (j + 2) * 2 by ring, pow_mul, hsv]; ring
  have hm1 : t ^ 4 ≤ 1 := pow_le_one₀ ht.le ht1
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have key := hCs D.frame (fun z => (t ^ 4)⁻¹ * D.jetNormSq P j z) (fun z => (t ^ 4)⁻¹ * D.jetNormSq P (j + 1) z)
    (fun z => (t ^ 4)⁻¹ * D.jetNormSq P (j + 1 + 1) z) y ρ hρ0 hρ1 (isSmoothOn_ball_of_subset hD.frame_isSmoothOn hsubU)
    (frameBoundedOn_mono hFr (hsub.trans hsub1)) (contDiffOn_const.mul ((hCf D hD).1.mono hsubU))
    (contDiffOn_const.mul ((hCg D hD).1.mono hsubU)) (fun z hz =>
      normalized_jetNormSq_estimates P τ D hD j C Cf Cg B (t ^ 4) t sv z hC hCf0 hCg0 hB1 hB2 hCf hCg (hsubU hz) hm hm1
        hs0.le hts hs1 hsm (hBgOn z (hsub1 (hsub hz))).1 (hBgOn z (hsub1 (hsub hz))).2
        fun i hi => hIH i hi z (hsub hz))
  have key2 := (inv_mul_le_iff₀ hm).1 key
  calc D.jetNormSq P (j + 1) y ≤ t ^ 4 * (Cs / ρ ^ 2) := key2
    _ = Cs / ρ ^ 2 * t ^ 4 := mul_comm _ _
    _ ≤ max C (Cs / ρ ^ 2) * t ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le

theorem exists_unitBallJetBound (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) (hShi : GradientInteriorEstimate)
    (hJB : JetNormSqSecondDerivLowerBound) (K : ℝ) (k : ℕ) : ∃ C, 1 ≤ C ∧ UnitBallJetBound P τ K k C := by
  induction k with
  | zero => exact ⟨1, le_rfl, unitBallJetBound_zero P τ K⟩
  | succ j ih =>
    obtain ⟨C, hC, h⟩ := ih
    exact unitBallJetBound_succ P τ hP hShi hJB K j C hC h

end JetBoundInduction
end MonopoleEquations
