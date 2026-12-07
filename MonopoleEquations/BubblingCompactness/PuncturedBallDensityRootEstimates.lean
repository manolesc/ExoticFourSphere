import MonopoleEquations.BubblingCompactness.PuncturedBallDensityTranslation
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallDensityBounds

theorem le_max_nthRoot_pow_of_le_pow (j : ℕ → RealFourSpace → ℝ) (k : ℕ) (y : RealFourSpace) (T : ℝ) (hT0 : 0 ≤ T)
    (hj : ∀ i ≤ k, j i y ≤ T ^ (2 * i + 4)) (hg0 : 0 ≤ j (k + 1) y) :
    ∀ i ≤ k + 1, j i y ≤ (max T (nthRoot (2 * k + 6) (j (k + 1) y))) ^ (2 * i + 4) := by
  have hs0 := nthRoot_nonneg (2 * k + 6) hg0
  have hs := nthRoot_pow (2 * k + 6) (by omega) hg0
  intro i hi
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · exact (hj i (by omega)).trans (pow_le_pow_left₀ hT0 (le_max_left _ _) _)
  · have : i = k + 1 := by omega
    subst this
    have he : 2 * (k + 1) + 4 = 2 * k + 6 := by ring
    rw [he]
    calc j (k + 1) y = _ := hs.symm
      _ ≤ _ := pow_le_pow_left₀ hs0 (le_max_right _ _) _

theorem sq_le_one_add_sqrt_of_pow_eq (g sr : ℝ) (k : ℕ) (hs0 : 0 ≤ sr) (hs : sr ^ (2 * k + 6) = g) :
    sr ^ 2 ≤ 1 + √g := by
  rcases le_total sr 1 with h | h
  · have : sr ^ 2 ≤ 1 := pow_le_one₀ hs0 h
    linarith [Real.sqrt_nonneg g]
  · have h1 : sr ^ 2 ≤ sr ^ (k + 3) := pow_le_pow_right₀ h (by omega)
    have h2 : √g = sr ^ (k + 3) := by
      rw [← hs, show 2 * k + 6 = (k + 3) * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
    linarith

theorem max_nthRoot_pow_le (T g : ℝ) (k : ℕ) (hT : 0 ≤ T) (hg : 0 ≤ g) :
    (max T (nthRoot (2 * k + 6) g)) ^ (2 * k + 8) ≤ (T ^ (2 * k + 8) + 2) * (1 + g * √g) := by
  have hs0 : 0 ≤ nthRoot (2 * k + 6) g := nthRoot_nonneg _ hg
  have hs : nthRoot (2 * k + 6) g ^ (2 * k + 6) = g := nthRoot_pow _ (by omega) hg
  have h1 := max_pow_le_pow_add_pow T _ hT hs0 (2 * k + 8)
  have h2 : nthRoot (2 * k + 6) g ^ (2 * k + 8) = g * nthRoot (2 * k + 6) g ^ 2 := by
    rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add, hs]
  have h3 := sq_le_one_add_sqrt_of_pow_eq g _ k hs0 hs
  have hq : 0 ≤ √g := Real.sqrt_nonneg g
  have h4 : g ≤ 1 + g * √g := by
    rcases le_total g 1 with h | h
    · nlinarith [mul_nonneg hg hq]
    · have : 1 ≤ √g := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt h
      nlinarith
  have hTp : 0 ≤ T ^ (2 * k + 8) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 hg, mul_nonneg hTp (mul_nonneg hg hq)]

theorem exists_succ_le_div_norm_sq [Fact GradientInteriorEstimate] (C : ℕ → ℝ → ℝ) (e : Frame) (j : ℕ → RealFourSpace → ℝ) (R : ℝ)
    (hR : 0 < R) (he : e.IsSmoothOn (ball 0 R)) (k : ℕ) (κ : ℝ)
    (hB : JetDensityInequalities C (k + 1) e (ball 0 R \ {0}) κ j) (ρ : ℝ) (hρ : 0 < ρ)
    (hρR : ρ ≤ min 1 (R / 2)) (M T : ℝ) (hT1 : 1 ≤ T) (hTκ : κ ≤ T)
    (hM : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, j k y ≤ M)
    (hj : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, ∀ i ≤ k, j i y ≤ T ^ (2 * i + 4)) :
    ∃ C', 0 < C' ∧ ∀ x ∈ ball (0 : RealFourSpace) (ρ / 2) \ {0}, j (k + 1) x ≤ C' / ‖x‖ ^ 2 := by
  have hρ1 : ρ ≤ 1 := hρR.trans (min_le_left _ _)
  have hρ2 : ρ ≤ R / 2 := hρR.trans (min_le_right _ _)
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨K, hK⟩ := exists_frameBoundedOn_closedBall e R (R / 2) he (by linarith) 1
  set C1 := max (C k 1) 1 with hC1d
  set C2 := max (C (k + 1) 1) 1 with hC2d
  have hC1 : 0 < C1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC2 : 0 < C2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨CS, hCS, hShi⟩ := (Fact.out : GradientInteriorEstimate) K M
    (C1 * T ^ (2 * k + 6) + C2 * (T ^ (2 * k + 8) + 2))
  refine ⟨4 * CS, by positivity, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx.2
  have hxr : ‖x‖ < ρ / 2 := mem_ball_zero_iff.1 hx.1
  have hball : ball x (‖x‖ / 2) ⊆ ball 0 ρ \ {0} := by
    intro z hz
    have hz' : dist z x < ‖x‖ / 2 := hz
    rw [dist_eq_norm] at hz'
    refine ⟨mem_ball_zero_iff.2 ?_, fun h0 => ?_⟩
    · have := norm_sub_norm_le z x
      linarith
    · rw [mem_singleton_iff.1 h0, zero_sub, norm_neg] at hz'
      linarith
  have hbR' : ball (0 : RealFourSpace) ρ \ {0} ⊆ ball 0 R \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball (by linarith))
  have hbR : ball x (‖x‖ / 2) ⊆ ball 0 R := fun z hz => (hbR' (hball hz)).1
  have hbK : ball x (‖x‖ / 2) ⊆ closedBall 0 (R / 2) := fun z hz =>
    ball_subset_closedBall (ball_subset_ball hρ2 (hball hz).1)
  have heq : CS / (‖x‖ / 2) ^ 2 = 4 * CS / ‖x‖ ^ 2 := by field_simp; ring
  refine le_trans (hShi e (j k) (j (k + 1)) (j (k + 1 + 1)) x (‖x‖ / 2)
    (by positivity) (by linarith) (isSmoothOn_mono he isOpen_ball hbR) (frameBoundedOn_mono hK hbK le_rfl)
    ((hB.contDiffOn k).mono (hball.trans hbR')) ((hB.contDiffOn (k + 1)).mono (hball.trans hbR'))
    (fun y hy => ?_)) heq.le
  have hy0 := hball hy
  have hyR := hbR' hy0
  have hg0 := hB.nonneg (k + 1) y hyR
  have hLa := hB.le_frameSumSecondDeriv k (by omega) 1 one_pos y hyR T hTκ (hj y hy0)
  have hLb := hB.le_frameSumSecondDeriv (k + 1) le_rfl 1 one_pos y hyR _
    (hTκ.trans (le_max_left _ _)) (le_max_nthRoot_pow_of_le_pow j k y T hT0 (hj y hy0) hg0)
  have hex : 2 * (k + 1) + 6 = 2 * k + 8 := by ring
  rw [hex] at hLb
  have htp := max_nthRoot_pow_le T (j (k + 1) y) k hT0 hg0
  have hq := Real.sqrt_nonneg (j (k + 1) y)
  have hgq : 0 ≤ 1 + j (k + 1) y * √(j (k + 1) y) := by positivity
  have hT6 : 0 ≤ T ^ (2 * k + 6) := by positivity
  have hT8 : 0 ≤ T ^ (2 * k + 8) := by positivity
  have ht8 : 0 ≤ (max T (nthRoot (2 * k + 6) (j (k + 1) y))) ^ (2 * k + 8) :=
    pow_nonneg (hT0.trans (le_max_left _ _)) _
  have hc1 := mul_le_mul_of_nonneg_right (le_max_left (C k 1) 1) hT6
  have hc2 := mul_le_mul_of_nonneg_right (le_max_left (C (k + 1) 1) 1) ht8
  refine ⟨hB.nonneg k y hyR, hM y hy0, hg0, hB.nonneg (k + 1 + 1) y hyR, ?_, ?_,
    hB.frameGradientSq_le k (by omega) y hyR, hB.frameGradientSq_le (k + 1) le_rfl y hyR⟩
  · have : 0 ≤ C2 * (T ^ (2 * k + 8) + 2) := by positivity
    linarith
  · have h5 := mul_le_mul_of_nonneg_left htp hC2.le
    have h6 : 0 ≤ C1 * T ^ (2 * k + 6) * (1 + j (k + 1) y * √(j (k + 1) y)) :=
      by positivity
    nlinarith

end PuncturedBallDensityBounds
end MonopoleEquations
