import MonopoleEquations.BubblingCompactness.PuncturedBallDensityRootEstimates
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallDensityBounds

theorem exists_bound_succ_of_bound [Fact GradientInteriorEstimate] [Fact RemovablePointSingularitySqNorm] (C : ℕ → ℝ → ℝ) (e : Frame) (j : ℕ → RealFourSpace → ℝ)
    (R : ℝ) (hR : 0 < R) (he : e.IsSmoothOn (ball 0 R)) (k : ℕ) (κ : ℝ)
    (hB : JetDensityInequalities C (k + 1) e (ball 0 R \ {0}) κ j)
    (ρ : ℝ) (hρ : 0 < ρ) (M : ℝ) (hM : ∀ i ≤ k, ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, j i y ≤ M) :
    ∃ ρ', 0 < ρ' ∧ ∃ M', ∀ y ∈ ball (0 : RealFourSpace) ρ' \ {0}, j (k + 1) y ≤ M' := by
  have hρ1p : 0 < min ρ (min 1 (R / 2)) := lt_min hρ (lt_min one_pos (by linarith))
  have hρ1a : min ρ (min 1 (R / 2)) ≤ ρ := min_le_left _ _
  have hρ1b : min ρ (min 1 (R / 2)) ≤ min 1 (R / 2) := min_le_right _ _
  have hρ1c : min ρ (min 1 (R / 2)) ≤ 1 := hρ1b.trans (min_le_left _ _)
  have hρ1d : min ρ (min 1 (R / 2)) ≤ R / 2 := hρ1b.trans (min_le_right _ _)
  set ρ1 := min ρ (min 1 (R / 2)) with hρ1
  have hsub1 : ball (0 : RealFourSpace) ρ1 \ {0} ⊆ ball 0 ρ \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball hρ1a)
  have hT1 : 1 ≤ max κ (max 1 M) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTκ : κ ≤ max κ (max 1 M) := le_max_left _ _
  have hTM : M ≤ max κ (max 1 M) := le_trans (le_max_right _ _) (le_max_right _ _)
  set T := max κ (max 1 M) with hTdef
  have hj : ∀ y ∈ ball (0 : RealFourSpace) ρ1 \ {0}, ∀ i ≤ k, j i y ≤ T ^ (2 * i + 4) :=
    fun y hy i hi => (hM i hi y (hsub1 hy)).trans (hTM.trans (le_self_pow₀ hT1 (by omega)))
  obtain ⟨CS, hCS, hg⟩ := exists_succ_le_div_norm_sq C e j R hR he k κ hB ρ1 hρ1p hρ1b M T hT1 hTκ
    (fun y hy => hM k le_rfl y (hsub1 hy)) hj
  set C3 := max (C (k + 1) (1 / 2)) 1 with hC3d
  have hC3 : 0 < C3 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hA1 : 1 ≤ max 1 CS := le_max_left _ _
  have hACS : CS ≤ max 1 CS := le_max_right _ _
  set A := max 1 CS with hAdef
  have hT0 : 0 ≤ T := by linarith
  have hX : 0 ≤ C3 * ((T ^ (2 * k + 6) + 1) * (T ^ 2 + A)) := by positivity
  set K' := CS + C3 * ((T ^ (2 * k + 6) + 1) * (T ^ 2 + A)) with hK'
  have hbd : ∀ y ∈ ball (0 : RealFourSpace) (ρ1 / 2) \ {0}, 0 ≤ j (k + 1) y ∧
      0 ≤ j (k + 1 + 1) y ∧ j (k + 1) y ≤ K' * ‖y‖ ^ (2 * (1 : ℝ) - 4) ∧
      frameGradientSq e (j (k + 1)) y ≤ 4 * j (k + 1) y * j (k + 1 + 1) y ∧
      (2 - (1 : ℝ) / 2) * j (k + 1 + 1) y -
        K' * ‖y‖ ^ ((1 : ℝ) - 2) * (1 + j (k + 1) y) ≤ frameSumSecondDeriv e (j (k + 1)) y := by
    intro y hy
    have hy1 : y ∈ ball (0 : RealFourSpace) ρ1 \ {0} :=
      sdiff_subset_sdiff_left (ball_subset_ball (by linarith)) hy
    have hyR : y ∈ ball (0 : RealFourSpace) R \ {0} :=
      sdiff_subset_sdiff_left (ball_subset_ball (by linarith)) hy1
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy.2
    have hn1 : ‖y‖ ≤ 1 := by have := mem_ball_zero_iff.1 hy.1; linarith
    have hgy := hg y hy
    have hg0 := hB.nonneg (k + 1) y hyR
    have hL0 := hB.le_frameSumSecondDeriv (k + 1) le_rfl (1 / 2) (by norm_num) y hyR _
      (hTκ.trans (le_max_left _ _)) (le_max_nthRoot_pow_of_le_pow j k y T hT0 (hj y hy1) hg0)
    have hex : 2 * (k + 1) + 6 = 2 * k + 8 := by ring
    rw [hex] at hL0
    have ht8 : 0 ≤ (max T (nthRoot (2 * k + 6) (j (k + 1) y))) ^ (2 * k + 8) :=
      pow_nonneg (hT0.trans (le_max_left _ _)) _
    have hL : (2 - 1 / 2) * j (k + 1 + 1) y -
        C3 * (max T (nthRoot (2 * k + 6) (j (k + 1) y))) ^ (2 * k + 8) ≤ frameSumSecondDeriv e (j (k + 1)) y := by
      have := mul_le_mul_of_nonneg_right (le_max_left (C (k + 1) (1 / 2)) 1) ht8
      linarith
    have hp1 : ‖y‖ ^ (2 * (1 : ℝ) - 4) = (‖y‖ ^ 2)⁻¹ := by
      rw [show (2 * (1 : ℝ) - 4) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le,
        Real.rpow_natCast]
    have hp2 : ‖y‖ ^ ((1 : ℝ) - 2) = ‖y‖⁻¹ := by
      rw [show ((1 : ℝ) - 2) = -1 by norm_num, Real.rpow_neg_one]
    rw [hp1, hp2]
    have hs0 : 0 ≤ nthRoot (2 * k + 6) (j (k + 1) y) := nthRoot_nonneg _ hg0
    have hs : nthRoot (2 * k + 6) (j (k + 1) y) ^ (2 * k + 6) = j (k + 1) y :=
      nthRoot_pow _ (by omega) hg0
    set g := j (k + 1) y with hgdef
    set sr := nthRoot (2 * k + 6) g with hsrdef
    set t := max T sr with htdef
    set n := ‖y‖ with hndef
    have hsA : sr ^ 2 * n ≤ A := by
      rcases le_total (sr ^ 2 * n) 1 with h | h
      · exact h.trans hA1
      · have h1 : sr ^ 2 * n ≤ (sr ^ 2 * n) ^ (k + 3) := le_self_pow₀ h (by omega)
        have h2 : (sr ^ 2 * n) ^ (k + 3) = g * n ^ (k + 3) := by
          rw [mul_pow, ← pow_mul, ← hs]; ring_nf
        have h3 : n ^ (k + 3) ≤ n ^ 2 := pow_le_pow_of_le_one hn.le hn1 (by omega)
        have h4 : g * n ^ 2 ≤ CS := by rw [le_div_iff₀ (by positivity)] at hgy; exact hgy
        have h5 := mul_le_mul_of_nonneg_left h3 hg0
        linarith
    have ht2 : t ^ 2 ≤ (T ^ 2 + A) / n := by
      have h1 := max_pow_le_pow_add_pow T sr hT0 hs0 2
      rw [le_div_iff₀ hn]
      have h2 : T ^ 2 * n ≤ T ^ 2 := mul_le_of_le_one_right (sq_nonneg T) hn1
      have h3 := mul_le_mul_of_nonneg_right h1 hn.le
      linarith
    have ht6 : t ^ (2 * k + 6) ≤ T ^ (2 * k + 6) + g := by
      have := max_pow_le_pow_add_pow T sr hT0 hs0 (2 * k + 6)
      rw [hs] at this
      exact this
    have ht8' : t ^ (2 * k + 8) = t ^ (2 * k + 6) * t ^ 2 := by ring
    have hkey : C3 * t ^ (2 * k + 8) ≤
        C3 * ((T ^ (2 * k + 6) + 1) * (T ^ 2 + A)) * n⁻¹ * (1 + g) := by
      rw [ht8']
      have hTp : 0 ≤ T ^ (2 * k + 6) := by positivity
      have a1 : t ^ (2 * k + 6) * t ^ 2 ≤ (T ^ (2 * k + 6) + g) * ((T ^ 2 + A) / n) :=
        mul_le_mul ht6 ht2 (by positivity) (by positivity)
      have a2 : T ^ (2 * k + 6) + g ≤ (T ^ (2 * k + 6) + 1) * (1 + g) := by
        nlinarith [mul_nonneg hTp hg0]
      have a3 : (T ^ (2 * k + 6) + g) * ((T ^ 2 + A) / n) ≤
          (T ^ (2 * k + 6) + 1) * (1 + g) * ((T ^ 2 + A) / n) :=
        mul_le_mul_of_nonneg_right a2 (by positivity)
      have a4 := mul_le_mul_of_nonneg_left (a1.trans a3) hC3.le
      refine a4.trans (le_of_eq ?_)
      field_simp
    refine ⟨hg0, hB.nonneg (k + 1 + 1) y hyR, ?_, hB.frameGradientSq_le (k + 1) le_rfl y hyR, ?_⟩
    · have h1 : CS / n ^ 2 ≤ K' * (n ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    · have h1 : C3 * ((T ^ (2 * k + 6) + 1) * (T ^ 2 + A)) * n⁻¹ * (1 + g) ≤
          K' * n⁻¹ * (1 + g) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      linarith
  obtain ⟨ρ2, M₂, hρ2, hM₂⟩ := (Fact.out : RemovablePointSingularitySqNorm) e (j (k + 1)) (j (k + 1 + 1))
    (ρ1 / 2) K' 1 (by positivity) one_pos le_rfl
    (isSmoothOn_mono he isOpen_ball (ball_subset_ball (by linarith)))
    ((hB.contDiffOn (k + 1)).mono (sdiff_subset_sdiff_left (ball_subset_ball (by linarith)))) hbd
  exact ⟨ρ2, hρ2, M₂, hM₂⟩

end PuncturedBallDensityBounds
end MonopoleEquations
