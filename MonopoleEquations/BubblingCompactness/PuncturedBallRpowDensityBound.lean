import MonopoleEquations.BubblingCompactness.PuncturedBallDensityTranslation
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallDensityBounds

theorem exists_bound_near_zero_of_le_norm_rpow [Fact RemovablePointSingularitySqNorm] (C : ℕ → ℝ → ℝ) (e : Frame) (j : ℕ → RealFourSpace → ℝ) (R δ K ρ κ : ℝ)
    (hR : 0 < R) (hδ : 0 < δ) (hρ : 0 < ρ) (he : e.IsSmoothOn (ball 0 R))
    (hB : JetDensityInequalities C 0 e (ball 0 R \ {0}) κ j)
    (hj0 : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, j 0 y ≤ K * ‖y‖ ^ (δ - 4)) :
    ∃ ρ', 0 < ρ' ∧ ∃ M, ∀ y ∈ ball (0 : RealFourSpace) ρ' \ {0}, j 0 y ≤ M := by
  set δ1 := min δ 1 with hδ1
  have hδ1p : 0 < δ1 := lt_min hδ one_pos
  have hδ11 : δ1 ≤ 1 := min_le_right _ _
  have hδ1δ : δ1 ≤ δ := min_le_left _ _
  set K0 := max K 0 with hK0
  have hK0p : 0 ≤ K0 := le_max_right _ _
  set b := min ρ (min 1 R) with hbdef
  have hb : 0 < b := lt_min hρ (lt_min one_pos hR)
  have hbρ : b ≤ ρ := min_le_left _ _
  have hb1 : b ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hbR : b ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  have hκ0 : 0 ≤ κ := hB.scale_nonneg
  set CB := max (C 0 (δ1 / 4)) 1 with hCBdef
  have hCB : 0 < CB := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbd : ∀ y ∈ ball (0 : RealFourSpace) b \ {0}, 0 ≤ j 0 y ∧ 0 ≤ j 1 y ∧
      j 0 y ≤ (K0 + CB * (κ ^ 6 + √K0)) * ‖y‖ ^ (2 * (δ1 / 2) - 4) ∧
      frameGradientSq e (j 0) y ≤ 4 * j 0 y * j 1 y ∧
      (2 - δ1 / 2 / 2) * j 1 y - (K0 + CB * (κ ^ 6 + √K0)) * ‖y‖ ^ (δ1 / 2 - 2) *
          (1 + j 0 y) ≤ frameSumSecondDeriv e (j 0) y := by
    intro y hy
    have hyR : y ∈ ball (0 : RealFourSpace) R \ {0} :=
      sdiff_subset_sdiff_left (ball_subset_ball hbR) hy
    have hyρ : y ∈ ball (0 : RealFourSpace) ρ \ {0} :=
      sdiff_subset_sdiff_left (ball_subset_ball hbρ) hy
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy.2
    have hn1 : ‖y‖ ≤ 1 := by have := mem_ball_zero_iff.1 hy.1; linarith
    have hf0 := hB.nonneg 0 y hyR
    have hfd : j 0 y ≤ K0 * ‖y‖ ^ (δ1 - 4) := by
      refine (hj0 y hyρ).trans ?_
      have h1 : ‖y‖ ^ (δ - 4) ≤ ‖y‖ ^ (δ1 - 4) :=
        Real.rpow_le_rpow_of_exponent_ge hn hn1 (by linarith)
      have h2 : 0 ≤ ‖y‖ ^ (δ - 4) := Real.rpow_nonneg hn.le _
      calc K * ‖y‖ ^ (δ - 4) ≤ K0 * ‖y‖ ^ (δ - 4) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) h2
        _ ≤ K0 * ‖y‖ ^ (δ1 - 4) := mul_le_mul_of_nonneg_left h1 hK0p
    have hE1 : 1 ≤ ‖y‖ ^ (δ1 / 2 - 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn hn1 (by linarith)
    have hsr0 : 0 ≤ nthRoot 4 (j 0 y) := nthRoot_nonneg 4 hf0
    have hsr4 : nthRoot 4 (j 0 y) ^ 4 = j 0 y := nthRoot_pow 4 (by norm_num) hf0
    have hL0 := hB.le_frameSumSecondDeriv 0 le_rfl (δ1 / 4) (by positivity) y hyR (max κ (nthRoot 4 (j 0 y)))
      (le_max_left _ _) (fun i hi => by
        have : i = 0 := by omega
        subst this
        calc j 0 y = nthRoot 4 (j 0 y) ^ 4 := hsr4.symm
          _ ≤ _ := pow_le_pow_left₀ hsr0 (le_max_right _ _) _)
    simp only [mul_zero, zero_add] at hL0
    have ht0 : 0 ≤ (max κ (nthRoot 4 (j 0 y))) ^ 6 := pow_nonneg (hκ0.trans (le_max_left _ _)) 6
    have hL : (2 - δ1 / 4) * j 1 y - CB * (max κ (nthRoot 4 (j 0 y))) ^ 6 ≤ frameSumSecondDeriv e (j 0) y := by
      have := mul_le_mul_of_nonneg_right (le_max_left (C 0 (δ1 / 4)) 1) ht0
      linarith
    set f := j 0 y with hfdef
    set sr := nthRoot 4 f
    set t := max κ sr
    set E := ‖y‖ ^ (δ1 / 2 - 2) with hEdef
    have ht6 : t ^ 6 ≤ κ ^ 6 + f * sr ^ 2 := by
      have := max_pow_le_pow_add_pow κ sr hκ0 hsr0 6
      have h64 : sr ^ 6 = f * sr ^ 2 := by rw [← hsr4]; ring
      linarith
    have hs2 : sr ^ 2 ≤ √K0 * E := by
      have hsq : (√K0 * E) ^ 2 = K0 * ‖y‖ ^ (δ1 - 4) := by
        rw [mul_pow, Real.sq_sqrt hK0p, hEdef, ← Real.rpow_mul_natCast hn.le]
        congr 2; push_cast; ring
      have h1 : (sr ^ 2) ^ 2 ≤ (√K0 * E) ^ 2 := by
        rw [hsq, ← pow_mul]; norm_num; rw [hsr4]; exact hfd
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    have hsk : 0 ≤ √K0 := Real.sqrt_nonneg _
    have h6 : 0 ≤ κ ^ 6 := by positivity
    have hE0 : 0 ≤ E := by linarith
    have hX : 0 ≤ CB * (κ ^ 6 + √K0) := by positivity
    refine ⟨hf0, hB.nonneg 1 y hyR, ?_, hB.frameGradientSq_le 0 le_rfl y hyR, ?_⟩
    · have hexp : (2 * (δ1 / 2) - 4) = δ1 - 4 := by ring
      rw [hexp]
      refine le_trans hfd (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hδ4 : (2 - δ1 / 2 / 2) = 2 - δ1 / 4 := by ring
      rw [hδ4]
      have hkey : CB * t ^ 6 ≤ (K0 + CB * (κ ^ 6 + √K0)) * E * (1 + f) := by
        have s1 : t ^ 6 ≤ κ ^ 6 + f * (√K0 * E) :=
          ht6.trans (by nlinarith [mul_le_mul_of_nonneg_left hs2 hf0])
        have h1 : 0 ≤ κ ^ 6 * (E - 1) := mul_nonneg h6 (by linarith)
        have h2 : 0 ≤ κ ^ 6 * E * f := by positivity
        have h3 : 0 ≤ √K0 * E := by positivity
        have s2 : κ ^ 6 + f * (√K0 * E) ≤ (κ ^ 6 + √K0) * E * (1 + f) := by nlinarith
        have h4 : 0 ≤ K0 * E * (1 + f) := by positivity
        have s3 : CB * t ^ 6 ≤ CB * ((κ ^ 6 + √K0) * E * (1 + f)) :=
          mul_le_mul_of_nonneg_left (s1.trans s2) hCB.le
        nlinarith
      linarith
  obtain ⟨ρ', M, hρ', hM⟩ := (Fact.out : RemovablePointSingularitySqNorm) e (j 0) (j 1) b
    (K0 + CB * (κ ^ 6 + √K0)) (δ1 / 2) hb (by positivity) (by linarith)
    (isSmoothOn_mono he isOpen_ball (ball_subset_ball hbR))
    ((hB.contDiffOn 0).mono (sdiff_subset_sdiff_left (ball_subset_ball hbR))) hbd
  exact ⟨ρ', hρ', M, hM⟩

end PuncturedBallDensityBounds
end MonopoleEquations
