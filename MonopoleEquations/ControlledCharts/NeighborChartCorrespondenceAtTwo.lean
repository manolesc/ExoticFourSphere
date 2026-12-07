import MonopoleEquations.ControlledCharts.NeighborChartCorrespondence
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartTransitions
open MonopoleEquations.BubbleGluing

lemma two_add_localCoordAtOne_div_two_sub {w : ℂ} (hw : w + 1 ≠ 0) : (2 + localCoordAtOne w) / (2 - localCoordAtOne w) = w := by
  simp only [localCoordAtOne]; field_simp; ring

lemma localCoordAtOne_two_add_div_two_sub {z : ℂ} (hz : 2 - z ≠ 0) : localCoordAtOne ((2 + z) / (2 - z)) = z := by
  have e1 : (2 + z) / (2 - z) + 1 = 4 / (2 - z) := by field_simp; ring
  have e2 : (2 + z) / (2 - z) - 1 = 2 * z / (2 - z) := by field_simp; ring
  rw [localCoordAtOne, e1, e2]; field_simp; ring

lemma neighborChartCorrespondence_horizontal_two : NeighborChartCorrespondence false 2 := by
  have hc : neighborChartMap false 2 = fun z : ComplexTwoSpace => (z.1, (fun x : ℂ => (2 + x) / (2 - x)) z.2) := by funext z; simp [neighborChartMap]
  have hb : neighborChartDepth false 2 = fun w => -logNorm (localCoordAtOne w) := by funext w; simp [neighborChartDepth]
  have hm : cornerMultiplicity false 2 = 1 := by simp [cornerMultiplicity]
  have hg : cornerIndex false = 1 := rfl
  constructor
  · intro z h1 h2 hs
    rw [hc, hb, hm, hg]
    have e2 : 2 - z.2 ≠ 0 := fun e => ne_of_norm_lt_one_of_one_le_norm hs (a := 2) (by simp) (by linear_combination -e)
    have e3 : 2 + z.2 ≠ 0 := fun e => ne_of_norm_lt_one_of_one_le_norm hs (a := -2) (by simp) (by linear_combination e)
    refine ⟨h1, div_ne_zero e3 e2, ?_, by show -logNorm (localCoordAtOne ((2 + z.2) / (2 - z.2))) = -(1 * logNorm z.2); rw [localCoordAtOne_two_add_div_two_sub e2]; ring,
      by simp, ?_, ?_⟩
    · intro e; rw [div_eq_one_iff_eq e2] at e; exact h2 (by linear_combination e / 2)
    · refine isHolomorphicWithSignAt_one_fst_map_snd (g := fun x : ℂ => (2 + x) / (2 - x)) ?_ ?_ (d := 4 / (2 - z.2) ^ 2)
        (div_ne_zero (by norm_num) (pow_ne_zero 2 e2))
      · exact (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) e2
      · have := ((hasDerivAt_id z.2).const_add (2 : ℂ)).div ((hasDerivAt_id z.2).const_sub (2 : ℂ)) e2
        exact HasDerivAt.congr_deriv (f := fun x : ℂ => (2 + x) / (2 - x)) this (by simp only [id]; ring)
    · intro z' e
      simp only [Prod.mk.injEq] at e
      obtain ⟨ea, eb⟩ := e
      left
      by_cases e2' : 2 - z'.2 = 0
      · rw [e2', div_zero] at eb
        exact absurd eb.symm (div_ne_zero e3 e2)
      · rw [div_eq_div_iff e2' e2] at eb
        exact Prod.ext ea (by linear_combination eb / 4)
  · intro p h1 h0
    rw [hb] at h0
    have hX : localCoordAtOne p.2 ≠ 0 := by intro e; simp [e, logNorm] at h0
    have hw1 : p.2 + 1 ≠ 0 := by intro e; apply hX; simp [localCoordAtOne, e]
    refine ⟨(p.1, localCoordAtOne p.2), h1, hX, ?_, by rw [hb, hm]; simp, by rw [hg]; simp⟩
    rw [hc]; exact Prod.ext rfl (two_add_localCoordAtOne_div_two_sub hw1)

lemma neighborChartCorrespondence_vertical_two : NeighborChartCorrespondence true 2 := by
  have hc : neighborChartMap true 2 = fun z : ComplexTwoSpace => (z.1 * z.2, (fun x : ℂ => (2 - x ^ 2) / (2 + x ^ 2)) z.2) := by
    funext z; simp [neighborChartMap]
  have hb : neighborChartDepth true 2 = fun w => -logNorm (localCoordAtOne w) := by funext w; simp [neighborChartDepth]
  have hm : cornerMultiplicity true 2 = 2 := by simp [cornerMultiplicity]
  have hg : cornerIndex true = 2 := rfl
  constructor
  · intro z h1 h2 hs
    rw [hc, hb, hm, hg]
    have hs2 : ‖z.2 ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs (by norm_num)
    have e2 : 2 + z.2 ^ 2 ≠ 0 := fun e => ne_of_norm_lt_one_of_one_le_norm hs2 (a := -2) (by simp) (by linear_combination e)
    have e3 : 2 - z.2 ^ 2 ≠ 0 := fun e => ne_of_norm_lt_one_of_one_le_norm hs2 (a := 2) (by simp) (by linear_combination -e)
    have hX : localCoordAtOne ((2 - z.2 ^ 2) / (2 + z.2 ^ 2)) = -z.2 ^ 2 := by
      have f1 : (2 - z.2 ^ 2) / (2 + z.2 ^ 2) + 1 = 4 / (2 + z.2 ^ 2) := by field_simp; ring
      have f2 : (2 - z.2 ^ 2) / (2 + z.2 ^ 2) - 1 = -2 * z.2 ^ 2 / (2 + z.2 ^ 2) := by field_simp; ring
      rw [localCoordAtOne, f1, f2]; field_simp; ring
    have hw0 : (2 - z.2 ^ 2) / (2 + z.2 ^ 2) ≠ 0 := div_ne_zero e3 e2
    refine ⟨mul_ne_zero h1 h2, hw0, ?_,
      by show -logNorm (localCoordAtOne ((2 - z.2 ^ 2) / (2 + z.2 ^ 2))) = -(2 * logNorm z.2); rw [hX, logNorm_neg, logNorm_sq],
      by simp [logNorm_mul h1 h2], ?_, ?_⟩
    · intro e; rw [div_eq_one_iff_eq e2] at e
      exact h2 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination -e / 2))
    · refine isHolomorphicWithSignAt_one_mul_snd_map_snd (g := fun x : ℂ => (2 - x ^ 2) / (2 + x ^ 2)) ?_ ?_ (d := -8 * z.2 / (2 + z.2 ^ 2) ^ 2)
        (div_ne_zero (mul_ne_zero (by norm_num) h2) (pow_ne_zero 2 e2)) h2
      · exact (analyticAt_const.sub (analyticAt_id.pow 2)).div (analyticAt_const.add (analyticAt_id.pow 2)) e2
      · have := ((hasDerivAt_pow 2 z.2).const_sub (2 : ℂ)).div ((hasDerivAt_pow 2 z.2).const_add (2 : ℂ)) e2
        exact HasDerivAt.congr_deriv (f := fun x : ℂ => (2 - x ^ 2) / (2 + x ^ 2)) this (by norm_num; ring)
    · intro z' e
      simp only [Prod.mk.injEq] at e
      obtain ⟨ea, eb⟩ := e
      by_cases e2' : 2 + z'.2 ^ 2 = 0
      · rw [e2', div_zero] at eb
        exact absurd eb.symm hw0
      · rw [div_eq_div_iff e2' e2] at eb
        have hsq : (z'.2 - z.2) * (z'.2 + z.2) = 0 := by linear_combination -eb / 4
        rcases mul_eq_zero.1 hsq with h | h
        · have h' : z'.2 = z.2 := by linear_combination h
          rw [h'] at ea
          left; exact Prod.ext (mul_right_cancel₀ h2 ea) h'
        · have h' : z'.2 = -z.2 := by linear_combination h
          rw [h'] at ea
          right; refine Prod.ext ?_ h'
          show z'.1 = -z.1
          exact mul_right_cancel₀ h2 (by linear_combination -ea)
  · intro p h1 h0
    rw [hb] at h0
    have hX : localCoordAtOne p.2 ≠ 0 := by intro e; simp [e, logNorm] at h0
    have hw1 : p.2 + 1 ≠ 0 := by intro e; apply hX; simp [localCoordAtOne, e]
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-localCoordAtOne p.2) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by rintro rfl; apply hX; linear_combination hs
    have hXs : localCoordAtOne p.2 = -s ^ 2 := by linear_combination hs
    refine ⟨(p.1 / s, s), div_ne_zero h1 hs0, hs0, ?_, ?_, ?_⟩
    · rw [hc]; refine Prod.ext (div_mul_cancel₀ _ hs0) ?_
      show (2 - s ^ 2) / (2 + s ^ 2) = p.2
      rw [← two_add_localCoordAtOne_div_two_sub hw1, hXs]; ring_nf
    · rw [hb, hm]; show -logNorm (localCoordAtOne p.2) = -(2 * logNorm s); rw [hXs, logNorm_neg, logNorm_sq]
    · rw [hg]; simp only [if_true]
      rw [← logNorm_mul (div_ne_zero h1 hs0) hs0, div_mul_cancel₀ _ hs0]

end MonopoleEquations.CornerChartTransitions
