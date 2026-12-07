import MonopoleEquations.CuspNeckDensities.InitialDensityCuspDepth
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties]

lemma eventuallyEq_potentialViaExpCoord_of_half_le_norm (P : LengthIndependentData) (hP : P.IsAdmissible) {q0 : ℝ × ℝ × ℂ} (hq : q0 ∈ admissibleDomain P) {j k : ℤ}
    (hred : latticeReduce q0.1 q0.2.2 = latticeRelativeCoord j k q0) (h1 : 1 / 2 ≤ ‖latticeRelativeCoord j k q0‖) :
    ContDiffAt ℝ ∞ (potentialViaExpCoord P.constants j k) q0 ∧ ∀ᶠ q in 𝓝 q0, q ∈ admissibleDomain P ∧ initialDensity P.constants q.1 q.2.1 q.2.2 = potentialViaExpCoord P.constants j k q := by
  obtain ⟨hl, hS, ht⟩ := hq
  have hc := admissibleConstants_of_isAdmissible P hP
  have hbig : 100 ≤ P.baseModulus / 2 := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  have hl4 : 4 ≤ q0.1 := by linarith
  obtain ⟨hbr, hbi⟩ := abs_latticeReduce_re_le_and_abs_im_le hl4 q0.2.2
  rw [hred] at hbr hbi
  have hr := abs_le.1 hbr
  have hi := abs_le.1 hbi
  have htA : |q0.2.1| * P.constants.lengthOffset < 1 := by nlinarith [cuspDepth_nonneg hc q0.1 q0.2.2, abs_nonneg q0.2.1]
  have hpi := Real.pi_lt_d2
  have hz := exp_ne_one_and_norm_localCoordAtOne_exp_ge (V := latticeRelativeCoord j k q0) (by linarith) (by linarith)
  have hD : isVertical .horizontalDeck = false := rfl
  refine ⟨contDiffAt_potentialViaExpCoord hc Fact.out j k (by linarith) hz.1 (fun j' => ?_), ?_⟩
  · have hlb : P.constants.neighbourDepth .horizontalDeck j' (exp (latticeRelativeCoord j k q0)) ≤ 2 * q0.1 := by
      fin_cases j'
      · show P.constants.neighbourDepth .horizontalDeck 0 _ ≤ _
        rw [neighbourDepth_zero_of_not_isVertical hD, logNorm_exp]
        have a := smoothRamp_le_abs (a := P.constants.initialDepth) (s := -2 * (latticeRelativeCoord j k q0).re) (by linarith [hc.twenty_le_initialDepth])
        have b : |-2 * (latticeRelativeCoord j k q0).re| ≤ q0.1 := by rw [abs_le]; constructor <;> linarith
        linarith
      · show P.constants.neighbourDepth .horizontalDeck 1 _ ≤ _
        rw [neighbourDepth_one_of_not_isVertical hD, logNorm_exp]
        have a := smoothRamp_le_abs (a := P.constants.initialDepth) (s := 2 * (latticeRelativeCoord j k q0).re) (by linarith [hc.twenty_le_initialDepth])
        have b : |2 * (latticeRelativeCoord j k q0).re| ≤ q0.1 := by rw [abs_le]; constructor <;> linarith
        linarith
      · show P.constants.neighbourDepth .horizontalDeck 2 _ ≤ _
        rw [neighbourDepth_two_of_not_isVertical hD]
        refine (smoothRamp_le_max_zero (by linarith [hc.twenty_le_initialDepth])).trans (max_le ?_ (by linarith))
        rcases hz.2 with h | h
        · rw [localCoordAtOne, h, div_zero]; simp [logNorm]; linarith
        · have := logNorm_ge_of_exp_neg_div_le_norm h
          have : |(latticeRelativeCoord j k q0).re| ≤ q0.1 / 2 := hbr
          linarith
    exact scaleOfModulus_estimate_of_le_two_mul P.constants hc (by linarith) (neighbourDepth_nonneg hc _ _ _) hlb
  · have ev1 : ∀ᶠ q in 𝓝 q0, P.baseModulus / 2 < q.1 := continuousAt_const.eventually_lt continuousAt_fst hl
    have ev2 : ∀ᶠ q in 𝓝 q0, ‖latticeRelativeCoord j k q - latticeRelativeCoord j k q0‖ < 1 / 8 :=
      ((continuous_latticeRelativeCoord j k).continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simp)
    have ev3 : ∀ᶠ q in 𝓝 q0, |q.1 - q0.1| < 1 / 8 :=
      (continuousAt_fst.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simp)
    have ev4 : ∀ᶠ q in 𝓝 q0, |q.2.1| * P.constants.lengthOffset < 1 :=
      ((continuous_fst.comp continuous_snd).abs.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const htA
    filter_upwards [ev1, ev2, ev3, ev4] with q e1 e2 e3 e4
    have hl10 : 10 < q.1 := by linarith
    have hq4 : 4 ≤ q.1 := by linarith
    have e3' := abs_lt.1 e3
    have d1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) e2
    have d2 := lt_of_le_of_lt (Complex.abs_im_le_norm _) e2
    simp only [Complex.sub_re, Complex.sub_im] at d1 d2
    have d1' := abs_lt.1 d1
    have d2' := abs_lt.1 d2
    have hV : 3 / 8 ≤ ‖latticeRelativeCoord j k q‖ := by
      have := norm_sub_norm_le (latticeRelativeCoord j k q0) (latticeRelativeCoord j k q)
      rw [norm_sub_rev] at this; linarith
    have hVre : |(latticeRelativeCoord j k q).re| < q.1 / 2 + 1 := by rw [abs_lt]; constructor <;> linarith
    have hVim : |(latticeRelativeCoord j k q).im| < π + 1 := by rw [abs_lt]; constructor <;> linarith
    have hz' := exp_ne_one_and_norm_localCoordAtOne_exp_ge (V := latticeRelativeCoord j k q) (by linarith) (by rw [abs_le]; constructor <;> linarith)
    have hlg : -(3 / 2 * q.1) < logNorm (localCoordAtOne (exp (latticeRelativeCoord j k q))) := by
      rcases hz'.2 with h | h
      · rw [localCoordAtOne, h, div_zero]; simp [logNorm]; linarith
      · have := logNorm_ge_of_exp_neg_div_le_norm h; have := abs_lt.1 hVre; linarith
    have hUA : initialDensity P.constants q.1 q.2.1 q.2.2 = potentialViaExpCoord P.constants j k q := by
      rw [eq_latticeRelativeCoord_add_latticePoint j k q, initialDensity_add_latticePoint_of_four_le hq4]
      exact initialDensity_eq_basePotential_horizontalDeck P hP q.1 q.2.1 e1 (latticeRelativeCoord j k q) (by rw [abs_lt] at hVre ⊢; constructor <;> linarith) hz'.1 hlg
    have hSf : q.2.2 ∈ offPunctures q.1 := by
      rw [eq_latticeRelativeCoord_add_latticePoint j k q, add_latticePoint_mem_offPunctures_iff hq4]; exact mem_offPunctures_of_quarter_le_norm hl10 hVre hVim (by linarith)
    have hbe : cuspDepth P.constants q.1 q.2.2 = 0 := by
      rw [eq_latticeRelativeCoord_add_latticePoint j k q, cuspDepth_add_latticePoint _ hq4]
      unfold cuspDepth
      split_ifs with h
      · have hrr := latticeReduce_eq_self_of_norm_lt_one hl10 hVre hVim (by linarith)
        rw [hrr] at h ⊢
        have hs := ((Fact.out : TwoArtanhHalfProperties).norm_localCoord_exp_bounds (latticeRelativeCoord j k q) (by linarith)).1
        have e5 : Real.exp (-q.1) ≤ 1 / 101 := by
          have := exp_neg_le_one_div_one_add (x := q.1) (by linarith)
          have : 1 / (1 + q.1) ≤ 1 / 101 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        exact triangularEndDepthSum_twistCoordinate_eq_zero hc (three_le_norm_exp_two_mul_mul hl10 (a := 3) (by norm_num)
          (by nlinarith [Real.exp_pos (-q.1)]) le_rfl)
      · rfl
    exact ⟨⟨e1, hSf, by rw [hbe, add_zero]; exact e4⟩, hUA⟩

end
end MonopoleEquations.PeriodicInitialDensity
