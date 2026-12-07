import MonopoleEquations.AreaEstimates.UntwistedLogCoordSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ConjugateBasePotentialPositivity
open MonopoleEquations.ThickPuncturedDiscCharts MonopoleEquations.UntwistedLogCoord

theorem untwistedLogCoord_spec (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) : ∀ y ∈ openCentreNhd P b,
    ‖untwistedLogCoord P y‖ < 1 / 400 ∧ untwistedLogCoord P y ∈ offPunctures P.baseModulus ∧ twistCoordOfLog P.baseModulus (untwistedLogCoord P y) = P.radialTwistMap (-1) y ∧ IsSmoothNear (untwistedLogCoord P) y ∧
    P.cuspDepthOfData (untwistedLogCoord P y) = endDepthSumConj P.constants y ∧ ‖localCoordAtOne (exp (untwistedLogCoord P y))‖ ≤ Real.exp (-(2 * P.baseModulus) + P.baseModulus / 2) := by
  intro y hy
  obtain ⟨W, hW1, hWp, hWp', hWv, hpsi, hX⟩ := exists_eq_untwistedLogCoord_of_mem_openCentreNhd P b hs hpun hath y hy
  have hl : 2300 ≤ P.baseModulus := (baseModulus_bounds P hs).1
  have hred : latticeReduce P.baseModulus W = W := latticeReduce_eq_self_of_norm_lt_two hath _ (by linarith) W (by linarith)
  have hsm : IsSmoothNear (untwistedLogCoord P) y := by
    filter_upwards [(isOpen_openCentreNhd P b).mem_nhds hy] with y' hy'
    exact contDiffAt_untwistedLogCoord P b hs hpun hath y' hy'
  rw [hpsi]
  refine ⟨hW1, ?_, hWv, hsm, ?_, hX⟩
  · show latticeReduce P.baseModulus W ≠ puncturePos P.baseModulus ∧ latticeReduce P.baseModulus W ≠ -puncturePos P.baseModulus
    rw [hred]
    exact ⟨hWp', hWp⟩
  · have h := hs.cuspDepthProperties.cuspDepth_eq_triangularEndDepthSum_of_near W 0 0 (by rw [latticePoint_zero_zero, sub_zero]; linarith)
    rw [h, latticePoint_zero_zero, sub_zero, hWv, triangularEndDepthSum_conj_radialTwistMap_neg_one]

theorem injOn_untwistedLogCoord (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) : InjOn (untwistedLogCoord P) (openCentreNhd P b) := by
  intro y1 h1 y2 h2 he
  have e1 := (untwistedLogCoord_spec P b hs hpun hath y1 h1).2.2.1
  have e2 := (untwistedLogCoord_spec P b hs hpun hath y2 h2).2.2.1
  rw [he] at e1
  have h3 : P.radialTwistMap (-1) y1 = P.radialTwistMap (-1) y2 := e1.symm.trans e2
  have h4 := congrArg (P.radialTwistMap 1) h3
  rwa [radialTwistMap_radialTwistMap_neg, radialTwistMap_radialTwistMap_neg] at h4

theorem untwistedLogCoord_radialTwistMap_twistCoordOfLog (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) : ∀ x₀ ∈ offPunctures P.baseModulus, ‖x₀‖ < 1 →
    ‖localCoordAtOne (exp x₀)‖ ≤ Real.exp (-(2 * P.baseModulus) + P.thickRadius) → P.cuspDepthOfData x₀ ≤ b →
    P.radialTwistMap 1 (twistCoordOfLog P.baseModulus x₀) ∈ compactCentreSet P b ∧ untwistedLogCoord P (P.radialTwistMap 1 (twistCoordOfLog P.baseModulus x₀)) = x₀ := by
  intro x₀ hSf hx1 hX hb
  obtain ⟨hl1, hl2, hl3⟩ := baseModulus_bounds P hs
  have hl : 10 < P.baseModulus := by linarith
  have hA := hpun P.baseModulus hl
  have hred : latticeReduce P.baseModulus x₀ = x₀ := latticeReduce_eq_self_of_norm_lt_two hath _ (by linarith) x₀ (by linarith)
  have hSf' : x₀ ≠ puncturePos P.baseModulus ∧ x₀ ≠ -puncturePos P.baseModulus := by
    have h : latticeReduce P.baseModulus x₀ ≠ puncturePos P.baseModulus ∧ latticeReduce P.baseModulus x₀ ≠ -puncturePos P.baseModulus := hSf
    rwa [hred] at h
  have hv0 : twistCoordOfLog P.baseModulus x₀ ≠ 0 := fun h => hSf'.1 (((hA.analyticAt_twistCoordOfLog x₀ (by linarith) hSf'.2).2.2.2.1).mp h)
  have hpsi : untwistedLogCoord P (P.radialTwistMap 1 (twistCoordOfLog P.baseModulus x₀)) = x₀ := by
    show twistCoordInv P.baseModulus (P.radialTwistMap (-1) (P.radialTwistMap 1 (twistCoordOfLog P.baseModulus x₀))) = x₀
    rw [radialTwistMap_neg_one_radialTwistMap_one]
    exact twistCoordInv_twistCoordOfLog hpun _ hl x₀ (by linarith) hSf'.2
  refine ⟨?_, hpsi⟩
  have hdeep := hs.cuspDepthProperties.cuspDepth_le_two_mul_abs_logNorm x₀ (by rw [hred]; exact hx1)
  rw [hred] at hdeep
  have hlgv : |logNorm (twistCoordOfLog P.baseModulus x₀)| ≤ max b (P.constants.initialDepth + 1) / 2 := by
    by_cases h : P.constants.initialDepth + 1 ≤ 2 * |logNorm (twistCoordOfLog P.baseModulus x₀)|
    · have := hdeep.2 (Or.inl h)
      have := le_max_left b (P.constants.initialDepth + 1)
      linarith
    · have := le_max_right b (P.constants.initialDepth + 1)
      linarith
  have hlogR : |logNorm (twistCoordOfLog P.baseModulus x₀)| < logRadiusBound P b := by unfold logRadiusBound; linarith
  have hnv : 0 < ‖twistCoordOfLog P.baseModulus x₀‖ := norm_pos_iff.mpr hv0
  have hny : ‖P.radialTwistMap 1 (twistCoordOfLog P.baseModulus x₀)‖ = ‖twistCoordOfLog P.baseModulus x₀‖ := norm_radialTwistMap P 1 _
  have hexpl : Real.exp (logNorm (twistCoordOfLog P.baseModulus x₀)) = ‖twistCoordOfLog P.baseModulus x₀‖ := Real.exp_log hnv
  refine ⟨?_, ?_, ?_⟩
  · rw [hny, ← hexpl]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (logNorm (twistCoordOfLog P.baseModulus x₀))])
  · rw [hny, ← hexpl]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (logNorm (twistCoordOfLog P.baseModulus x₀))])
  · by_cases h1 : |logNorm (twistCoordOfLog P.baseModulus x₀)| ≤ 1
    · rw [radialTwistMap_eq_self_of_abs_logNorm_le_one P 1 _ h1]
      by_cases hvm : twistCoordOfLog P.baseModulus x₀ = -1
      · rw [hvm, neg_add_cancel, norm_zero, mul_zero]
        positivity
      have hx0 : x₀ ≠ 0 := by
        intro h
        apply hvm
        rw [h]
        simp [twistCoordOfLog, twistCoordinate, localCoordAtOne]
      have hp := (hA.analyticAt_twistCoordOfLog x₀ (by linarith) hSf'.2).2.2.2.2 hx0
      have hn := norm_mul_norm_localCoordAtOne_eq_exp _ _ _ hp
      have hvp : 0 < ‖twistCoordOfLog P.baseModulus x₀ + 1‖ :=
        norm_pos_iff.mpr (fun h => hvm (eq_neg_of_add_eq_zero_left h))
      have hXv : Real.exp (-P.thickRadius) ≤ ‖localCoordAtOne (twistCoordOfLog P.baseModulus x₀)‖ := by
        have e1 : Real.exp (-(2 * P.baseModulus) + P.thickRadius) = Real.exp (-(2 * P.baseModulus)) * Real.exp P.thickRadius :=
          Real.exp_add _ _
        have e2 : Real.exp (-P.thickRadius) * Real.exp P.thickRadius = 1 := by
          rw [← Real.exp_add]; simp
        have h3 : Real.exp (-(2 * P.baseModulus)) ≤ ‖localCoordAtOne (twistCoordOfLog P.baseModulus x₀)‖ * (Real.exp (-(2 * P.baseModulus)) * Real.exp P.thickRadius) := by
          rw [← e1]
          calc Real.exp (-(2 * P.baseModulus)) = ‖localCoordAtOne (twistCoordOfLog P.baseModulus x₀)‖ * ‖localCoordAtOne (exp x₀)‖ := hn.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hX (norm_nonneg _)
        have hp0 := Real.exp_pos (-(2 * P.baseModulus))
        have h4' : Real.exp (-(2 * P.baseModulus)) * 1 ≤
            Real.exp (-(2 * P.baseModulus)) * (‖localCoordAtOne (twistCoordOfLog P.baseModulus x₀)‖ * Real.exp P.thickRadius) := by linarith
        have h4 : 1 ≤ ‖localCoordAtOne (twistCoordOfLog P.baseModulus x₀)‖ * Real.exp P.thickRadius := le_of_mul_le_mul_left h4' hp0
        calc Real.exp (-P.thickRadius) = Real.exp (-P.thickRadius) * 1 := (mul_one _).symm
          _ ≤ Real.exp (-P.thickRadius) * (‖localCoordAtOne (twistCoordOfLog P.baseModulus x₀)‖ * Real.exp P.thickRadius) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
          _ = ‖localCoordAtOne (twistCoordOfLog P.baseModulus x₀)‖ * (Real.exp (-P.thickRadius) * Real.exp P.thickRadius) := by ring
          _ = ‖localCoordAtOne (twistCoordOfLog P.baseModulus x₀)‖ := by rw [e2, mul_one]
      rw [norm_localCoordAtOne, le_div_iff₀ hvp] at hXv
      exact hXv
    · have hc : Real.exp (-P.thickRadius) ≤ 1 / 2 := exp_neg_le_half_of_one_le _ (by linarith)
      exact (mul_norm_add_one_lt_of_one_lt_abs_logNorm _ _ (Real.exp_pos _).le hc (by rw [logNorm_radialTwistMap]; exact not_le.mp h1)).le

end MonopoleEquations.ConjugateBasePotentialPositivity
