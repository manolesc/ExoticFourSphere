import MonopoleEquations.CuspNeckDensities.LatticeBumpPoleNearCusp
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma latticeNeckDensity_sub_cuspDensity_le_neg_one (h : DensityHypotheses P) {CU δ : ℝ} (hδ : 0 < δ) (hU : ∀ τ B, P.IsOccurringParam τ B → ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ δ →
      latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) (P.polePosition τ B + ζ) ≤ CU - Real.log ‖ζ‖)
    {t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B) {x : ℂ} (hx : x ∈ P.densityDomain t) (hb1 : P.constants.terminalDepth + 20 ≤ P.cuspDepthOfData x)
    (hb2 : P.constants.lengthOffset + 4 * (57 + CU + P.massConst) ≤ P.cuspDepthOfData x) (hb3 : 6 - 2 * Real.log δ ≤ P.cuspDepthOfData x) :
    P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B x) - cuspDensity P.constants P.baseModulus t (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x)) ≤ -1 := by
  have hB : P.baseBound - 1 < B := by linarith [hD.1]
  have hl0 := le_baseModulus h
  have h10 := ten_lt_baseModulus h
  have hl4 : (4:ℝ) ≤ P.baseModulus := by linarith
  obtain ⟨ζ, hζ0, hζ1, hζ2, hUfl, hWζ⟩ := exists_latticeBumpSum_pole_near_cusp h hx.1 hb1 τ hB
  set a := 1 - smoothStep (τ - 2)
  have hs1 := h.isAdmissible.twenty_le_initialDepth; have hs3 := h.isAdmissible.initialDepth_add_two_le_terminalDepth; have hA := h.isAdmissible.one_le_lengthOffset
  have hne : P.cuspDepthOfData x ≠ 0 := by intro e; rw [e] at hb1; linarith
  obtain ⟨hr, -, -⟩ := h.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hx.1 hne
  obtain ⟨hs0, hs0', he⟩ := basePuncture_pos_and_le_exp h
  set xr := latticeReduce P.baseModulus x with hxrdef
  have hxr : ‖xr‖ < 1 := by linarith
  have hdeep : P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus xr)| := (h.cuspDepthProperties.cuspDepth_le_two_mul_abs_logNorm x hxr).2 (Or.inr (by linarith))
  set L := |logNorm (twistCoordOfLog P.baseModulus xr)|
  have hL : 21 ≤ L := by linarith
  have hζb := norm_le_exp_of_log_norm_le hζ0 hζ1
  have hζe : Real.exp (-L - 2 * P.baseModulus + 3) ≤ Real.exp (-(2 * P.baseModulus)) := Real.exp_le_exp.mpr (by linarith)
  have hζδ : ‖ζ‖ ≤ δ := by
    have : Real.exp (-L - 2 * P.baseModulus + 3) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_log hδ] at this; linarith
  have hUz := hU τ B hD ζ hζ0 hζδ
  have hkap := periodicCosecantProfile_le_log_nine h.twoLogCosecantProfileProperties h.isAdmissible.isSmoothAbs h.isAdmissible.one_le_neckShift (four_lt_neckPeriod h τ (pos_of_baseBound_sub_one_lt h hB).le) ((P.deformedCoordinateAtBaseModulus τ B x).re - P.neckPeriod τ B / 2)
  have hl9 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 9 by norm_num); linarith
  have hl9' : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hUg : P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B x) ≤ CU + L + 2 * P.baseModulus + 3 + 8 + P.massConst := by
    simp only [LengthIndependentData.latticeNeckDensity]; rw [hUfl]
    have k1 := mul_le_mul_of_nonneg_left hkap (smoothStep_nonneg (τ - 3))
    have k2 := mul_le_of_le_one_left hl9' (smoothStep_le_one (τ - 3))
    linarith
  set Wr := P.twistedCoordinate P.baseModulus a xr
  have hWr1 : ‖Wr‖ < 1 := by
    have := ((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus a h10 xr 0 0).2.2.2.2.2.2).mp (by simpa [rectangularLatticePoint] using hxr)
    simpa [rectangularLatticePoint] using this
  have hWSf : P.twistedCoordinate P.baseModulus a x ∈ offPunctures P.baseModulus := ((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus a h10 x 0 0).2.2.2.2.2.1).mpr hx.1
  have hred : latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus a x) = Wr := (h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus a h10 x 0 0).2.2.2.1
  have hWne : Wr ≠ (puncturePos P.baseModulus : ℂ) ∧ Wr ≠ -(puncturePos P.baseModulus : ℂ) := by rw [← hred]; exact hWSf
  have hv : ‖twistCoordOfLog P.baseModulus Wr‖ = ‖twistCoordOfLog P.baseModulus xr‖ := by
    rw [(h.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate P.baseModulus a h10 xr).1 hxr, modulusChange_self h hl4, LengthIndependentData.radialTwistMap, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlgW : |logNorm (twistCoordOfLog P.baseModulus Wr)| = L := by show |logNorm (twistCoordOfLog P.baseModulus Wr)| = |logNorm (twistCoordOfLog P.baseModulus xr)|; rw [logNorm, logNorm, hv]
  have hWs : ‖Wr‖ ≤ 2 * Real.exp (-(2 * P.baseModulus)) := by linarith
  have hη : ‖bubbleCoordinate P.baseModulus Wr‖ ≤ 3 := by
    have hs := (h.twoArtanhHalfProperties.norm_localCoord_exp_bounds Wr hWr1.le).2
    have he2 : Real.exp (2 * P.baseModulus) * Real.exp (-(2 * P.baseModulus)) = 1 := by rw [← Real.exp_add]; simp
    rw [bubbleCoordinate, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    nlinarith [Real.exp_pos (2 * P.baseModulus)]
  have hrat := le_logNorm_deriv_div_twistCoordOfLog h.twoArtanhHalfProperties (h.punctureEstimatesHold P.baseModulus h10) (by linarith) hWr1.le hWne.1 hWne.2 hη
  rw [hlgW] at hrat
  have hbexr : P.cuspDepthOfData xr = P.cuspDepthOfData x := by
    conv_rhs => rw [eq_latticeReduce_add_latticePoint P.baseModulus x]
    rw [h.cuspDepthProperties.cuspDepth_add_latticePoint]
  have hlt : P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog P.baseModulus Wr)) = P.cuspDepthOfData x := by
    rw [← hbexr, h.cuspDepthProperties.cuspDepth_eq_triangularEndDepthSum_of_near xr 0 0 (by simpa [rectangularLatticePoint] using hxr), latticePoint_zero_zero, sub_zero]
    exact triangularEndDepthSum_horizontalNeg_eq_of_norm_eq P.constants (by rw [Complex.norm_conj, Complex.norm_conj, hv])
  have htA : t * P.constants.lengthOffset ≤ 1 / 2 := by
    have h1 : t * P.constants.lengthOffset ≤ scaleOfModulus P.constants P.baseModulus * P.constants.lengthOffset := mul_le_mul_of_nonneg_right ht.2 (by linarith)
    have h2 : scaleOfModulus P.constants P.baseModulus * P.constants.lengthOffset ≤ 1 / 2 := by
      unfold scaleOfModulus; rw [inv_mul_le_iff₀ (by linarith)]; linarith
    linarith
  have hbe0 : 0 ≤ P.cuspDepthOfData x := h.cuspDepthProperties.cuspDepth_nonneg x
  have hgood : t * (P.constants.lengthOffset + P.cuspDepthOfData x) < 1 := by
    have := hx.2; rwa [abs_of_nonneg ht.1] at this
  have hGG := neg_two_mul_log_sub_two_le_selfInteractionTerm hA ht.1 hbe0 hgood htA
  have hlog := two_mul_log_le_div_four_add_three (show 0 < P.constants.lengthOffset + P.cuspDepthOfData x by linarith)
  simp only [cuspDensity]
  rw [hred, hlt]
  linarith

theorem exists_density_eq_cuspDensity_of_le_cuspDepth (h : DensityHypotheses P) : ∃ b2, P.constants.terminalDepth + 20 ≤ b2 ∧ ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ x ∈ P.densityDomain t,
    b2 ≤ P.cuspDepthOfData x → P.density t τ B x = cuspDensity P.constants (P.rampedModulus τ) t (latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)) := by
  obtain ⟨CU, δ, hδ, -, hU⟩ := exists_latticeBumpSum_pole_bound_of_isOccurringParam h
  refine ⟨max (P.constants.terminalDepth + 20) (max (P.constants.lengthOffset + 4 * (57 + CU + P.massConst)) (6 - 2 * Real.log δ)), le_max_left _ _, ?_⟩
  intro t τ B ht hD x hx hb
  have hb1 : P.constants.terminalDepth + 20 ≤ P.cuspDepthOfData x := le_trans (le_max_left _ _) hb
  have hb2 : P.constants.lengthOffset + 4 * (57 + CU + P.massConst) ≤ P.cuspDepthOfData x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb3 : 6 - 2 * Real.log δ ≤ P.cuspDepthOfData x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  have h10 := ten_lt_baseModulus h
  have hlge : ∀ τ, P.baseModulus ≤ P.rampedModulus τ := fun τ => (h.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have hUAc : ∀ l, P.baseModulus ≤ l → initialDensity P.constants l t (P.twistedCoordinate l 1 x) = cuspDensity P.constants l t (latticeReduce l (P.twistedCoordinate l 1 x)) := by
    intro l hl
    have h10' : 10 < l := by linarith
    refine h.initialDensityProperties.initialDensity_eq_cuspDensity_of_deep l t (by linarith [le_baseModulus h]) _ (((h.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 h10' x 0 0).2.2.2.2.2.1).mpr hx.1) ?_
    rw [(h.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l 1 h10' x).2.2]; linarith
  show (1 - smoothStep (τ - 1)) * initialDensity P.constants (P.rampedModulus τ) t (P.twistedCoordinate (P.rampedModulus τ) 1 x) + smoothStep (τ - 1) * P.cuspMaxDensity t τ B x = _
  rcases le_or_gt τ 1 with hτ | hτ
  · rw [smoothStep_of_nonpos (show τ - 1 ≤ 0 by linarith), smoothStep_of_nonpos (show τ - 2 ≤ 0 by linarith), hUAc _ (hlge τ)]; ring
  · have hlτ : P.rampedModulus τ = P.baseModulus := (h.coordinateFamilySpec.contDiff_rampedModulus.2 τ).2.1 (by linarith)
    have hU0 : P.cuspMaxDensity t τ B x = cuspDensity P.constants P.baseModulus t (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x)) := by
      simp only [LengthIndependentData.cuspMaxDensity]
      rw [if_pos (by simp only [LengthIndependentData.cuspDepthThreshold]; linarith)]
      exact regularizedMax_eq_left_of_sub_le_neg_one h.isAdmissible.isSmoothPositivePart (latticeNeckDensity_sub_cuspDensity_le_neg_one h hδ hU ht hD hx hb1 hb2 hb3)
    rw [hlτ, hU0]
    rcases le_or_gt τ 2 with hτ2 | hτ2
    · rw [smoothStep_of_nonpos (show τ - 2 ≤ 0 by linarith), sub_zero, hUAc P.baseModulus le_rfl]; ring
    · rw [smoothStep_of_one_le (show 1 ≤ τ - 1 by linarith)]; ring

end MonopoleEquations.CuspDensityBounds
