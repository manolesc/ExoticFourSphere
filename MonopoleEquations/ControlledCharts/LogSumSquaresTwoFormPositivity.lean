import MonopoleEquations.ControlledCharts.LogTwoFormCoefficientDerivs
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NegInversionSymmetryInvariance
open MonopoleEquations.BubbleGluing

lemma logTwoFormCoefficients_zero_eq (x s : ℂ) : logTwoFormCoefficients (x, s) 0 = x * (((1 + x) * s - 2) ^ 2 - x ^ 2 * s ^ 2) := rfl
lemma logTwoFormCoefficients_one_eq (x s : ℂ) : logTwoFormCoefficients (x, s) 1 = ((√7 : ℝ) : ℂ) * x ^ 2 * s ^ 2 := rfl
lemma logTwoFormCoefficients_two_eq (x s : ℂ) : logTwoFormCoefficients (x, s) 2 = 2 * x * s * ((1 + x) * s - 2) := rfl
lemma logTwoFormCoefficients_three_eq (x s : ℂ) : logTwoFormCoefficients (x, s) 3 = ((√7 : ℝ) : ℂ) * x * s ^ 2 := rfl
lemma logTwoFormCoefficients_four_eq (x s : ℂ) : logTwoFormCoefficients (x, s) 4 = ((1 + x) * s - 2) ^ 2 - s ^ 2 := rfl

lemma sum_sum_pos_of_nonneg_of_pos_fin_five {F : Fin 5 → Fin 5 → ℝ} (hF : ∀ i j, 0 ≤ F i j) (i j : Fin 5) (h : 0 < F i j) :
    0 < ∑ i, ∑ j, F i j :=
  Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hF i j)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hF i j) ⟨j, Finset.mem_univ _, h⟩⟩

lemma ofReal_sqrt_seven_ne_zero : ((√7 : ℝ) : ℂ) ≠ 0 := by rw [Ne, Complex.ofReal_eq_zero]; positivity

lemma sum_sq_norm_cross_fderiv_pos_of_ne_zero {x s a b : ℂ} (hx : x ≠ 0) (hab : ((a, b) : ComplexTwoSpace) ≠ 0) :
    0 < ∑ i, ∑ j, ‖logTwoFormCoefficients (x, s) i * fderiv ℂ (fun p : ComplexTwoSpace => logTwoFormCoefficients p j) (x, s) (a, b) -
      logTwoFormCoefficients (x, s) j * fderiv ℂ (fun p : ComplexTwoSpace => logTwoFormCoefficients p i) (x, s) (a, b)‖ ^ 2 := by
  have d0 := fderiv_apply_of_hasDerivAt_partial (analyticAt_logTwoFormCoefficients 0 (x, s)).differentiableAt (hasDerivAt_logTwoFormCoefficients_zero_fst x s) (hasDerivAt_logTwoFormCoefficients_zero_snd x s) a b
  have d1 := fderiv_apply_of_hasDerivAt_partial (analyticAt_logTwoFormCoefficients 1 (x, s)).differentiableAt (hasDerivAt_logTwoFormCoefficients_one_fst x s) (hasDerivAt_logTwoFormCoefficients_one_snd x s) a b
  have d2 := fderiv_apply_of_hasDerivAt_partial (analyticAt_logTwoFormCoefficients 2 (x, s)).differentiableAt (hasDerivAt_logTwoFormCoefficients_two_fst x s) (hasDerivAt_logTwoFormCoefficients_two_snd x s) a b
  have d3 := fderiv_apply_of_hasDerivAt_partial (analyticAt_logTwoFormCoefficients 3 (x, s)).differentiableAt (hasDerivAt_logTwoFormCoefficients_three_fst x s) (hasDerivAt_logTwoFormCoefficients_three_snd x s) a b
  have d4 := fderiv_apply_of_hasDerivAt_partial (analyticAt_logTwoFormCoefficients 4 (x, s)).differentiableAt (hasDerivAt_logTwoFormCoefficients_four_fst x s) (hasDerivAt_logTwoFormCoefficients_four_snd x s) a b
  by_cases hs : s = 0
  · subst hs
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := fun ha => hab (by simp [ha])
      refine sum_sum_pos_of_nonneg_of_pos_fin_five (fun i j => by positivity) 0 4 ?_
      apply pow_pos (norm_pos_iff.mpr ?_)
      intro h
      rw [d0, d4, logTwoFormCoefficients_zero_eq, logTwoFormCoefficients_four_eq] at h
      simp only [partialXSquareDiffProduct, partialXShiftedSqSubSq, partialSSquareDiffProduct, partialSShiftedSqSubSq] at h
      exact ha (by linear_combination (-1 / 16 : ℂ) * h)
    · refine sum_sum_pos_of_nonneg_of_pos_fin_five (fun i j => by positivity) 2 4 ?_
      apply pow_pos (norm_pos_iff.mpr ?_)
      intro h
      rw [d2, d4, logTwoFormCoefficients_two_eq, logTwoFormCoefficients_four_eq] at h
      simp only [partialXLinearProduct, partialXShiftedSqSubSq, partialSLinearProduct, partialSShiftedSqSubSq] at h
      exact mul_ne_zero hx hb (by linear_combination (1 / 16 : ℂ) * h)
  · by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb => hab (by simp [hb])
      refine sum_sum_pos_of_nonneg_of_pos_fin_five (fun i j => by positivity) 2 3 ?_
      apply pow_pos (norm_pos_iff.mpr ?_)
      intro h
      rw [d2, d3, logTwoFormCoefficients_two_eq, logTwoFormCoefficients_three_eq] at h
      simp only [partialXLinearProduct, partialXSqrtSevenProduct, partialSLinearProduct, partialSSqrtSevenProduct] at h
      have : ((√7 : ℝ) : ℂ) * x ^ 2 * s ^ 2 * b = 0 := by linear_combination (-1 / 4 : ℂ) * h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ofReal_sqrt_seven_ne_zero (pow_ne_zero 2 hx)) (pow_ne_zero 2 hs)) hb this
    · refine sum_sum_pos_of_nonneg_of_pos_fin_five (fun i j => by positivity) 1 3 ?_
      apply pow_pos (norm_pos_iff.mpr ?_)
      intro h
      rw [d1, d3, logTwoFormCoefficients_one_eq, logTwoFormCoefficients_three_eq] at h
      simp only [partialXSqrtSevenSqProduct, partialXSqrtSevenProduct, partialSSqrtSevenSqProduct, partialSSqrtSevenProduct] at h
      have : ((√7 : ℝ) : ℂ) ^ 2 * a * x ^ 2 * s ^ 4 = 0 := by linear_combination (-1 : ℂ) * h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ofReal_sqrt_seven_ne_zero) ha) (pow_ne_zero 2 hx))
        (pow_ne_zero 4 hs) this

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties]

lemma realFourSpaceToComplexPair_ne_zero {v : RealFourSpace} (hv : v ≠ 0) : realFourSpaceToComplexPair v ≠ 0 := by
  obtain ⟨L, hL, hLs⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← hLs]; intro h; apply hv
  have := congrArg L h; simpa using this

lemma complexSecondDeriv_logSumSqTwoForms_mem_posDef {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators := by
  have hne : ∃ i, (fun p : ComplexTwoSpace => logTwoFormCoefficients p i) (realFourSpaceToComplexPair (complexPairToRealFourSpace u)) ≠ 0 := by
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; by_contra hc; push_neg at hc
    have := sum_norm_sq_logTwoFormCoefficients_pos hu.1; simp [hc] at this
  have FS := (Fact.out : HolomorphicMapCalculus).inner_complexSecondDeriv_log_sum_sq (h := fun i p => logTwoFormCoefficients p i) (x := complexPairToRealFourSpace u) (fun i => analyticAt_logTwoFormCoefficients i _) hne
  refine ((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff _ _ (isSmoothNear_comp_realFourSpaceToComplexPair (isSmoothNear_logSumSqTwoForms hu))).1.mp fun v hv => ?_
  have e := FS.2 v
  change ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ = _ at e
  rw [e, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  obtain ⟨x, s⟩ := u
  have hab := realFourSpaceToComplexPair_ne_zero hv
  generalize realFourSpaceToComplexPair v = w at hab ⊢
  obtain ⟨a, b⟩ := w
  exact div_pos (sum_sq_norm_cross_fderiv_pos_of_ne_zero hu.1 hab) (pow_pos (sum_norm_sq_logTwoFormCoefficients_pos hu.1) 2)

end

end MonopoleEquations.NegInversionSymmetryInvariance
