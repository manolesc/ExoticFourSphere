import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.GluingParameterBounds
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem monotone_of_isSmoothPositivePart {ρ : ℝ → ℝ} (h : IsSmoothPositivePart ρ) : Monotone ρ :=
  monotone_of_deriv_nonneg (h.contDiff.differentiable (by simp)) (fun s => (h.deriv_nonneg_and_le_one s).1)

theorem monotone_sub_of_isSmoothPositivePart {ρ : ℝ → ℝ} (h : IsSmoothPositivePart ρ) : Monotone (fun s => s - ρ s) := by
  have hd : Differentiable ℝ ρ := h.contDiff.differentiable (by simp)
  have hd' : Differentiable ℝ (fun s => s - ρ s) := differentiable_id.sub hd
  apply monotone_of_deriv_nonneg hd'
  intro s
  have : HasDerivAt (fun s => s - ρ s) (1 - deriv ρ s) s := (hasDerivAt_id s).sub (hd s).hasDerivAt
  rw [this.deriv]; linarith [(h.deriv_nonneg_and_le_one s).2]

theorem abs_sub_le_of_isSmoothPositivePart {ρ : ℝ → ℝ} (h : IsSmoothPositivePart ρ) (a b : ℝ) : |ρ a - ρ b| ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · have h1 := monotone_of_isSmoothPositivePart h hab
    have h2 : a - ρ a ≤ b - ρ b := monotone_sub_of_isSmoothPositivePart h hab
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have h1 := monotone_of_isSmoothPositivePart h hab
    have h2 : b - ρ b ≤ a - ρ a := monotone_sub_of_isSmoothPositivePart h hab
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem nonneg_of_isSmoothPositivePart {ρ : ℝ → ℝ} (h : IsSmoothPositivePart ρ) (s : ℝ) : 0 ≤ ρ s := by
  have := monotone_of_isSmoothPositivePart h (show min s (-1) ≤ s from min_le_left _ _)
  rwa [h.eq_zero_of_le_neg_one _ (min_le_right _ _)] at this

theorem le_one_of_isSmoothPositivePart {ρ : ℝ → ℝ} (h : IsSmoothPositivePart ρ) {s : ℝ} (hs : s ≤ 1) : ρ s ≤ 1 := by
  have := monotone_of_isSmoothPositivePart h hs; rwa [h.eq_self_of_one_le 1 le_rfl] at this

theorem le_of_isSmoothPositivePart {ρ : ℝ → ℝ} (h : IsSmoothPositivePart ρ) {s a : ℝ} (hs : s ≤ a) (ha : 1 ≤ a) : ρ s ≤ a := by
  have := monotone_of_isSmoothPositivePart h hs; rwa [h.eq_self_of_one_le a ha] at this

theorem smoothStep_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem smoothStep_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
theorem smoothStep_nonneg (x : ℝ) : 0 ≤ smoothStep x := Real.smoothTransition.nonneg x
theorem smoothStep_monotone : Monotone smoothStep := Real.smoothTransition.monotone
theorem smoothStep_contDiff : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff (n := ⊤)

theorem two_thousand_le_baseModulus (P : LengthIndependentData) (h : P.IsAdmissible) : 2000 ≤ P.baseModulus := by
  have := h.hundred_mul_terminalDepth_add_lengthOffset_le; have := h.twenty_le_initialDepth; have := h.one_le_lengthOffset; have := h.initialDepth_add_two_le_terminalDepth; nlinarith

theorem two_hundred_pi_le_collarLength (P : LengthIndependentData) (h : P.IsAdmissible) : 200 * π ≤ P.collarLength P.baseBound := (h.arctanSinh_estimate_of_threshold_le P.baseBound le_rfl).2

theorem interpolatedBound_eq (P : LengthIndependentData) (L s : ℝ) :
    P.interpolatedBound L s = P.baseBound + smoothStep (s - P.totalDepth L) * (2 * π * L ^ 3 - P.collarLength P.baseBound) := by
  simp only [LengthIndependentData.interpolatedBound, LengthIndependentData.interpolatedCollarLength, LengthIndependentData.collarLength, LengthIndependentData.halfBaseModulus]; ring

theorem one_le_log_div_baseModulus (P : LengthIndependentData) (h : P.IsAdmissible) {L : ℝ} (hL : 1000 * (P.baseModulus + P.collarLength P.baseBound) ≤ L) :
    1 ≤ Real.log (L / P.baseModulus) := by
  have hl := two_thousand_le_baseModulus P h
  have hA := two_hundred_pi_le_collarLength P h
  have hp : 0 < π := Real.pi_pos
  have h1 : 1000 * P.baseModulus ≤ L := by nlinarith
  have h2 : 1000 ≤ L / P.baseModulus := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; norm_num at this; linarith

theorem collarLength_le_two_pi_mul_cube (P : LengthIndependentData) (h : P.IsAdmissible) {L : ℝ} (hL : 1000 * (P.baseModulus + P.collarLength P.baseBound) ≤ L) :
    P.collarLength P.baseBound ≤ 2 * π * L ^ 3 := by
  have hl := two_thousand_le_baseModulus P h
  have hA := two_hundred_pi_le_collarLength P h
  have hp : 3 < π := Real.pi_gt_three
  have h1 : 1000 * P.collarLength P.baseBound ≤ L := by nlinarith
  have hL1 : 1 ≤ L := by nlinarith
  have h2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have : L ≤ L ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ L)]
  nlinarith

theorem totalDepth_le_iff_six_le_shiftedDepth (P : LengthIndependentData) (h : IsSmoothPositivePart P.cutoff) (L s : ℝ) (hd : 2 ≤ P.logDepth L) :
    P.totalDepth L ≤ s ↔ 6 ≤ P.shiftedDepth L s := by
  simp only [LengthIndependentData.totalDepth, LengthIndependentData.shiftedDepth]
  constructor
  · intro hs
    rw [h.eq_self_of_one_le _ (by linarith)]; linarith
  · intro hs
    by_contra hc
    have hc := not_le.mp hc
    rcases le_total 2 s with h2 | h2
    · rw [h.eq_self_of_one_le _ (by linarith)] at hs; linarith
    · have := le_one_of_isSmoothPositivePart h (show s - 1 ≤ 1 by linarith); linarith

theorem pathParameterBounds_of_standardHypotheses (P : LengthIndependentData) (L : ℝ) (hstd : P.StandardHypotheses) (hL : 1000 * (P.baseModulus + P.collarLength P.baseBound) ≤ L) : P.PathParameterBounds L := by
  have hok := hstd.isAdmissible
  have hρ := hok.isSmoothPositivePart
  have hl := two_thousand_le_baseModulus P hok
  have hA := two_hundred_pi_le_collarLength P hok
  have hp : 3 < π := Real.pi_gt_three
  have hLl : 1000 * P.baseModulus ≤ L := by nlinarith
  have ha := one_le_log_div_baseModulus P hok hL
  have hd1 : 2 ≤ P.logDepth L := by simp only [LengthIndependentData.logDepth]; linarith
  have hK : 0 ≤ 2 * π * L ^ 3 - P.collarLength P.baseBound := by linarith [collarLength_le_two_pi_mul_cube P hok hL]
  have hsm := hρ.contDiff
  have hst := smoothStep_contDiff
  have hpl : 0 < P.baseModulus := by linarith
  have hLp : 0 < L := by linarith
  have hAc := hok.one_le_lengthOffset
  have sm3 : ContDiff ℝ ∞ (P.interpolatedCollarLength L) := by
    show ContDiff ℝ ∞ (fun s => P.collarLength P.baseBound + smoothStep (s - P.totalDepth L) * (2 * π * L ^ 3 - P.collarLength P.baseBound))
    exact contDiff_const.add ((hst.comp (contDiff_id.sub contDiff_const)).mul contDiff_const)
  have hlt : ∀ s, P.shiftedDepth L s < 6 → s < P.totalDepth L := fun s ht => by
    by_contra hc
    exact absurd ((totalDepth_le_iff_six_le_shiftedDepth P hρ L s hd1).1 (not_lt.1 hc)) (not_le.2 ht)
  refine ⟨⟨?_, ?_, sm3⟩, fun s => ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun s => ⟨?_, ?_, totalDepth_le_iff_six_le_shiftedDepth P hρ L s hd1, ?_, ?_⟩,
    ⟨⟨?_, ?_⟩, rfl, ?_, hd1, by linarith, by linarith⟩⟩
  · show ContDiff ℝ ∞ (fun s => P.cutoff (s - 1) - P.logDepth L)
    exact (hsm.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  · show ContDiff ℝ ∞ (fun s => P.interpolatedCollarLength L s - P.halfBaseModulus - 2 * P.sliceParam)
    exact (sm3.sub contDiff_const).sub contDiff_const
  · simp only [LengthIndependentData.collarLength, LengthIndependentData.interpolatedBound]; ring
  · simp only [LengthIndependentData.interpolatedCollarLength]; linarith [mul_nonneg (smoothStep_nonneg (s - P.totalDepth L)) hK]
  · rw [interpolatedBound_eq]; linarith [mul_nonneg (smoothStep_nonneg (s - P.totalDepth L)) hK]
  · intro ht
    rw [interpolatedBound_eq, smoothStep_eq_zero_of_nonpos (show s - P.totalDepth L ≤ 0 by linarith [hlt s ht])]; ring
  · intro hs
    rw [interpolatedBound_eq, smoothStep_eq_zero_of_nonpos (show s - P.totalDepth L ≤ 0 by linarith)]; ring
  · intro hs
    simp only [LengthIndependentData.interpolatedCollarLength]; rw [smoothStep_eq_one_of_one_le (show 1 ≤ s - P.totalDepth L by linarith)]; ring
  · intro a b hab
    simp only [LengthIndependentData.interpolatedCollarLength]
    have := smoothStep_monotone (sub_le_sub_right hab (P.totalDepth L))
    nlinarith [mul_le_mul_of_nonneg_right this hK]
  · intro a b hab
    simp only [LengthIndependentData.shiftedDepth]; linarith [monotone_of_isSmoothPositivePart hρ (sub_le_sub_right hab 1)]
  · intro s s'
    simp only [LengthIndependentData.shiftedDepth]
    have := abs_sub_le_of_isSmoothPositivePart hρ (s - 1) (s' - 1)
    rw [show P.cutoff (s - 1) - P.logDepth L - (P.cutoff (s' - 1) - P.logDepth L) = P.cutoff (s - 1) - P.cutoff (s' - 1) by ring]
    rwa [show s - 1 - (s' - 1) = s - s' by ring] at this
  · intro hs; simp only [LengthIndependentData.shiftedDepth]; rw [hρ.eq_zero_of_le_neg_one _ (by linarith)]; ring
  · intro hs; simp only [LengthIndependentData.shiftedDepth]; rw [hρ.eq_self_of_one_le _ (by linarith)]
  · simp only [LengthIndependentData.rampedModulus, LengthIndependentData.shiftedDepth]
    have h1 : P.cutoff (-(P.cutoff (s - 1) - P.logDepth L) - 1) ≤ Real.log (L / P.baseModulus) :=
      le_of_isSmoothPositivePart hρ (by simp only [LengthIndependentData.logDepth]; linarith [nonneg_of_isSmoothPositivePart hρ (s - 1)]) ha
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by positivity)] at h2
    calc P.baseModulus * Real.exp (P.cutoff (-(P.cutoff (s - 1) - P.logDepth L) - 1)) ≤ P.baseModulus * (L / P.baseModulus) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = L := by field_simp
  · simp only [LengthIndependentData.rampedModulus, LengthIndependentData.shiftedDepth]
    rw [hρ.eq_zero_of_le_neg_one (0 - 1) (by norm_num)]
    have : -(0 - P.logDepth L) - 1 = Real.log (L / P.baseModulus) := by simp only [LengthIndependentData.logDepth]; ring
    rw [this, hρ.eq_self_of_one_le _ ha, Real.exp_log (by positivity)]; field_simp
  · simp only [scaleParameter]; exact inv_nonneg.2 (by linarith)
  · simp only [scaleParameter, scaleOfModulus]; exact inv_anti₀ (by linarith) (by linarith)
  · simp only [scaleParameter]; exact inv_pos.2 (by linarith)

end MonopoleEquations.GluingParameterBounds

namespace MonopoleEquations.SurfaceDegenerationHypotheses
theorem depthParameterHypotheses_holds : DepthParameterHypotheses := fun P g h => MonopoleEquations.GluingParameterBounds.pathParameterBounds_of_standardHypotheses P g.depth h.standardHypotheses h.le_depth
instance instFactDepthParameterHypotheses : Fact DepthParameterHypotheses := ⟨depthParameterHypotheses_holds⟩
end MonopoleEquations.SurfaceDegenerationHypotheses
