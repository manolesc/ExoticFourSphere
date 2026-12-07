import MonopoleEquations.NeckMetricEstimates.InterpolatedPotential
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.ProfileSecondDerivLowerBound
open BubbleGluing

theorem profileParameterBounds_div {w x y z u M : ℝ} (hM : 0 < M) (hw : 0 ≤ w) (hw1 : w ≤ 1) (h1 : 0 ≤ x) (h2 : x ≤ 3 / 5 * M)
    (h3 : x ≤ 2 * w * M) (h4 : y ≤ 1 / 10 * M) (h5 : y ≤ 2 * w * M) (h6 : 0 ≤ z) (h7 : z ≤ 2 * w * M) (h8 : 0 ≤ u)
    (h9 : u ≤ y) : ProfileParameterBounds w (x / M) (y / M) (z / M) (u / M) := by
  have : 0 ≤ y := h8.trans h9
  refine ⟨hw, hw1, ⟨by positivity, ?_, ?_⟩, ⟨by positivity, ?_, ?_⟩, ⟨by positivity, ?_⟩, by positivity, by gcongr⟩ <;>
    rwa [div_le_iff₀ hM]

theorem hasUniformDerivBounds_rescaledRemainder [Fact ProfileFunctionProperties] {ι : Type} {K : ι → BubblingData} {w M a b β : ι → ℝ} {e : ι → ℝ × ℝ → ℝ}
    (he : HasUniformDerivBounds 2 (singletonOneOne ι) 1 e) (he1 : ∀ i, e i (1, 1) = 1)
    (h : ∀ i, (K i).NumericalHypotheses ∧ (K i).kappa ≤ w i ∧ w i ≤ 1 ∧ 0 < a i ∧ 0 ≤ b i ∧ (K i).fullWidth ≤ M i ∧ a i ≤ 3 / 5 * M i ∧
      a i ≤ 2 * w i * M i ∧ (K i).constants.lengthOffset + b i ≤ (K i).kappa * (K i).gluing.depth ∧ 0 ≤ β i ∧ β i ≤ w i * (K i).gluing.depth) :
    HasUniformDerivBounds 2 (singletonOneOne ι) w fun i => rescaledRemainder (K i) (M i) (a i) (b i) (β i) (e i) := by
  refine hasUniformDerivBounds_smoothStep_interpolation (fun i => ?_) (hasUniformDerivBounds_profileBoundedPart_scaledProfileArgs (e := fun _ _ => 1) (fun i => ?_) (hasUniformDerivBounds_fun_const_of_isSmoothNear (isSmoothNear_of_contDiff contDiff_const _)) fun _ => rfl)
    (hasUniformDerivBounds_profileBoundedPart_scaledProfileArgs (fun i => ?_) he he1)
  all_goals
    obtain ⟨hn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h i
    obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses hn
    have hM := (two_mul_depth_add_two_le_fullWidth_le_widthOfDepth hn 0 0).1
    have hk := hn.2.1
    have hA := hn.1
    have hL : 0 < (K i).gluing.depth := by linarith
    have hkL := mul_pos hk hL
    have m1 := min_le_right (a i) (3 * ((K i).kappa * (K i).gluing.depth))
    have m2 : 0 ≤ min (a i) (3 * ((K i).kappa * (K i).gluing.depth)) := by positivity
    have m3 : (K i).kappa * (K i).gluing.depth ≤ w i * (K i).gluing.depth := by gcongr
    have m4 : w i * (2 * (K i).gluing.depth) ≤ w i * (K i).fullWidth := by gcongr <;> linarith
    have m5 : w i * (K i).fullWidth ≤ w i * M i := by gcongr; linarith
  · exact ⟨by positivity, by rwa [div_le_iff₀ hkL]⟩
  · exact profileParameterBounds_div (by linarith) (by linarith) h2 m2 (by linarith) (by linarith) (by linarith) (by linarith) h9
      (by linarith) (by linarith) (by linarith)
  · exact profileParameterBounds_div (by linarith) (by linarith) h2 h3.le h6 h7 (by linarith) (by linarith) h9
      (by linarith) (by linarith) (by linarith)

def profileWidthRatio (K : BubblingData) (p b : ℝ) : ℝ × ℝ → ℝ := widthRatio (K.widthExponent p) (Real.log K.gluing.depth / 2)
  (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))

theorem exists_norm_iteratedFDeriv_rescaledRemainder_le_mul_kappa [Fact ProfileFunctionProperties] : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : BubblingData, K.NumericalHypotheses → ∀ p a b, K.IsAdmissibleHeightDepth p a b → K.constants.lengthOffset + b ≤ K.kappa * K.gluing.depth →
    a ≤ 2 * K.kappa * K.widthOfDepth p b → IsSmoothNear (rescaledRemainder K (K.widthOfDepth p b) a b (K.constants.lengthOffset + b) (profileWidthRatio K p b)) (1, 1) ∧
      ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (rescaledRemainder K (K.widthOfDepth p b) a b (K.constants.lengthOffset + b) (profileWidthRatio K p b)) (1, 1)‖ ≤ C * K.kappa := by
  let J := {z : BubblingData × ℝ × ℝ × ℝ // z.1.NumericalHypotheses ∧ z.1.IsAdmissibleHeightDepth z.2.1 z.2.2.1 z.2.2.2 ∧ z.1.constants.lengthOffset + z.2.2.2 ≤ z.1.kappa * z.1.gluing.depth ∧
    z.2.2.1 ≤ 2 * z.1.kappa * z.1.widthOfDepth z.2.1 z.2.2.2}
  have he : HasUniformDerivBounds 2 (singletonOneOne J) 1 fun i => profileWidthRatio i.1.1 i.1.2.1 i.1.2.2.2 := by
    refine hasUniformDerivBounds_widthRatio ?_
    rintro ⟨⟨K, p, a, b⟩, hn, hr, h1, h2⟩
    dsimp only at *
    obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses hn
    have hA := hn.1
    have hb := hr.2.1
    have s1 := Real.smoothTransition.nonneg p
    have s2 := Real.smoothTransition.le_one p
    refine ⟨by linarith, ?_, div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 h1)) (by linarith), ?_⟩
    · unfold BubblingData.widthExponent
      rw [abs_of_nonneg (mul_nonneg (by linarith) s1)]
      nlinarith
    · rw [div_le_iff₀ (by linarith)]
      have : Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) ≤ Real.log K.gluing.depth := by
        refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  obtain ⟨h1, C, hC, h2⟩ := hasUniformDerivBounds_rescaledRemainder (K := fun i : J => i.1.1) (w := fun i => i.1.1.kappa)
    (M := fun i => i.1.1.widthOfDepth i.1.2.1 i.1.2.2.2) (a := fun i => i.1.2.2.1) (b := fun i => i.1.2.2.2)
    (β := fun i => i.1.1.constants.lengthOffset + i.1.2.2.2) he (fun i => by simp [profileWidthRatio, widthRatio]) (by
      rintro ⟨⟨K, p, a, b⟩, hn, hr, h1, h2⟩
      dsimp only at *
      obtain ⟨r1, r2, r3, r4⟩ := hr
      exact ⟨hn, le_rfl, by linarith [hn.2.2.1], by linarith, r2, (two_mul_depth_add_two_le_fullWidth_le_widthOfDepth hn p b).2, by linarith, h2, h1,
        by linarith [hn.1], h1⟩)
  exact ⟨C, hC, fun K hn p a b hr g1 g2 => ⟨h1 ⟨(K, p, a, b), hn, hr, g1, g2⟩ _ rfl,
    h2 ⟨(K, p, a, b), hn, hr, g1, g2⟩ _ rfl⟩⟩

def rescaledPotentialTerm (K : BubblingData) (M a b : ℝ) (t : ℝ × ℝ) : ℝ := -2 * Real.log t.1 + rescaledRemainder K M a b K.gluing.depth (fun _ => 1) t -
  regularizedLogSincProfile ((K.constants.lengthOffset + b) / K.fullWidth + K.gluing.depth / K.fullWidth * (t.2 - 1))

theorem exists_norm_iteratedFDeriv_rescaledPotentialTerm_le [hP : Fact ProfileFunctionProperties] : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : BubblingData, K.NumericalHypotheses → ∀ p a b, K.IsAdmissibleHeightDepth p a b → K.constants.lengthOffset + b ≤ K.kappa * K.gluing.depth →
    IsSmoothNear (rescaledPotentialTerm K (K.widthOfDepth p b) a b) (1, 1) ∧ ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (rescaledPotentialTerm K (K.widthOfDepth p b) a b) (1, 1)‖ ≤ C := by
  let J := {z : BubblingData × ℝ × ℝ × ℝ // z.1.NumericalHypotheses ∧ z.1.IsAdmissibleHeightDepth z.2.1 z.2.2.1 z.2.2.2 ∧ z.1.constants.lengthOffset + z.2.2.2 ≤ z.1.kappa * z.1.gluing.depth}
  have u1 := hasUniformDerivBounds_rescaledRemainder (K := fun i : J => i.1.1) (w := 1)
    (M := fun i => i.1.1.widthOfDepth i.1.2.1 i.1.2.2.2) (a := fun i => i.1.2.2.1) (b := fun i => i.1.2.2.2)
    (β := fun i => i.1.1.gluing.depth) (e := fun _ _ => 1) (hasUniformDerivBounds_fun_const_of_isSmoothNear (isSmoothNear_of_contDiff contDiff_const _)) (fun i => rfl) (by
      rintro ⟨⟨K, p, a, b⟩, hn, hr, h1⟩
      simp only [Pi.one_apply] at *
      obtain ⟨r1, r2, r3, r4⟩ := hr
      exact ⟨hn, by linarith [hn.2.2.1], le_rfl, by linarith, r2, (two_mul_depth_add_two_le_fullWidth_le_widthOfDepth hn p b).2, by linarith, by linarith, h1,
        by linarith, by linarith⟩)
  have hn : ∀ i : J, (0 ≤ (i.1.1.constants.lengthOffset + i.1.2.2.2) / i.1.1.fullWidth ∧ (i.1.1.constants.lengthOffset + i.1.2.2.2) / i.1.1.fullWidth ≤ 1 / 2) ∧
      0 ≤ i.1.1.gluing.depth / i.1.1.fullWidth ∧ i.1.1.gluing.depth / i.1.1.fullWidth ≤ 1 / 2 := by
    rintro ⟨⟨K, p, a, b⟩, hn, hr, h1⟩
    dsimp only at *
    obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses hn
    have hM := (two_mul_depth_add_two_le_fullWidth_le_widthOfDepth hn 0 0).1
    have hA := hn.1
    have hb := hr.2.1
    refine ⟨⟨div_nonneg (by linarith) (by linarith), ?_⟩, div_nonneg (by linarith) (by linarith), ?_⟩ <;>
      rw [div_le_iff₀ (by linarith)] <;> linarith
  have u2 := hasUniformDerivBounds_comp (Icc 0 (1 / 2)) isCompact_Icc regularizedLogSincProfile
    (fun y hy => hP.out.regularizedProfile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (hasUniformDerivBounds_affine_snd (w := 1) (β := fun i : J => (i.1.1.constants.lengthOffset + i.1.2.2.2) / i.1.1.fullWidth) (β' := fun i => i.1.1.gluing.depth / i.1.1.fullWidth)
      (by simp) (fun i => by rw [abs_of_nonneg (hn i).1.1]; simp only [Pi.one_apply]; linarith [(hn i).1.2])
      (fun i => by rw [abs_of_nonneg (hn i).2.1]; simp only [Pi.one_apply]; linarith [(hn i).2.2]))
    (fun i => by simpa using (hn i).1)
  obtain ⟨h1, C, hC, h2⟩ := ((hasUniformDerivBounds_fun_const_of_isSmoothNear (ι := J) (isSmoothNear_mul (isSmoothNear_of_contDiff (contDiff_const (c := (-2 : ℝ))) _) isSmoothNear_log_fst)).add u1).sub u2
  exact ⟨C, hC, fun K hn p a b hr g1 => ⟨h1 ⟨(K, p, a, b), hn, hr, g1⟩ _ rfl,
    fun j hj => (h2 ⟨(K, p, a, b), hn, hr, g1⟩ _ rfl j hj).trans_eq (mul_one C)⟩⟩

theorem isSmoothNear_neg_two_mul_log_and_deriv_deriv_eq : IsSmoothNear (fun x => -2 * Real.log x) 1 ∧ deriv (deriv fun x => -2 * Real.log x) 1 = 2 := by
  constructor
  · filter_upwards [eventually_ne_nhds (one_ne_zero (α := ℝ))] with t ht
    exact contDiffAt_const.mul (contDiffAt_id.log ht)
  · have : (deriv fun x => -2 * Real.log x) = fun x => -2 * x⁻¹ := by
      funext x; rw [deriv_const_mul_field, Real.deriv_log]
    rw [this, deriv_const_mul_field, deriv_inv]; norm_num

theorem isSmoothNear_and_sq_add_sq_le_fderiv_fderiv_neg_two_log_add {R : ℝ × ℝ → ℝ} (hR : IsSmoothNear R (1, 1)) (h : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j R (1, 1)‖ ≤ 1) :
    IsSmoothNear (fun t : ℝ × ℝ => -2 * Real.log t.1 + -2 * Real.log t.2 + R t) (1, 1) ∧ ∀ s t : ℝ, s ^ 2 + t ^ 2 ≤
      fderiv ℝ (fderiv ℝ fun t : ℝ × ℝ => -2 * Real.log t.1 + -2 * Real.log t.2 + R t) (1, 1) (s, t) (s, t) := by
  have s1 := isSmoothNear_mul (isSmoothNear_of_contDiff (contDiff_const (c := (-2 : ℝ))) _) isSmoothNear_log_fst
  have s2 := isSmoothNear_mul (isSmoothNear_of_contDiff (contDiff_const (c := (-2 : ℝ))) _) isSmoothNear_log_snd
  refine ⟨isSmoothNear_add (isSmoothNear_add s1 s2) hR, fun s t => ?_⟩
  rw [second_fderiv_add_apply (isSmoothNear_add s1 s2) hR, second_fderiv_add_apply s1 s2,
    second_fderiv_comp_linear_apply (g := fun x => -2 * Real.log x) (ψ := fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (fun y => hasFDerivAt_fst) isSmoothNear_neg_two_mul_log_and_deriv_deriv_eq.1,
    second_fderiv_comp_linear_apply (g := fun x => -2 * Real.log x) (ψ := fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun y => hasFDerivAt_snd) isSmoothNear_neg_two_mul_log_and_deriv_deriv_eq.1]
  have h1 := (abs_le.1 (abs_fderiv_fderiv_apply_le_of_norm_iteratedFDeriv_le R _ h (s, t) (s, t)).2).1
  have h2 : ‖(s, t)‖ * ‖(s, t)‖ ≤ s ^ 2 + t ^ 2 := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |s| |t| with h | h
    · rw [max_eq_right h, abs_mul_abs_self]; nlinarith
    · rw [max_eq_left h, abs_mul_abs_self]; nlinarith
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', isSmoothNear_neg_two_mul_log_and_deriv_deriv_eq.2]
  nlinarith

end MonopoleEquations.ProfileSecondDerivLowerBound
