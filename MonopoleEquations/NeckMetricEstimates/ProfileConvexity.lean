import MonopoleEquations.NeckMetricEstimates.RescaledRemainderDerivBounds
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.ProfileSecondDerivLowerBound
open BubbleGluing

theorem eventually_pos_fst_and_pos_add_snd {A a b : ℝ} (ha : 0 < a) (hb : 0 < A + b) : ∀ᶠ q : ℝ × ℝ in 𝓝 (a, b), 0 < q.1 ∧ 0 < A + q.2 :=
  (continuous_fst.continuousAt.eventually (lt_mem_nhds ha)).and
    ((continuous_const.add continuous_snd).continuousAt.eventually (lt_mem_nhds hb))

theorem exists_second_fderiv_lower_bound_interpolatedPotential [Fact ProfileFunctionProperties] [Fact ProfileJetBounds] : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : BubblingData, K.NumericalHypotheses → C * K.kappa ≤ 1 → ∀ p a b, K.IsAdmissibleHeightDepth p a b →
    (p ≤ 0 ∨ K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth ∨ K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + b ∨ a ≤ 2 * K.kappa * K.widthOfDepth p b) →
    ∀ s t : ℝ, s ^ 2 / a ^ 2 + t ^ 2 / (K.constants.lengthOffset + b) ^ 2 ≤
      fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => K.interpolatedPotential p q.1 q.2) (a, b) (s, t) (s, t) := by
  obtain ⟨C, hC, hD⟩ := exists_norm_iteratedFDeriv_rescaledRemainder_le_mul_kappa
  refine ⟨C, hC, fun K hn hCk p a b hr hc s t => ?_⟩
  obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses hn
  obtain ⟨hM1, hle_width⟩ := two_mul_depth_add_two_le_fullWidth_le_widthOfDepth hn p b
  have hA := hn.1
  have hk := hn.2.1
  have hs := (isSmoothNear_interpolatedPotential hn hr).2.1
  have hr' := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hML : K.constants.lengthOffset + b < K.fullWidth := by unfold BubblingData.fullWidth; linarith
  by_cases h1 : p ≤ 0 ∨ K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + b
  · rw [widthOfDepth_eq_fullWidth hn p b h1] at r4
    obtain ⟨u1, u2⟩ := isSmoothNear_modelPotential_and_sq_div_le_fderiv_fderiv (A := K.constants.lengthOffset) (M := K.fullWidth) (a := a) (b := b) (by linarith) (by linarith) (by linarith) r2
      (by linarith) hML
    rw [(fderiv_eq_and_second_fderiv_eq_of_eqOn_open hs u1 (isOpen_lt continuous_const continuous_snd) (mem_closure_setOf_lt_snd a b) (Eventually.of_forall fun q hq => ?_)).2]
    · exact u2 s t
    · have hq' : b < q.2 := hq
      unfold BubblingData.interpolatedPotential
      rw [widthOfDepth_eq_fullWidth hn p q.2 (h1.imp id fun h => by linarith)]; ring
  have h2 : K.constants.lengthOffset + b ≤ K.kappa * K.gluing.depth := (not_le.1 fun h => h1 (Or.inr h)).le
  have hb : 0 < K.constants.lengthOffset + b := by linarith
  by_cases h3 : a ≤ 2 * K.kappa * K.widthOfDepth p b
  · obtain ⟨d1, d2⟩ := hD K hn p a b hr h2 h3
    obtain ⟨t1, t2⟩ := isSmoothNear_and_sq_add_sq_le_fderiv_fderiv_neg_two_log_add d1 fun j hj => (d2 j hj).trans hCk
    rw [(fderiv_eq_of_eventuallyEq_comp_affineRescale (β := K.constants.lengthOffset + b) (k := -2 * Real.log (a / K.constants.lengthOffset) - 2 * Real.log ((K.constants.lengthOffset + b) / K.constants.lengthOffset))
      (by linarith) hs t1 isOpen_univ (by simp) ?_ s t s t).2, ← div_pow, ← div_pow]
    · exact t2 _ _
    filter_upwards [eventually_pos_fst_and_pos_add_snd (by linarith : 0 < a) hb, eventually_interpolatedProfile_eq_rescaledRemainder hn (by linarith : 0 < a) hb (K.widthOfDepth p b) b (profileWidthRatio K p b)]
      with q ⟨q1, q2⟩ hq _
    have e2 : (affineRescale a b (K.constants.lengthOffset + b) q).2 = (K.constants.lengthOffset + q.2) / (K.constants.lengthOffset + b) := by
      simp only [affineRescale]; field_simp; ring
    have e1 : (affineRescale a b (K.constants.lengthOffset + b) q).1 = q.1 / a := rfl
    have ha : a ≠ 0 := by linarith
    have hA' : K.constants.lengthOffset ≠ 0 := by linarith
    have hkl : K.kappa * K.gluing.depth ≠ 0 := (mul_pos hk (by linarith)).ne'
    rw [interpolatedPotential_eq, hq, e1, e2, Real.log_div q1.ne' ha, Real.log_div q1.ne' hA', Real.log_div q2.ne' hA',
      Real.log_div q2.ne' hb.ne', Real.log_div ha hA', Real.log_div hb.ne' hA']
    · ring
    unfold profileWidthRatio widthRatio BubblingData.widthOfDepth
    rw [e2, Real.log_div q2.ne' hb.ne', Real.log_div hkl q2.ne', Real.log_div hkl hb.ne', mul_inv, mul_inv,
      ← Real.exp_neg, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    rw [show (Real.log (K.kappa * K.gluing.depth) - Real.log (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2) -
      (Real.log K.gluing.depth / 2)⁻¹ * (Real.log (K.constants.lengthOffset + q.2) - Real.log (K.constants.lengthOffset + b)) =
      (Real.log (K.kappa * K.gluing.depth) - Real.log (K.constants.lengthOffset + q.2)) / (Real.log K.gluing.depth / 2) by ring]
    ring
  have h4 : K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth := by tauto
  obtain ⟨u1, u2⟩ := isSmoothNear_modelPotential_and_sq_div_le_fderiv_fderiv (A := K.constants.lengthOffset) (M := K.widthOfDepth p b) (a := a) (b := b) (by linarith) (by linarith) (by linarith) r2
    (by linarith) (by linarith)
  rw [(fderiv_eq_and_second_fderiv_eq_of_eqOn_open hs u1 (isOpen_lt continuous_snd continuous_const) (mem_closure_setOf_snd_lt a b) ?_).2]
  · exact u2 s t
  have h5 : 2 * (K.kappa * K.gluing.depth) < a := by nlinarith
  filter_upwards [eventually_pos_fst_and_pos_add_snd (by linarith : 0 < a) hb,
    (continuous_fst.continuousAt (x := (a, b))).eventually (lt_mem_nhds h5)] with q ⟨q1, q2⟩ q3 hq
  have hq' : q.2 < b := hq
  have : smoothStep (q.1 / (K.kappa * K.gluing.depth) - 1) = 1 := Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hk (by linarith))]; linarith)
  unfold BubblingData.interpolatedPotential
  rw [this, widthOfDepth_eq_fullWidth_mul_exp hn p q.2 q2 (by linarith), widthOfDepth_eq_fullWidth_mul_exp hn p b hb h4]; ring

theorem exists_fderiv_potentialPerturbation_bound [Fact ProfileFunctionProperties] [Fact ProfileJetBounds] : ∃ C : ℝ, ∀ K : BubblingData, K.NumericalHypotheses → ∀ p a b, K.IsAdmissibleHeightDepth p a b →
    K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth → |fderiv ℝ (K.potentialPerturbation p) (a, b) (1, 0)| ≤ C / a ∧
    |fderiv ℝ (K.potentialPerturbation p) (a, b) (0, 1)| ≤ C / K.gluing.depth ∧
    |fderiv ℝ (fderiv ℝ (K.potentialPerturbation p)) (a, b) (1, 0) (0, 1)| ≤ C / (K.gluing.depth * a) ∧
    |fderiv ℝ (fderiv ℝ (K.potentialPerturbation p)) (a, b) (0, 1) (0, 1)| ≤ C / K.gluing.depth := by
  obtain ⟨C, hC, hD⟩ := exists_norm_iteratedFDeriv_rescaledPotentialTerm_le
  refine ⟨C, fun K hn p a b hr h4 => ?_⟩
  obtain ⟨n1, n2, n3, n4⟩ := bounds_of_numericalHypotheses hn
  have hA := hn.1
  have hk := hn.2.1
  have hL : 0 < K.gluing.depth := by linarith
  have ha : 0 < a := by linarith [hr.1]
  have hb : 0 < K.constants.lengthOffset + b := by linarith [hr.2.1]
  obtain ⟨d1, d2⟩ := hD K hn p a b hr (by linarith [mul_pos hk hL])
  have T := fderiv_eq_of_eventuallyEq_comp_affineRescale (β := K.gluing.depth) (k := -2 * Real.log (a / K.constants.lengthOffset) + regularizedLogSincProfile (K.fullWidth⁻¹ * K.constants.lengthOffset)) ha.ne' (isSmoothNear_interpolatedPotential hn hr).1 d1
    (isOpen_lt continuous_snd continuous_const) (mem_closure_setOf_snd_lt a b) (by
      filter_upwards [eventually_pos_fst_and_pos_add_snd ha hb, eventually_interpolatedProfile_eq_rescaledRemainder hn ha hL (K.widthOfDepth p b) b (fun _ => 1)] with q ⟨q1, q2⟩ hq hq'
      have hq'' : q.2 < b := hq'
      have hA' : K.constants.lengthOffset ≠ 0 := by linarith
      have e1 : (affineRescale a b K.gluing.depth q).1 = q.1 / a := rfl
      have e2 : (K.constants.lengthOffset + b) / K.fullWidth + K.gluing.depth / K.fullWidth * ((affineRescale a b K.gluing.depth q).2 - 1) = K.fullWidth⁻¹ * (K.constants.lengthOffset + q.2) := by
        simp only [affineRescale, div_eq_mul_inv _ K.fullWidth]
        generalize K.fullWidth⁻¹ = n
        field_simp; ring
      rw [show K.potentialPerturbation p q = K.potentialPerturbation p (q.1, q.2) from rfl, potentialPerturbation_eq, hq, rescaledPotentialTerm, e1, e2, Real.log_div q1.ne' ha.ne',
        Real.log_div q1.ne' hA', Real.log_div ha.ne' hA']
      · ring
      rw [widthOfDepth_eq_fullWidth_mul_exp hn p q.2 q2 (by linarith), widthOfDepth_eq_fullWidth_mul_exp hn p b hb h4, mul_one])
  have m1 : ‖((1 / a, 0 / K.gluing.depth) : ℝ × ℝ)‖ = a⁻¹ := by simp [abs_of_pos ha, ha.le]
  have m2 : ‖((0 / a, 1 / K.gluing.depth) : ℝ × ℝ)‖ = K.gluing.depth⁻¹ := by simp [abs_of_pos hL, hL.le]
  have B := abs_fderiv_fderiv_apply_le_of_norm_iteratedFDeriv_le _ _ d2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(T 1 0 0 0).1, div_eq_mul_inv C, ← m1]; exact (B _ 0).1
  · rw [(T 0 1 0 0).1, div_eq_mul_inv C, ← m2]; exact (B _ 0).1
  · rw [(T 1 0 0 1).2]
    refine (B _ _).2.trans (le_of_eq ?_)
    rw [m1, m2]; field_simp
  · rw [(T 0 1 0 1).2]
    refine (B _ _).2.trans ?_
    rw [m2, div_eq_mul_inv]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))

end MonopoleEquations.ProfileSecondDerivLowerBound

namespace MonopoleEquations.BubbleGluing
open ProfileSecondDerivLowerBound

theorem profileConvexity_of_profileJetBounds [Fact ProfileFunctionProperties] [Fact ProfileJetBounds] : ProfileConvexity := by
  obtain ⟨C, hC, h1⟩ := exists_second_fderiv_lower_bound_interpolatedPotential
  obtain ⟨C', h2⟩ := exists_fderiv_potentialPerturbation_bound
  refine ⟨1, one_pos, ?_⟩
  have : ∀ᶠ κ in 𝓝[>] (0 : ℝ), C * κ < 1 :=
    nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simp)))
  filter_upwards [this] with κ hκ
  refine ⟨C', fun K hn hK p a b hr => ?_⟩
  subst hK
  refine ⟨fun hc s t => by rw [one_mul]; exact h1 K hn hκ.le p a b hr hc s t, fun h => ⟨?_, h2 K hn p a b hr h⟩⟩
  have h3 := h1 K hn hκ.le p a b hr (Or.inr (Or.inl h)) 1 0
  obtain ⟨s1, -, s3⟩ := isSmoothNear_interpolatedPotential hn hr
  have e : (fun q : ℝ × ℝ => K.interpolatedPotential p q.1 q.2) = fun q => K.potentialPerturbation p q + selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ q.2 := by
    funext q; simp [BubblingData.potentialPerturbation]
  rw [e, second_fderiv_add_apply s1 (isSmoothNear_comp (F := selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹) (h := fun q : ℝ × ℝ => q.2) (x := (a, b)) s3
    (isSmoothNear_of_contDiff (by fun_prop) _)),
    second_fderiv_comp_linear_apply (ψ := fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun y => hasFDerivAt_snd) s3] at h3
  simpa using h3

instance instFactProfileConvexity [Fact ProfileFunctionProperties] [Fact ProfileJetBounds] : Fact ProfileConvexity := ⟨profileConvexity_of_profileJetBounds⟩

end MonopoleEquations.BubbleGluing
