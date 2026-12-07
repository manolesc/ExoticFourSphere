import MonopoleEquations.NeckMetricEstimates.SwapChartElementaryBounds
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ModelPotentialSwapChart
open MonopoleEquations.BubbleGluing

theorem selfInteractionTerm_zero (A t : ℝ) (hA : A ≠ 0) : selfInteractionTerm A t 0 = 0 := by
  simp [selfInteractionTerm, div_self hA]

theorem modelPotential_eq_logSincProfile (hP : ProfileFunctionProperties) {A M a : ℝ} (hA : 0 < A) (hM : A < M) (ha : 0 < a) (haM : a < M) :
    modelPotential A M (a - A) 0 = (logSincProfile (M⁻¹ * a) + logSincProfile (1 - M⁻¹ * a)) - (logSincProfile (M⁻¹ * A) + logSincProfile (1 - M⁻¹ * A)) := by
  have hM0 : 0 < M := by linarith
  have hG := hP.ownTerm_eq_sub_profile A M⁻¹ (a - A) hA (inv_pos.mpr hM0)
    (by rw [inv_mul_lt_iff₀ hM0]; linarith) (by linarith)
    (by rw [show A + (a - A) = a by ring, inv_mul_lt_iff₀ hM0]; linarith)
  simp only [modelPotential, hG, selfInteractionTerm_zero A M⁻¹ hA.ne', farInteractionTerm, show A + (a - A) = a by ring,
    show A + (a - A + 0) = a by ring]
  ring

theorem potentialPerturbation_eq_log_sin {K : BubblingData} (h : K.NumericalHypotheses) (hP : ProfileFunctionProperties) (p a : ℝ) (ha : 0 < a) (haM : a < K.widthOfDepth p 0)
    (hc : 2 * K.kappa * K.gluing.depth < a ∨ p ≤ 0) :
    K.potentialPerturbation p (a, 0) = -2 * Real.log (Real.sin (π * (a / K.widthOfDepth p 0)) / π) +
      2 * Real.log (Real.sin (π * (K.constants.lengthOffset / K.widthOfDepth p 0)) / π) := by
  obtain ⟨hA, hk, hL, -⟩ := bounds_of_numericalHypotheses h
  have hML := two_mul_lengthOffset_add_two_le_fullWidth h
  have hwidth := fullWidth_le_widthOfDepth_zero h p
  have hA0 : (0:ℝ) < K.constants.lengthOffset := by linarith
  have hM0 : 0 < K.widthOfDepth p 0 := by linarith
  have hUs : K.interpolatedPotential p a 0 = modelPotential K.constants.lengthOffset (K.widthOfDepth p 0) (a - K.constants.lengthOffset) 0 := by
    simp only [BubblingData.interpolatedPotential]
    rcases hc with hc | hc
    · have h1 : 1 ≤ a / (K.kappa * K.gluing.depth) - 1 := by
        have hkL : 0 < K.kappa * K.gluing.depth := by positivity
        rw [le_sub_iff_add_le, le_div_iff₀ hkL]; linarith
      have : smoothStep (a / (K.kappa * K.gluing.depth) - 1) = 1 := Real.smoothTransition.one_of_one_le h1
      rw [this]; ring
    · rw [widthOfDepth_of_nonpos K hc]; ring
  have hsum : ∀ y ∈ Ioo (0:ℝ) 1, logSincProfile y + logSincProfile (1 - y) = -2 * Real.log (Real.sin (π * y) / π) := hP.profile_add_profile_one_sub
  show K.interpolatedPotential p a 0 - selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ 0 = _
  rw [hUs, selfInteractionTerm_zero _ _ hA0.ne', sub_zero]
  rw [modelPotential_eq_logSincProfile hP hA0 (by linarith) ha haM, hsum, hsum, div_eq_inv_mul, div_eq_inv_mul]
  · ring
  · constructor
    · positivity
    · rw [inv_mul_lt_iff₀ hM0]; linarith
  · constructor
    · positivity
    · rw [inv_mul_lt_iff₀ hM0]; linarith

theorem contDiff_coord_apply (i : Fin 4) : ContDiff ℝ ∞ (fun w : RealFourSpace => w i) := (piLpProj ℝ i).contDiff

theorem isSmoothNear_logCosPotential {l ε : ℝ} {w : RealFourSpace} (hl : |l * w 0| < π / 2) (he : |ε * w 2| < π / 2) (hl0 : l ≠ 0)
    (hε0 : ε ≠ 0) : IsSmoothNear (TubeModelGeometry.logCosPotential l ε) w := by
  have hopen : IsOpen {w : RealFourSpace | |l * w 0| < π / 2 ∧ |ε * w 2| < π / 2} := by
    apply IsOpen.inter
    · exact isOpen_lt ((continuous_const.mul (contDiff_coord_apply 0).continuous).abs) continuous_const
    · exact isOpen_lt ((continuous_const.mul (contDiff_coord_apply 2).continuous).abs) continuous_const
  filter_upwards [hopen.mem_nhds ⟨hl, he⟩] with y ⟨h1, h2⟩
  have c1 : 0 < Real.cos (l * y 0) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [neg_abs_le (l * y 0)], by linarith [le_abs_self (l * y 0)]⟩
  have c2 : 0 < Real.cos (ε * y 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [neg_abs_le (ε * y 2)], by linarith [le_abs_self (ε * y 2)]⟩
  show ContDiffAt ℝ ∞ (fun w : RealFourSpace => 2 * Real.log (l / Real.cos (l * w 0)) +
    2 * Real.log (ε / Real.cos (ε * w 2))) y
  apply ContDiffAt.add
  · apply contDiffAt_const.mul
    apply ContDiffAt.log
    · apply contDiffAt_const.div
      · exact (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord_apply 0))).contDiffAt
      · exact c1.ne'
    · exact div_ne_zero hl0 c1.ne'
  · apply contDiffAt_const.mul
    apply ContDiffAt.log
    · apply contDiffAt_const.div
      · exact (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord_apply 2))).contDiffAt
      · exact c2.ne'
    · exact div_ne_zero hε0 c2.ne'

theorem two_mul_log_div_two_div_add_eq {l c co s s0 M : ℝ} (hl : 0 < l) (hc : 0 < c) (hs : 0 < s) (hs0 : 0 < s0) (hM : 0 < M) :
    2 * Real.log (l / 2 / c) + co + (-2 * Real.log (s / π) + 2 * Real.log (s0 / π)) =
      2 * Real.log (l / c) + 2 * Real.log (π / M / s) +
        (co + 2 * Real.log (M * s0 / π) - 2 * Real.log 2) := by
  have hp := Real.pi_pos
  rw [Real.log_div (by positivity) hc.ne', Real.log_div hl.ne' (by norm_num),
    Real.log_div hs.ne' hp.ne', Real.log_div hs0.ne' hp.ne', Real.log_div hl.ne' hc.ne',
    Real.log_div (by positivity) hs.ne', Real.log_div hp.ne' hM.ne',
    Real.log_div (by positivity) hp.ne', Real.log_mul hM.ne' hs0.ne']
  ring

theorem cos_pi_div_mul_half_sub_eq_sin (M a : ℝ) (hM : M ≠ 0) : Real.cos (π / M * (M / 2 - a)) = Real.sin (π * (a / M)) := by
  rw [show π / M * (M / 2 - a) = π / 2 - π * (a / M) by field_simp]
  exact Real.cos_pi_div_two_sub _

end MonopoleEquations.ModelPotentialSwapChart
