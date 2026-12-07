import MonopoleEquations.CollarDepthCharts.DeformationScheduleBounds
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DeformationSchedule
open MonopoleEquations.BubbleGluing

variable (a : DeformationData)

lemma two_mul_depth_le_widthOfDepth (hL : 1 ≤ a.depth) (hA : 0 ≤ a.lengthOffset) (p : ℝ) : 2 * a.depth ≤ a.constantData.widthOfDepth p 0 := by
  unfold DeformationData.depth DeformationData.lengthOffset at *
  unfold BubblingData.widthOfDepth BubblingData.fullWidth BubblingData.widthExponent
  have h1 : 1 ≤ Real.exp (3 * Real.log a.constantData.gluing.depth * smoothStep p *
      smoothStep (Real.log (a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + 0)) / (Real.log a.constantData.gluing.depth / 2))) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL))
      (smoothStep_nonneg _)) (smoothStep_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * a.constantData.gluing.depth + 2 * a.constantData.constants.lengthOffset by linarith)
  linarith

lemma widthOfDepth_one_zero (hL : 1 < a.depth) (hA : 0 < a.lengthOffset) (hk : a.lengthOffset ≤ a.constantData.kappa * √a.depth) :
    a.constantData.widthOfDepth 1 0 = (2 * a.depth + 2 * a.lengthOffset) * a.depth ^ 3 := by
  unfold DeformationData.depth DeformationData.lengthOffset at *
  unfold BubblingData.widthOfDepth BubblingData.fullWidth BubblingData.widthExponent
  have hL0 : 0 < a.constantData.gluing.depth := by linarith
  have hlog : 0 < Real.log a.constantData.gluing.depth := Real.log_pos hL
  have hs : smoothStep (Real.log (a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + 0)) / (Real.log a.constantData.gluing.depth / 2)) = 1 := by
    apply smoothStep_eq_one_of_one_le
    rw [le_div_iff₀ (by linarith), one_mul, add_zero, ← Real.log_sqrt hL0.le]
    apply Real.log_le_log (Real.sqrt_pos.2 hL0)
    rw [le_div_iff₀ hA]
    have h2 := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg a.constantData.gluing.depth)
    calc √a.constantData.gluing.depth * a.constantData.constants.lengthOffset ≤ √a.constantData.gluing.depth * (a.constantData.kappa * √a.constantData.gluing.depth) := h2
      _ = a.constantData.kappa * (√a.constantData.gluing.depth * √a.constantData.gluing.depth) := by ring
      _ = a.constantData.kappa * a.constantData.gluing.depth := by rw [Real.mul_self_sqrt hL0.le]
  rw [hs, smoothStep_eq_one_of_one_le le_rfl, mul_one, mul_one,
    show (3 : ℝ) * Real.log a.constantData.gluing.depth = Real.log (a.constantData.gluing.depth ^ 3) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

theorem scheduleProperties_of_isAdmissible {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hL : 2 ≤ a.depth) (hk : a.lengthOffset ≤ a.constantData.kappa * √a.depth) : ScheduleProperties a := by
  have hL1 : 1 < a.depth := by linarith
  have hL0 : 0 < a.depth := by linarith
  obtain ⟨-, -, -, -, -, -, -, hA, hκ, -⟩ := ok.constant_bounds
  have hd : 1 ≤ a.deformationTime := ok.baseGeometry.threshold_margin_bounds.1
  have hσ : a.intermediateDeformationTime ∈ Icc a.deformationTime (a.deformationTime + 1) := ok.mem_Icc_and_periodScale_eq_inv.1
  have hσL : a.constantData.baseData.periodScale a.intermediateDeformationTime = a.depth⁻¹ := ok.mem_Icc_and_periodScale_eq_inv.2
  have hanti : AntitoneOn a.constantData.baseData.periodScale (Ici a.deformationTime) := ok.baseGeometry.antitoneOn_length.1
  have hend : a.constantData.baseData.periodScale (a.deformationTime + 1) = (a.depth ^ 3)⁻¹ := ok.baseGeometry.antitoneOn_length.2.2
  have hMge := two_mul_depth_le_widthOfDepth a hL1.le (by linarith)
  have hMpos : ∀ p, 0 < a.constantData.widthOfDepth p 0 := fun p => by linarith [hMge p]
  have hP := Real.rpow_pos_of_pos hL0 (1 / 5 : ℝ)
  have hpow := two_mul_depth_rpow_le_depth_rpow a hL
  refine ⟨contDiff_widthParameter, contDiff_foldValue a, ok.baseGeometry.contDiffOn_depth_contDiff_length_coeff.2.1.comp (contDiff_foldValue a), ?_,
    ok.geometricChartProperties.contDiff_and_abs_le_const.1.comp (contDiff_widthParameter.prodMk (contDiff_foldValue a)), contDiff_baseTime a, contDiff_schedule_uncurry a hL1, contDiff_widthExponent_comp_widthParameter a, deformationSchedule_zero a, fun s => ?_⟩
  · exact contDiff_const.div ((contDiff_widthOfDepth_zero a).comp contDiff_widthParameter) (fun s => (hMpos _).ne')
  have hsf := foldValue_mem_Icc a hσ s
  have hl : a.periodScale s = a.constantData.baseData.periodScale (a.foldValue s) := rfl
  have hd1 : a.deformationTime + 1 ∈ Ici a.deformationTime := by simp
  have hσi : a.intermediateDeformationTime ∈ Ici a.deformationTime := hσ.1
  refine ⟨?_, hsf, fun t => ⟨schedule_mem_Icc a (by linarith) hσ s t, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 ≤ 3 * Real.log a.constantData.gluing.depth * smoothStep (DeformationData.widthParameter s)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL1.le)) (smoothStep_nonneg _)
  · intro h1 h2
    have hle : |t| ≤ a.depth ^ 3 := by
      rw [abs_of_pos h2]
      refine h1.trans ?_
      have := Real.rpow_le_rpow_of_exponent_le hL1.le (show (1 / 5 : ℝ) ≤ 3 by norm_num)
      rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    unfold DeformationData.schedule; rw [lowerScaleCutoff_eq_zero_of_le a hL0 h1, upperScaleCutoff_eq_zero a hL1.le hle]; ring
  · intro h
    rcases h with h | ⟨hs, h⟩
    · unfold DeformationData.schedule DeformationData.foldValue
      rw [lowerScaleCutoff_eq_one_of_le a hL0 (hpow.trans h), upperScaleCutoff_eq_one_of_le a hL1 h]; ring
    · unfold DeformationData.schedule DeformationData.foldValue
      rw [lowerScaleCutoff_eq_one_of_le a hL0 h, staggeredStep_eq_one_of_le (by linarith)]; ring
  · intro h; unfold DeformationData.schedule; rw [lowerScaleCutoff_eq_one_of_le a hL0 h]; ring
  · intro h1 h2
    have hle : |t| ≤ a.depth ^ 3 := by
      rw [abs_of_pos (by linarith)]; exact h2
    unfold DeformationData.schedule; rw [lowerScaleCutoff_eq_one_of_le a hL0 h1, upperScaleCutoff_eq_zero a hL1.le hle]; ring
  · intro h
    unfold DeformationData.schedule DeformationData.deformationSchedule
    rw [staggeredStep_eq_zero_of_le (i := 2) (s := s) (by linarith), staggeredStep_eq_zero_of_le (i := 5) (s := s) (by linarith)]
    have e1 : 0 ≤ 1 - staggeredStep 1 s := by linarith [staggeredStep_le_one 1 s]
    have p1 := mul_le_of_le_one_right (mul_nonneg (by linarith : (0:ℝ) ≤ a.deformationTime) (staggeredStep_nonneg 1 s)) (smoothStep_le_one (t / a.depth ^ (1 / 5 : ℝ) - 1))
    have p2 := mul_le_of_le_one_right (mul_nonneg (by linarith : (0:ℝ) ≤ a.deformationTime) e1) (smoothStep_le_one (2 * Real.log (t / a.depth ^ 3) / Real.log a.depth))
    unfold DeformationData.lowerScaleCutoff DeformationData.upperScaleCutoff
    nlinarith
  · intro h
    have hp : DeformationData.widthParameter s = 1 := by unfold DeformationData.widthParameter; rw [staggeredStep_eq_zero_of_le (by linarith), staggeredStep_eq_zero_of_le (by linarith)]; ring
    refine ⟨hp, ?_⟩
    unfold DeformationData.angularPeriod; rw [hp, widthOfDepth_one_zero a hL1 (by linarith) hk]
    have h3 : 0 < a.depth ^ 3 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_le_mul_of_nonneg_right Real.pi_le_four (show 0 ≤ a.depth ^ 4 by positivity)
    have h5 : 0 ≤ a.lengthOffset * a.depth ^ 3 := by positivity
    have e : a.depth ^ 4 = a.depth * a.depth ^ 3 := by ring
    nlinarith
  · intro h
    have hp : DeformationData.widthParameter s = -1 := by unfold DeformationData.widthParameter; rw [staggeredStep_eq_one_of_le (by linarith), staggeredStep_eq_one_of_le (by linarith)]; ring
    refine ⟨hp, ?_⟩
    show 3 * Real.log a.constantData.gluing.depth * smoothStep (DeformationData.widthParameter s) = 0
    rw [hp, smoothStep_eq_zero_of_nonpos (by norm_num), mul_zero]
  · intro h
    have e : a.foldValue s = a.deformationTime + 1 := by rw [foldValue_eq, staggeredStep_eq_one_of_le (by linarith), staggeredStep_eq_one_of_le (by linarith)]; ring
    exact ⟨e, by rw [hl, e, hend]⟩
  · intro h; exact staggeredStep_eq_zero_of_le (by linarith)
  · intro h
    have e : a.foldValue s ≤ a.intermediateDeformationTime := by
      rw [foldValue_eq, staggeredStep_eq_zero_of_le (i := 5) (s := s) (by linarith)]
      have := mul_le_of_le_one_right (sub_nonneg.2 hσ.1) (staggeredStep_le_one 2 s)
      linarith
    rw [hl, ← hσL]; exact hanti hsf.1 hσi e
  · intro h
    have e : a.intermediateDeformationTime ≤ a.foldValue s := by
      rw [foldValue_eq, staggeredStep_eq_one_of_le (by linarith)]
      have := mul_nonneg (show 0 ≤ a.deformationTime + 1 - a.intermediateDeformationTime by linarith [hσ.2]) (staggeredStep_nonneg 5 s)
      linarith
    rw [hl, ← hσL]; exact hanti hσi hsf.1 e
  · rw [hl, ← hend]; exact hanti hsf.1 hd1 hsf.2
  · exact (ok.baseGeometry.length_bounds_and_period (a.foldValue s) hsf.1).2.1
  · exact div_pos Real.pi_pos (hMpos _)
  · unfold DeformationData.angularPeriod
    rw [div_le_div_iff₀ (hMpos _) hL0]
    have h4 := mul_le_mul_of_nonneg_right Real.pi_le_four hL0.le
    linarith [hMge (DeformationData.widthParameter s)]
  · exact ok.geometricChartProperties.contDiff_and_abs_le_const.2 (DeformationData.widthParameter s) (a.foldValue s) hsf.1

end MonopoleEquations.DeformationSchedule

namespace MonopoleEquations.BubbleGluing

theorem schedulePropertiesHold : SchedulePropertiesHold := by
  intro c κ CB Ks C C₁
  refine ⟨1, le_rfl, fun R C₀ η θ => Filter.Eventually.of_forall fun R₁ => ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 ((c.lengthOffset / κ) ^ 2))] with L hL a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  obtain ⟨-, -, -, -, -, -, -, hA, hκ, -⟩ := ok.constant_bounds
  apply MonopoleEquations.DeformationSchedule.scheduleProperties_of_isAdmissible a ok
  · rw [e11]; exact le_trans (le_max_left _ _) hL
  · show a.constantData.constants.lengthOffset ≤ a.constantData.kappa * √a.depth
    have hA' : 1 ≤ a.constantData.constants.lengthOffset := hA
    rw [e1] at hA'
    rw [e2] at hκ
    rw [e1, e2, e11]
    have h1 : c.lengthOffset / κ ≤ √L := by
      rw [← Real.sqrt_sq (div_nonneg (by linarith) hκ.le)]
      exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hL)
    calc c.lengthOffset = κ * (c.lengthOffset / κ) := by field_simp
      _ ≤ κ * √L := mul_le_mul_of_nonneg_left h1 hκ.le

instance instFactSchedulePropertiesHold : Fact SchedulePropertiesHold := ⟨schedulePropertiesHold⟩

end MonopoleEquations.BubbleGluing
