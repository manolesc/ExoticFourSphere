import MonopoleEquations.TimeFunctionCharts.RampedLogDistanceCutoffBounds
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TimeFunctionValues
open MonopoleEquations.BubbleGluing

theorem cutoffs_eq_one_of_lt_depth {a : DeformationData} {C₁ : ℝ} (n : NumericalBounds a C₁) (hG : GeometricProperties a) (hS : RadiusCutoffStripFormula a) (hR : CutoffFunctionProperties) {x : RealFourSpace}
    (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) (h : 2 / 5 * a.depth < a.constantData.baseData.depth (secondComplexCoordinate x)) :
    a.prongCutoff x = 1 ∧ a.terminalTimeFunction x = a.capRadius + 2 ∧ a.initialTimeFunction x = -9 / 2 ∧ ∀ s, a.geometricCutoff s (a.pathGeometricChart s x) = 1 := by
  obtain ⟨s1, s2, -, -, -⟩ := hS x hx
  have noIn : ∀ j k, ¬ a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x) := fun j k hi => by
    have := (s1 j k hi).1; linarith [n.depth_pos]
  obtain ⟨hN, hT⟩ := (s2 noIn).self_of_nhds
  have hB2 : 0 < a.depthThreshold := by unfold DeformationData.depthThreshold; linarith [n.one_le_lengthOffset, n.one_le_boundConstant]
  have hAb : 0 < a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x) := by linarith [n.one_le_lengthOffset, n.depth_pos]
  have hlog : a.constant * (a.capRadius + 7) + 1 ≤ Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold) :=
    le_log_div_of_mul_exp_le hB2 (by have := n.depthThreshold_mul_rampSaturationExp_le; unfold rampSaturationExp at this; linarith [n.one_le_lengthOffset])
  refine ⟨hT, ?_, initialTimeFunction_eq_of_le_rampedLogDistance hR a x (le_rampedLogDistance_of_le_log hR n.one_le_constant x (Or.inr (Or.inr hlog))), fun s => ?_⟩
  · exact ((hR.timeProfile_properties a n.one_le_constant n.capRadius_nonneg).2.2.2.2 (a.radius x)).2.2.2.2.1 (by linarith)
  · obtain ⟨-, -, hbe, -, -, -, -, -⟩ := hG.2.2.2.2.2.2.1 s x hx.1
    refine geometricCutoff_eq_one_of_seamCutoff_eq_zero ?_ ?_
    · have : smoothStep (Real.log a.depthThreshold + 2 - Real.log (a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s x))) = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        rw [hbe]
        rw [Real.log_div hAb.ne' hB2.ne'] at hlog
        nlinarith [n.one_le_constant, n.capRadius_nonneg]
      unfold DeformationData.seamCutoff; rw [this]; ring
    · have : smoothStep (Real.log (a.constantData.kappa * a.depth / (a.lengthOffset + a.constantData.baseDepth (a.pathGeometricChart s x))) + 3) = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        rw [hbe]
        have h1 : Real.log (a.constantData.kappa * a.depth / (a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x))) ≤ -3 := by
          rw [Real.log_le_iff_le_exp (div_pos (mul_pos n.kappa_pos n.depth_pos) hAb), Real.exp_neg]
          have h27 : (27 : ℝ)⁻¹ ≤ (Real.exp 3)⁻¹ := inv_anti₀ (Real.exp_pos 3) exp_three_le_twentySeven
          refine le_trans ?_ h27
          rw [div_le_iff₀ hAb]
          nlinarith [n.kappa_le, n.depth_pos, n.one_le_lengthOffset]
        linarith
      unfold DeformationData.dislocationCutoff; rw [this]; ring

theorem cutoff_bounds_and_timeFunction_eq_baseTime {a : DeformationData} {C₁ : ℝ} (n : NumericalBounds a C₁) (hG : GeometricProperties a) (hS : RadiusCutoffStripFormula a) (hR : CutoffFunctionProperties)
    (hSch : ScheduleProperties a) (hC : TubeModelGeometry.CutoffCoordinateBounds) (s : ℝ) {x : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) :
    0 ≤ a.cutoff s x ∧ a.cutoff s x ≤ 1 ∧ (-2 ≤ a.timeFunction s x → a.cutoff s x = 1) ∧
    (logConformalFactor a.constantData.constants a.constantData.gluing x < 2 * sixteenthRoot a.depth ∨ 2 / 5 * a.depth < a.constantData.baseData.depth (secondComplexCoordinate x) → a.timeFunction s x = a.baseTime s ∧ a.cutoff s x = 1) := by
  have hx0 : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := hx.1
  have hl0 : 0 < logConformalFactor a.constantData.constants a.constantData.gluing x := lt_trans (n.depth_rpow_pos (1 / 16)) hx0.2.2
  have h01 := mul_nonneg_and_le_one (prongCutoff_nonneg_and_le_one hC a x) (geometricCutoff_nonneg_and_le_one a s (a.pathGeometricChart s x))
  have hb : -2 ≤ a.initialTimeFunction x → a.prongCutoff x = 1 ∧ ∀ s, a.geometricCutoff s (a.pathGeometricChart s x) = 1 := fun h => by
    have h1 := le_mul_exp_of_log_div_le (n.depth_rpow_pos (1 / 4)) (by linarith [n.one_le_lengthOffset]) (log_div_le_of_rampedLogDistance_le hR n.one_le_constant x (rampedLogDistance_le_of_le_initialTimeFunction hR a x h))
    have h2 := cutoffs_eq_one_of_logConformalFactor_le n hG hS hR hx0 (le_trans h1 n.depth_rpow_quarter_mul_exp_le_kappa_mul)
    exact ⟨h2.1, h2.2.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hs⟩ := hSch
  obtain ⟨-, -, -, -, -, -, h6, -⟩ := hs s
  refine ⟨h01.1, h01.2, fun h => ?_, fun h => ?_⟩
  · unfold DeformationData.cutoff
    by_cases h56 : s ≤ 5 / 6
    · have : a.timeFunction s x = a.initialTimeFunction x := by unfold DeformationData.timeFunction; rw [h6 h56]; ring
      rw [this] at h
      rw [(hb h).1, (hb h).2 s]; norm_num
    · rw [not_le] at h56
      rw [geometricCutoff_eq_one_of_five_sixths_lt _ h56, mul_one]
      have hw : 0 ≤ staggeredStep 6 s ∧ staggeredStep 6 s ≤ 1 := smoothStep_nonneg_and_le_one _
      by_cases hbb : -2 ≤ a.initialTimeFunction x
      · exact (hb hbb).1
      · rw [not_le] at hbb
        have ht : -2 ≤ a.terminalTimeFunction x := by
          by_contra hc
          rw [not_le] at hc
          unfold DeformationData.timeFunction at h
          have hm : max (a.initialTimeFunction x) (a.terminalTimeFunction x) < -2 := max_lt hbb hc
          have g1 := mul_le_mul_of_nonneg_left (le_max_left (a.initialTimeFunction x) (a.terminalTimeFunction x)) (sub_nonneg.2 hw.2)
          have g2 := mul_le_mul_of_nonneg_left (le_max_right (a.initialTimeFunction x) (a.terminalTimeFunction x)) hw.1
          linarith
        have hr := ((hR.timeProfile_properties a n.one_le_constant n.capRadius_nonneg).2.2.2.2 (a.radius x)).2.2.2.2.2 ht
        exact (hS x hx0).2.2.1 (by linarith [n.constant_add_le_radiusOffset, n.one_le_constant])
  · have key : a.prongCutoff x = 1 ∧ a.terminalTimeFunction x = a.capRadius + 2 ∧ a.initialTimeFunction x = -9 / 2 ∧ ∀ s, a.geometricCutoff s (a.pathGeometricChart s x) = 1 := by
      rcases h with h | h
      · have h' : logConformalFactor a.constantData.constants a.constantData.gluing x < 2 * a.depth ^ (1 / 16 : ℝ) := h
        have h2 := cutoffs_eq_one_of_logConformalFactor_le n hG hS hR hx0 (le_trans (by linarith) n.lengthOffset_add_le_kappa_mul_depth_rpow_half)
        refine ⟨h2.1, h2.2.1, initialTimeFunction_eq_of_le_rampedLogDistance hR a x (le_rampedLogDistance_of_le_log hR n.one_le_constant x (Or.inr (Or.inl ?_))), h2.2.2⟩
        refine le_log_div_of_mul_exp_le (by linarith [n.one_le_lengthOffset]) ?_
        have h3 := n.lengthOffset_add_mul_rampSaturationExp_le
        have h4 : (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) * rampSaturationExp a ≤ (a.lengthOffset + 2 * a.depth ^ (1 / 16 : ℝ)) * rampSaturationExp a :=
          mul_le_mul_of_nonneg_right (by linarith) (le_trans zero_le_one n.one_le_rampSaturationExp)
        unfold rampSaturationExp at h3 h4
        linarith
      · exact cutoffs_eq_one_of_lt_depth n hG hS hR hx0 h
    obtain ⟨k1, k2, k3, k4⟩ := key
    refine ⟨?_, ?_⟩
    · unfold DeformationData.timeFunction DeformationData.baseTime; rw [k2, k3]
    · unfold DeformationData.cutoff; rw [k1, k4 s]; norm_num

theorem mem_truncatedSlab_of_mem_prongChartDomain {y : RealFourSpace} (hy : y ∈ prongChartDomain) : y ∈ truncatedSlab 11 :=
  ⟨lt_trans hy.1 (by norm_num), hy.2.1, lt_trans hy.2.2 (by norm_num)⟩

theorem timeFunction_collarChart_and_cutoff_eq_outerCutoff {a : DeformationData} {C₁ : ℝ} (n : NumericalBounds a C₁) (ok : a.IsAdmissible C₁) (hS : RadiusCutoffStripFormula a) (hT : CollarTubeProperties a) (hR : CutoffFunctionProperties)
    (hSch : ScheduleProperties a) (s : ℝ) {y : RealFourSpace} (hy : y ∈ prongChartDomain) (h3 : 3 < evenCoordsNorm y) :
    a.timeFunction s (a.collar.collarChart y) = -9 / 2 ∧ a.cutoff s (a.collar.collarChart y) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y) := by
  have hU : a.collar.collarChart y ∈ a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).2.2.2.2.1 y hy h3
  obtain ⟨-, hh, hIn, hnn, -, -, -⟩ := (hT 1).1 y (mem_truncatedSlab_of_mem_prongChartDomain hy)
  obtain ⟨-, -, -, -, -, hlam, hζG⟩ := (hT s).1 y (mem_truncatedSlab_of_mem_prongChartDomain hy)
  obtain ⟨-, -, -, -, -, -, -, -, -, hs⟩ := hSch
  obtain ⟨-, -, -, -, h46, h56, -, -⟩ := hs 1
  rw [(h46 (by norm_num)).1] at hh
  rw [(h56 (by norm_num)).1] at hIn hnn
  obtain ⟨-, -, -, hrE, hζT, -, -⟩ := (hS _ hU.1).1 0 0 hIn
  have hnh : a.stripHeightPoint 0 0 (a.collar.collarChart y) = TubeModelGeometry.evenCoordsToComplex y := by
    unfold DeformationData.stripHeightPoint; rw [hnn, hh]; rfl
  rw [hnh] at hrE hζT
  have hr20 : ‖TubeModelGeometry.evenCoordsToComplex y‖ < 20 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (TubeModelGeometry.evenCoordsToComplex y)
    have h2 : |(TubeModelGeometry.evenCoordsToComplex y).re| < 10 := hy.1
    have h3 : |(TubeModelGeometry.evenCoordsToComplex y).im| < 10 := by
      rw [abs_lt]
      refine ⟨?_, hy.2.2⟩
      have := hy.2.1
      unfold TubeModelGeometry.invTubeRadius at this
      have e : (TubeModelGeometry.evenCoordsToComplex y).im = y 2 := rfl
      rw [e]; linarith
    linarith
  have ht : a.terminalTimeFunction (a.collar.collarChart y) = -9 / 2 :=
    ((hR.timeProfile_properties a n.one_le_constant n.capRadius_nonneg).2.2.2.2 (a.radius (a.collar.collarChart y))).2.2.2.1 (by rw [hrE]; linarith [n.constant_add_le_radiusOffset])
  have hb : a.initialTimeFunction (a.collar.collarChart y) = -9 / 2 := by
    refine initialTimeFunction_eq_of_le_rampedLogDistance hR a _ (le_rampedLogDistance_of_le_log hR n.one_le_constant _ (Or.inl (le_log_div_of_mul_exp_le (n.depth_rpow_pos (1 / 4)) ?_)))
    have := n.depth_rpow_quarter_mul_rampSaturationExp_le
    unfold rampSaturationExp at this
    linarith [n.one_le_lengthOffset]
  refine ⟨?_, ?_⟩
  · unfold DeformationData.timeFunction; rw [ht, hb]; ring
  · unfold DeformationData.cutoff; rw [hζT, hζG, mul_one]

end MonopoleEquations.TimeFunctionValues
