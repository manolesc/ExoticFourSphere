import MonopoleEquations.TimeFunctionCharts.TimeFunctionNumericalBounds
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TimeFunctionValues
open MonopoleEquations.BubbleGluing

theorem initialTimeFunction_eq_of_le_rampedLogDistance (hR : CutoffFunctionProperties) (a : DeformationData) (x : RealFourSpace) (h : a.capRadius + 7 ≤ a.rampedLogDistance x) : a.initialTimeFunction x = -9 / 2 := by
  have := ((hR.cap_properties a.capRadius).2.2 (a.rampedLogDistance x)).2.1 h
  unfold DeformationData.initialTimeFunction; rw [this]; ring

theorem rampedLogDistance_le_of_le_initialTimeFunction (hR : CutoffFunctionProperties) (a : DeformationData) (x : RealFourSpace) (h : -2 ≤ a.initialTimeFunction x) : a.rampedLogDistance x ≤ a.capRadius + 4 := by
  by_contra hc
  rw [not_le] at hc
  have hm := (hR.cap_properties a.capRadius).2.1
  have h1 : softCap a.capRadius (min (a.rampedLogDistance x) (a.capRadius + 6)) = min (a.rampedLogDistance x) (a.capRadius + 6) :=
    ((hR.cap_properties a.capRadius).2.2 _).1 (min_le_right _ _)
  have h2 := hm (min_le_left (a.rampedLogDistance x) (a.capRadius + 6))
  have h3 : a.capRadius + 4 < min (a.rampedLogDistance x) (a.capRadius + 6) := lt_min hc (by linarith)
  unfold DeformationData.initialTimeFunction at h
  linarith

theorem le_mul_exp_of_log_div_le {y c M : ℝ} (hc : 0 < c) (hy : 0 < y) (h : Real.log (y / c) ≤ M) :
    y ≤ c * Real.exp M := by
  have := (Real.log_le_iff_le_exp (div_pos hy hc)).1 h
  rw [div_le_iff₀ hc] at this
  linarith

theorem le_log_div_of_mul_exp_le {y c M : ℝ} (hc : 0 < c) (h : c * Real.exp M ≤ y) : M ≤ Real.log (y / c) := by
  have hy : 0 < y := lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) h
  rw [Real.le_log_iff_exp_le (div_pos hy hc), le_div_iff₀ hc]
  linarith

theorem log_div_le_of_rampedLogDistance_le (hR : CutoffFunctionProperties) {a : DeformationData} (hC : 1 ≤ a.constant) (x : RealFourSpace) (h : a.rampedLogDistance x ≤ a.capRadius + 4) :
    Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)) ≤ a.constant * (a.capRadius + 4) + 1 / 2 := by
  unfold DeformationData.rampedLogDistance at h
  rw [div_le_iff₀ (by linarith)] at h
  have h1 := (hR.ramp_values (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)))).2.2.2.2.1
  have h2 := (hR.ramp_values (Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x)))).2.2.2.1
  have h3 := (hR.ramp_values (Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold))).2.2.2.1
  linarith

theorem le_rampedLogDistance_of_le_log (hR : CutoffFunctionProperties) {a : DeformationData} (hC : 1 ≤ a.constant) (x : RealFourSpace)
    (h : a.constant * (a.capRadius + 7) + 1 ≤ Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)) ∨
      a.constant * (a.capRadius + 7) + 1 ≤ Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x)) ∨
      a.constant * (a.capRadius + 7) + 1 ≤ Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold)) : a.capRadius + 7 ≤ a.rampedLogDistance x := by
  unfold DeformationData.rampedLogDistance
  rw [le_div_iff₀ (by linarith)]
  have h1 := (hR.ramp_values (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)))).2.2.2
  have h2 := (hR.ramp_values (Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x)))).2.2.2
  have h3 := (hR.ramp_values (Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold))).2.2.2
  rcases h with h | h | h <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1, h3.1, h3.2.1]

theorem rampedLogDistance_eq_zero_of_log_nonpos (hR : CutoffFunctionProperties) {a : DeformationData} (x : RealFourSpace)
    (h1 : Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)) ≤ 0)
    (h2 : Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x)) ≤ 0)
    (h3 : Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold) ≤ 0) : a.rampedLogDistance x = 0 := by
  unfold DeformationData.rampedLogDistance
  rw [(hR.ramp_values _).1 h1, (hR.ramp_values _).1 h2, (hR.ramp_values _).1 h3]; simp

theorem mul_nonneg_and_le_one {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) : 0 ≤ u * v ∧ u * v ≤ 1 :=
  ⟨mul_nonneg hu.1 hv.1, mul_le_one₀ hu.2 hv.1 hv.2⟩

theorem smoothStep_nonneg_and_le_one (t : ℝ) : 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

theorem one_sub_nonneg_and_le_one {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : 0 ≤ 1 - u ∧ 1 - u ≤ 1 :=
  ⟨by linarith [hu.2], by linarith [hu.1]⟩

theorem geometricCutoff_nonneg_and_le_one (a : DeformationData) (s : ℝ) (x : RealFourSpace) : 0 ≤ a.geometricCutoff s x ∧ a.geometricCutoff s x ≤ 1 := by
  have hS : 0 ≤ a.seamCutoff x ∧ a.seamCutoff x ≤ 1 := mul_nonneg_and_le_one (mul_nonneg_and_le_one (smoothStep_nonneg_and_le_one _) (smoothStep_nonneg_and_le_one _)) (smoothStep_nonneg_and_le_one _)
  have hK : 0 ≤ a.dislocationCutoff (DeformationData.widthParameter s) x ∧ a.dislocationCutoff (DeformationData.widthParameter s) x ≤ 1 :=
    mul_nonneg_and_le_one (mul_nonneg_and_le_one (mul_nonneg_and_le_one (smoothStep_nonneg_and_le_one _) (smoothStep_nonneg_and_le_one _)) (smoothStep_nonneg_and_le_one _)) (smoothStep_nonneg_and_le_one _)
  unfold DeformationData.geometricCutoff
  refine mul_nonneg_and_le_one ?_ ?_
  · split_ifs
    · exact one_sub_nonneg_and_le_one hS
    · exact ⟨zero_le_one, le_rfl⟩
  · split_ifs
    · exact one_sub_nonneg_and_le_one hK
    · exact ⟨zero_le_one, le_rfl⟩

theorem prongCutoff_nonneg_and_le_one (hC : TubeModelGeometry.CutoffCoordinateBounds) (a : DeformationData) (x : RealFourSpace) : 0 ≤ a.prongCutoff x ∧ a.prongCutoff x ≤ 1 := by
  unfold DeformationData.prongCutoff
  split_ifs with h
  · exact ⟨(hC.2.1 _).2.2.2.2.1, (hC.2.1 _).2.2.2.2.2.1⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem geometricCutoff_eq_one_of_seamCutoff_eq_zero {a : DeformationData} {s : ℝ} {x : RealFourSpace} (h1 : a.seamCutoff x = 0) (h2 : a.dislocationCutoff (DeformationData.widthParameter s) x = 0) :
    a.geometricCutoff s x = 1 := by
  unfold DeformationData.geometricCutoff; rw [h1, h2]; simp

theorem geometricCutoff_eq_one_of_five_sixths_lt {a : DeformationData} {s : ℝ} (x : RealFourSpace) (h : 5 / 6 < s) : a.geometricCutoff s x = 1 := by
  unfold DeformationData.geometricCutoff
  rw [if_neg (by linarith), if_neg (by linarith)]; norm_num

theorem cutoffs_eq_one_of_logConformalFactor_le {a : DeformationData} {C₁ : ℝ} (n : NumericalBounds a C₁) (hG : GeometricProperties a) (hS : RadiusCutoffStripFormula a) (hR : CutoffFunctionProperties) {x : RealFourSpace}
    (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) (h : a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.constantData.kappa * a.depth ^ (1 / 2 : ℝ)) :
    a.prongCutoff x = 1 ∧ a.terminalTimeFunction x = a.capRadius + 2 ∧ ∀ s, a.geometricCutoff s (a.pathGeometricChart s x) = 1 := by
  obtain ⟨-, -, s3, s4, -⟩ := hS x hx
  have hl0 : 0 < logConformalFactor a.constantData.constants a.constantData.gluing x := lt_trans (n.depth_rpow_pos (1 / 16)) hx.2.2
  have hk := n.kappa_mul_depth_rpow_le (1 / 2)
  have hh := n.depth_rpow_half_le
  have hp := n.depth_rpow_pos (1 / 2)
  have hN : a.defaultRadius ≤ a.radius x := s4 (by linarith [n.one_le_lengthOffset])
  refine ⟨s3 (by linarith [n.twelve_le_defaultRadius]), ?_, fun s => ?_⟩
  · exact ((hR.timeProfile_properties a n.one_le_constant n.capRadius_nonneg).2.2.2.2 (a.radius x)).2.2.2.2.1 (by linarith)
  · obtain ⟨-, -, -, -, hMM, -, -, hah⟩ := hG.2.2.2.2.2.2.1 s x hx.1
    have hah' := hah (by linarith [n.one_le_lengthOffset, n.depth_pos])
    refine geometricCutoff_eq_one_of_seamCutoff_eq_zero ?_ ?_
    · have : smoothStep (Real.log (BubblingData.height (a.pathGeometricChart s x)) - 3 * Real.log a.depth + 2) = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        rw [hah']
        have h0 : 0 < a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x := by linarith [n.one_le_lengthOffset]
        have e3 := exp_three_le_twentySeven
        have e2 : Real.exp 2 ≤ 27 := le_trans (Real.exp_le_exp.2 (by norm_num)) e3
        have hL3 : a.depth ≤ a.depth ^ 3 := le_self_pow₀ n.one_le_depth (by norm_num)
        have h1 : (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) * Real.exp 2 ≤ a.depth ^ 3 := by
          nlinarith [Real.exp_pos 2, n.depth_pos]
        have h2 := Real.log_le_log (mul_pos h0 (Real.exp_pos 2)) h1
        rw [Real.log_mul h0.ne' (Real.exp_pos 2).ne', Real.log_exp, Real.log_pow] at h2
        push_cast at h2
        linarith
      unfold DeformationData.seamCutoff; rw [this]; ring
    · have : smoothStep (4 * (BubblingData.height (a.pathGeometricChart s x) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x)) / a.constantData.kappa - 2) = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        rw [hah']
        have hM0 : 0 < a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by linarith [n.depth_pos]
        have h1 : (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) ≤ a.constantData.kappa / 2 := by
          rw [div_le_iff₀ hM0]
          nlinarith [n.kappa_pos]
        have h2 : 4 * ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x)) / a.constantData.kappa ≤ 2 := by
          rw [div_le_iff₀ n.kappa_pos]; linarith
        linarith
      unfold DeformationData.dislocationCutoff; rw [this]; ring

end MonopoleEquations.TimeFunctionValues
