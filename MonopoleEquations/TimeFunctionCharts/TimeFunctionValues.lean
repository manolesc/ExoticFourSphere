import MonopoleEquations.TimeFunctionCharts.TimeFunctionOnCollarChart
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TimeFunctionValues
open MonopoleEquations.BubbleGluing

theorem exists_mem_timeFunction_nonneg {a : DeformationData} {C₁ : ℝ} (n : NumericalBounds a C₁) (ok : a.IsAdmissible C₁) (hG : GeometricProperties a) (hS : RadiusCutoffStripFormula a)
    (hT : CollarTubeProperties a) (hR : CutoffFunctionProperties) (hH : CollarHeightSpec) (s : ℝ) : ∃ x ∈ a.domainAwayFromTube, 0 ≤ a.timeFunction s x := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = a.collar.collarMap (0, 0) := ⟨_, rfl⟩
  have h0E : (0 : RealFourSpace) ∈ truncatedSlab 11 := ⟨by simp, by simp [TubeModelGeometry.invTubeRadius], by simp⟩
  have hzB : z ∈ a.constantData.gluing.cuspComplement := by
    have h := ((ok.relative_estimate.2.2 a.collar ok.isAdaptedExtendedCollar).1 0 h0E).1
    have e : secondComplexCoordinate (a.collar.collarChart 0) = z := by
      rw [hz]; simp [secondComplexCoordinate, ExtendedCollar.collarChart, realFourSpaceToComplexPair, complexPairToRealFourSpace]
    rw [← e]; exact h
  have hbe : a.constantData.baseData.depth z = 0 := by rw [hz]; exact (ok.isAdaptedExtendedCollar.2 0 0 (by norm_num)).2
  obtain ⟨x, hxd⟩ : ∃ x : RealFourSpace, x = complexPairToRealFourSpace (((piecewiseDepth a.constantData.constants a.constantData.gluing z - (a.depth ^ (1 / 5 : ℝ) - a.lengthOffset) : ℝ) : ℂ), z) :=
    ⟨_, rfl⟩
  have hzx : secondComplexCoordinate x = z := by rw [hxd]; simp [secondComplexCoordinate, realFourSpaceToComplexPair, complexPairToRealFourSpace]
  have hx0 : x 0 = piecewiseDepth a.constantData.constants a.constantData.gluing z - (a.depth ^ (1 / 5 : ℝ) - a.lengthOffset) := by rw [hxd]; simp [complexPairToRealFourSpace]
  have hlam : logConformalFactor a.constantData.constants a.constantData.gluing x = a.depth ^ (1 / 5 : ℝ) - a.lengthOffset := by unfold logConformalFactor; rw [hzx, hx0]; ring
  have hAl : a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x = a.depth ^ (1 / 5 : ℝ) := by rw [hlam]; ring
  have hDD : -C₁ ≤ piecewiseDepth a.constantData.constants a.constantData.gluing z + a.constantData.baseData.depth z / 2 - a.depth := (ok.lowest_order_estimate.2.2.2 z hzB).2.2.2.1
  have hP1 := n.one_le_depth_rpow (1 / 5) (by norm_num)
  have h5c := n.mul_depth_rpow_fifth_le
  have hC1P : C₁ ≤ C₁ * a.depth ^ (1 / 5 : ℝ) := le_mul_of_one_le_right (by linarith [n.one_le_extraConstant]) hP1
  have hHH : |collarHeight a.constantData.constants a.depth (TubeModelGeometry.invTubeRadius * (1 / 2))| < a.depth / 1000 :=
    ((hH a.constantData.constants a.depth n.one_le_lengthOffset n.thousand_mul_lengthOffset_le_depth).2.1 (1 / 2)).2.2.1 (by rw [abs_lt]; constructor <;> norm_num)
  have er : TubeModelGeometry.invTubeRadius * (1 / 2) = TubeModelGeometry.invTubeRadius / 2 := by ring
  rw [er] at hHH
  have hxU0 : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := by
    refine ⟨by rw [hzx]; exact hzB, ?_, ?_⟩
    · have h1 := (abs_lt.1 hHH).2
      have h2 : -collarHeight a.constantData.constants a.depth (TubeModelGeometry.invTubeRadius / 2) < x 0 := by
        have h3 := (abs_lt.1 hHH).1
        rw [hx0]; rw [hbe] at hDD
        nlinarith [n.depth_pos, n.one_le_lengthOffset]
      exact h2
    · have : a.depth ^ (1 / 16 : ℝ) < logConformalFactor a.constantData.constants a.constantData.gluing x := by rw [hlam]; linarith [n.lengthOffset_add_lt_depth_rpow_fifth]
      exact this
  have hxU : x ∈ a.domainAwayFromTube := by
    refine ⟨hxU0, fun y hy hrel => ?_⟩
    exfalso
    obtain ⟨y', hy', hdk, -, -⟩ := (hT s).2.2.2 x hxU0 y hy hrel
    have hZ := ((ok.relative_estimate.2.2 a.collar ok.isAdaptedExtendedCollar).1 y' (mem_truncatedSlab_of_mem_prongChartDomain hy')).1
    have h1 := (hG.2.2.2.2.2.1 _ hZ x hdk).2.1
    obtain ⟨-, -, -, -, -, h2, -⟩ := (hT s).1 y' (mem_truncatedSlab_of_mem_prongChartDomain hy')
    rw [← h1, hlam] at h2
    nlinarith [n.depth_pos, n.one_le_lengthOffset]
  refine ⟨x, hxU, ?_⟩
  have hsh := cutoffs_eq_one_of_logConformalFactor_le n hG hS hR hxU0 (by rw [hAl]; exact n.depth_rpow_fifth_le_kappa_mul_rpow_half)
  have hD : a.rampedLogDistance x = 0 := by
    refine rampedLogDistance_eq_zero_of_log_nonpos hR x ?_ ?_ ?_
    · rw [hAl]
      exact Real.log_nonpos (div_pos (n.depth_rpow_pos _) (n.depth_rpow_pos _)).le
        ((div_le_one (n.depth_rpow_pos _)).2 (n.depth_rpow_le_rpow (by norm_num)))
    · rw [hAl]
      exact Real.log_nonpos (div_pos (n.depth_rpow_pos _) (n.depth_rpow_pos _)).le
        ((div_le_one (n.depth_rpow_pos _)).2 (n.depth_rpow_le_rpow (by norm_num)))
    · rw [hzx, hbe]
      have hB2 : 0 < a.depthThreshold := by unfold DeformationData.depthThreshold; linarith [n.one_le_lengthOffset, n.one_le_boundConstant]
      refine Real.log_nonpos (div_pos (by linarith [n.one_le_lengthOffset]) hB2).le ((div_le_one hB2).2 ?_)
      unfold DeformationData.depthThreshold; linarith [n.one_le_lengthOffset, n.one_le_boundConstant]
  have hb : a.initialTimeFunction x = a.capRadius + 2 := by
    unfold DeformationData.initialTimeFunction; rw [hD, ((hR.cap_properties a.capRadius).2.2 0).1 (by linarith [n.capRadius_nonneg])]; ring
  have : a.timeFunction s x = a.capRadius + 2 := by unfold DeformationData.timeFunction; rw [hb, hsh.2.1]; ring
  rw [this]; linarith [n.capRadius_nonneg]

theorem timeFunctionValues_of_largeParameters {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (hG : GeometricProperties a) (hSch : ScheduleProperties a) (hT : CollarTubeProperties a)
    (hS : RadiusCutoffStripFormula a) (hR : CutoffFunctionProperties) (hC : TubeModelGeometry.CutoffCoordinateBounds) (hH : CollarHeightSpec) : TimeFunctionValues a :=
  ⟨fun s _ hx => cutoff_bounds_and_timeFunction_eq_baseTime (numericalBounds_of_largeParameters hB) hG hS hR hSch hC s hx,
    fun s _ hy h3 => timeFunction_collarChart_and_cutoff_eq_outerCutoff (numericalBounds_of_largeParameters hB) hB.1 hS hT hR hSch s hy h3,
    fun s => exists_mem_timeFunction_nonneg (numericalBounds_of_largeParameters hB) hB.1 hG hS hT hR hH s⟩

end MonopoleEquations.TimeFunctionValues

namespace MonopoleEquations.BubbleGluing

theorem timeFunctionValuesForAdmissible_of_fact [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact SchedulePropertiesHold] [Fact CutoffFunctionProperties] [Fact CollarTubePropertiesHold] [Fact RadiusCutoffStripFormulaForAdmissible]
    [Fact TubeModelGeometry.CutoffCoordinateBounds] [Fact CollarHeightSpec] : TimeFunctionValuesForAdmissible := by
  have h := HoldsForAdmissibleData.and_const (P := fun a => ∃ C₁, LargeParameters a C₁) (Fact.out : LargeParametersForAdmissible)
    (HoldsForAdmissibleData.and_const (P := GeometricProperties) (Fact.out : GeometricPropertiesForAdmissible) (HoldsForAdmissibleData.and_const (P := ScheduleProperties) (Fact.out : SchedulePropertiesHold)
      (HoldsForAdmissibleData.and_const (P := CollarTubeProperties) (Q := RadiusCutoffStripFormula) (Fact.out : CollarTubePropertiesHold) (Fact.out : RadiusCutoffStripFormulaForAdmissible))))
  exact h.mono fun a _ _ _ _ ⟨⟨_, hB⟩, hG, hSc, hT, hS⟩ =>
    TimeFunctionValues.timeFunctionValues_of_largeParameters hB hG hSc hT hS Fact.out Fact.out Fact.out

instance instFactTauEstimate
    [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact SchedulePropertiesHold] [Fact CutoffFunctionProperties] [Fact CollarTubePropertiesHold] [Fact RadiusCutoffStripFormulaForAdmissible]
    [Fact TubeModelGeometry.CutoffCoordinateBounds] [Fact CollarHeightSpec] : Fact TimeFunctionValuesForAdmissible := ⟨timeFunctionValuesForAdmissible_of_fact⟩

end MonopoleEquations.BubbleGluing
