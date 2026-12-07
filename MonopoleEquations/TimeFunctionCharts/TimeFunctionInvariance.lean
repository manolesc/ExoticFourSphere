import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter
noncomputable section
namespace MonopoleEquations.TimeFunctionInvariance
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> rfl

lemma complexPairToRealFourSpace_apply_zero (z w : ℂ) : complexPairToRealFourSpace (z, w) 0 = z.re := rfl

variable {a : DeformationData} {C₁ : ℝ}

lemma parameter_bounds_of_largeParameters (hB : LargeParameters a C₁) : 1 ≤ a.depth ∧ 1 ≤ a.lengthOffset ∧ 1 ≤ a.constant ∧ 0 ≤ a.capRadius ∧ 12 ≤ a.defaultRadius ∧ 0 < a.constantData.kappa ∧
    a.constantData.kappa ≤ 1 ∧ (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) * 100 ≤ Real.log a.depth ∧
    a.depthThreshold * Real.exp 2 ≤ a.constantData.kappa * √a.depth := by
  obtain ⟨hadm, -, hN, hL, -, -, hpq⟩ := hB
  obtain ⟨hCB, -, hC, hC1, hR, -, -, hA, hκ0, hκ1⟩ := hadm.constant_bounds
  have hL0 : 0 < a.depth := by linarith
  have hE : Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) ≤ a.dominatingConstant C₁ := by
    unfold DeformationData.dominatingConstant
    have : 1 ≤ a.lengthOffset + a.boundConstant + C₁ + 1 := by linarith
    nlinarith [Real.exp_pos (a.constant * (a.capRadius + 8) + a.defaultRadius + 30)]
  have h1 := hpq 0 (1 / 100) (by norm_num)
  rw [Real.rpow_zero, mul_one] at h1
  have hq : 0 ≤ a.depth ^ (1 / 100 : ℝ) := Real.rpow_nonneg hL0.le _
  have h1' : Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) ≤ a.depth ^ (1 / 100 : ℝ) := by
    have : a.constantData.kappa * a.depth ^ (1 / 100 : ℝ) ≤ a.depth ^ (1 / 100 : ℝ) :=
      mul_le_of_le_one_left hq (by linarith)
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) h1'
  rw [Real.log_exp, Real.log_rpow hL0] at hlog
  refine ⟨hL, hA, hC, hR, hN, hκ0, by linarith, by linarith, ?_⟩
  have h2 := hpq 0 (1 / 2) (by norm_num)
  rw [Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow] at h2
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : 2 * Real.exp 2 ≤ Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) := by
    have : Real.exp 3 ≤ Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 2]
  unfold DeformationData.dominatingConstant at hE h2
  unfold DeformationData.depthThreshold
  have : 0 ≤ a.lengthOffset + a.boundConstant := by linarith
  nlinarith [Real.exp_pos 2, Real.exp_pos (a.constant * (a.capRadius + 8) + a.defaultRadius + 30)]

lemma initialTimeFunction_eq_of_le_logConformalFactor (hB : LargeParameters a C₁) (hR : CutoffFunctionProperties) {x : RealFourSpace} (hl : a.depth / 10 ≤ logConformalFactor a.constantData.constants a.constantData.gluing x) :
    a.initialTimeFunction x = -9 / 2 := by
  obtain ⟨hL1, hA1, hC1, hR0, hN, -, -, hlog, -⟩ := parameter_bounds_of_largeParameters hB
  have hL0 : 0 < a.depth := by linarith
  have hpos : 0 < a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x := by linarith
  have ht1 : (a.capRadius + 7) * a.constant + 1 / 2 ≤ Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)) := by
    rw [Real.log_div hpos.ne' (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL0]
    have h1 : Real.log (a.depth / 10) ≤ Real.log (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div hL0.ne' (by norm_num)] at h1
    have h10 : Real.log 10 ≤ 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have : a.constant * (a.capRadius + 8) = (a.capRadius + 7) * a.constant + a.constant := by ring
    have : 0 ≤ (a.capRadius + 7) * a.constant := by positivity
    nlinarith
  have hDd : a.capRadius + 7 ≤ a.rampedLogDistance x := by
    unfold DeformationData.rampedLogDistance
    rw [le_div_iff₀ (by linarith)]
    have e1 := (hR.ramp_values (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)))).2.2.2.2.1
    have e2 := (hR.ramp_values (Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x)))).2.2.2.1
    have e3 := (hR.ramp_values (Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold))).2.2.2.1
    linarith
  unfold DeformationData.initialTimeFunction; rw [((hR.cap_properties a.capRadius).2.2 _).2.1 hDd]; ring

lemma seamCutoff_eq_zero_of_lt_shiftedHeight (hB : LargeParameters a C₁) (hG : GeometricProperties a) {y : RealFourSpace} (hbe0 : 0 ≤ a.constantData.baseDepth y)
    (hX : 9 / 20 * a.constantData.widthAt 1 y < a.constantData.shiftedHeight y) : a.seamCutoff y = 0 := by
  obtain ⟨hL1, hA1, hC1, hR0, hN, hκ0, hκ1, hlog, hB2e⟩ := parameter_bounds_of_largeParameters hB
  obtain ⟨-, -, -, -, -, -, -, hM1, -, hM0, -⟩ := id hG
  have hCB : 1 ≤ a.boundConstant := hB.1.constant_bounds.1
  have hL0 : 0 < a.depth := by linarith
  by_cases hc : a.depthThreshold * Real.exp 2 ≤ a.lengthOffset + a.constantData.baseDepth y
  · have hB2 : 0 < a.depthThreshold := by unfold DeformationData.depthThreshold; linarith
    have h3 : Real.log a.depthThreshold + 2 - Real.log (a.lengthOffset + a.constantData.baseDepth y) ≤ 0 := by
      have := Real.log_le_log (by positivity) hc
      rw [Real.log_mul hB2.ne' (Real.exp_pos 2).ne', Real.log_exp] at this
      linarith
    have h0 : smoothStep (Real.log a.depthThreshold + 2 - Real.log (a.lengthOffset + a.constantData.baseDepth y)) = 0 :=
      Real.smoothTransition.zero_of_nonpos h3
    unfold DeformationData.seamCutoff; rw [h0, mul_zero]
  · push Not at hc
    have hsm : a.lengthOffset + a.constantData.baseDepth y ≤ a.constantData.kappa * √a.depth := by linarith
    have hMM : a.constantData.widthAt 1 y = a.constantData.fullWidth * a.depth ^ 3 := by
      unfold BubblingData.widthAt; rw [hM0 1 _ hbe0 hsm, hM1 1 le_rfl]
    rw [hMM] at hX
    unfold BubblingData.shiftedHeight at hX
    have hML : a.constantData.fullWidth = 2 * a.depth + 2 * a.lengthOffset := rfl
    rw [hML] at hX
    have hsq0 : 0 ≤ √a.depth := Real.sqrt_nonneg _
    have hb : a.constantData.baseDepth y ≤ √a.depth := by nlinarith
    have hsqL : √a.depth ≤ a.depth := by
      exact (Real.sqrt_le_left hL0.le).mpr (by nlinarith)
    have hL4 : a.depth ≤ a.depth ^ 4 := by
      calc a.depth = a.depth ^ 1 := (pow_one _).symm
        _ ≤ a.depth ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have hA3 : 0 ≤ a.lengthOffset * a.depth ^ 3 := by positivity
    have hah : a.depth ^ 4 / 4 ≤ BubblingData.height y := by nlinarith
    have hlah : 4 * Real.log a.depth - Real.log 4 ≤ Real.log (BubblingData.height y) := by
      have := Real.log_le_log (by positivity) hah
      rwa [Real.log_div (by positivity) (by norm_num), Real.log_pow] at this
    have h4 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : 7 / 2 * Real.log a.depth + 2 - Real.log (BubblingData.height y) ≤ 0 := by
      have : 0 ≤ a.constant * (a.capRadius + 8) := by positivity
      nlinarith
    have h0 : smoothStep (7 / 2 * Real.log a.depth + 2 - Real.log (BubblingData.height y)) = 0 :=
      Real.smoothTransition.zero_of_nonpos h2
    unfold DeformationData.seamCutoff; rw [h0, mul_zero, zero_mul]

lemma initialTimeFunction_geometricCutoff_eq_of_isDeckRelated (hB : LargeParameters a C₁) (hG : GeometricProperties a) {s : ℝ} {z z' : RealFourSpace} (hz : z ∈ chartCuspComplement a.constantData.gluing)
    (hD : IsDeckRelated a.constantData.gluing z z') : a.initialTimeFunction z = a.initialTimeFunction z' ∧ a.geometricCutoff s (a.pathGeometricChart s z) = a.geometricCutoff s (a.pathGeometricChart s z') := by
  obtain ⟨-, -, -, -, -, hDZ, hTh, -⟩ := id hG
  obtain ⟨-, hrel2, -⟩ := hB.1.relative_estimate
  obtain ⟨-, hl, hah, -, -⟩ := hDZ z hz z' hD
  obtain ⟨hz', -, -, hbe, -, -⟩ := hrel2 z hz z' (Or.inl hD)
  have hK : a.constantData.baseDepth (a.pathGeometricChart s z') = a.constantData.baseDepth (a.pathGeometricChart s z) := by
    rw [(hTh s z' hz').2.2.1, (hTh s z hz).2.2.1, hbe]
  constructor
  · unfold DeformationData.initialTimeFunction DeformationData.rampedLogDistance; rw [hl, hbe]
  · simp only [DeformationData.geometricCutoff, DeformationData.seamCutoff, DeformationData.dislocationCutoff, BubblingData.oppositeHeight, BubblingData.widthAt, hK, hah s]

lemma initialTimeFunction_geometricCutoff_eq_of_isFoldRelated (hB : LargeParameters a C₁) (hS : ScheduleProperties a) (hG : GeometricProperties a) (hR : CutoffFunctionProperties) (hT : DepthMapProperties a) {s : ℝ}
    {x x'' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx'' : x'' ∈ a.domainAwayFromTube) (hF : IsFoldRelated a.constantData.gluing x x'')
    (hbe : a.constantData.baseData.depth (secondComplexCoordinate x'') = a.constantData.baseData.depth (secondComplexCoordinate x)) :
    a.initialTimeFunction x = a.initialTimeFunction x'' ∧ a.geometricCutoff s (a.pathGeometricChart s x) = a.geometricCutoff s (a.pathGeometricChart s x'') := by
  obtain ⟨-, -, -, hFold, -, -, hTh, -⟩ := id hG
  obtain ⟨-, -, -, hlowest⟩ := hB.1.lowest_order_estimate
  have hxZ : x ∈ chartCuspComplement a.constantData.gluing := hx.1.1
  have hx''Z : x'' ∈ chartCuspComplement a.constantData.gluing := hx''.1.1
  have hF' : IsFoldRelated a.constantData.gluing x'' x := (hFold x x'' x'' hF).1
  have T1 := ((hT s).1 x hx).2.2.2.2.2 x'' hx'' hF
  have T2 := ((hT s).1 x'' hx'').2.2.2.2.2 x hx hF'
  refine ⟨by rw [initialTimeFunction_eq_of_le_logConformalFactor hB hR T1.2.1, initialTimeFunction_eq_of_le_logConformalFactor hB hR T2.2.1], ?_⟩
  have hfo : a.pathGeometricChart s x'' = a.constantData.foldMap (DeformationData.widthParameter s) (fun _ => secondComplexCoordinate x'') (a.pathGeometricChart s x) := by
    have := (T1.2.2.2.2 (fun _ => secondComplexCoordinate x'')).self_of_nhds hF.2
    have he : complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair x).1, secondComplexCoordinate x'') = x'' := by
      rw [← hF.1]; exact complexPairToRealFourSpace_realFourSpaceToComplexPair x''
    rwa [he] at this
  have hbx : a.constantData.baseDepth (a.pathGeometricChart s x) = a.constantData.baseData.depth (secondComplexCoordinate x) := (hTh s x hxZ).2.2.1
  have hbx'' : a.constantData.baseDepth (a.pathGeometricChart s x'') = a.constantData.baseData.depth (secondComplexCoordinate x'') := (hTh s x'' hx''Z).2.2.1
  have hby : a.constantData.baseDepth (a.pathGeometricChart s x'') = a.constantData.baseDepth (a.pathGeometricChart s x) := by rw [hbx'', hbx, hbe]
  have hMM : a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x'') = a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by
    unfold BubblingData.widthAt; rw [hby]
  have hah : BubblingData.height (a.pathGeometricChart s x'') = a.constantData.oppositeHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by
    rw [hfo]; unfold BubblingData.foldMap BubblingData.height; rw [complexPairToRealFourSpace_apply_zero]; simp
  have hah' : a.constantData.oppositeHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x'') = BubblingData.height (a.pathGeometricChart s x) := by
    rw [BubblingData.oppositeHeight, hMM, hby, hah, BubblingData.oppositeHeight]; ring
  have hwK : a.dislocationCutoff (DeformationData.widthParameter s) (a.pathGeometricChart s x'') = a.dislocationCutoff (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by
    unfold DeformationData.dislocationCutoff; rw [hby, hMM, hah, hah']; ring
  unfold DeformationData.geometricCutoff; rw [hwK]
  by_cases hs : s ≤ 1 / 6
  · have hp : DeformationData.widthParameter s = 1 := ((hS.2.2.2.2.2.2.2.2.2 s).2.2.2.1 (by linarith)).1
    have hb0 : 0 ≤ a.constantData.baseDepth (a.pathGeometricChart s x) := by rw [hbx]; exact (hlowest _ hxZ).2.1
    have hb0'' : 0 ≤ a.constantData.baseDepth (a.pathGeometricChart s x'') := by rw [hbx'']; exact (hlowest _ hx''Z).2.1
    have w1 : a.seamCutoff (a.pathGeometricChart s x) = 0 := seamCutoff_eq_zero_of_lt_shiftedHeight hB hG hb0 (by rw [← hp]; exact T1.1)
    have w2 : a.seamCutoff (a.pathGeometricChart s x'') = 0 := seamCutoff_eq_zero_of_lt_shiftedHeight hB hG hb0'' (by rw [← hp]; exact T2.1)
    simp only [hs, if_true, w1, w2]
  · simp only [hs, if_false]

theorem timeFunctionRelationInvariant_of_largeParameters (hB : LargeParameters a C₁) (hS : ScheduleProperties a) (hG : GeometricProperties a) (hR : CutoffFunctionProperties) (hSt : RadiusCutoffStripFormula a)
    (hT : DepthMapProperties a) : TimeFunctionRelationInvariant a := by
  obtain ⟨-, -, -, -, hDeck, hDZ, -⟩ := id hG
  obtain ⟨-, hrel2, -⟩ := hB.1.relative_estimate
  intro s x hx x' hx' hrel
  have hx0 : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := hx.1
  have hxZ : x ∈ chartCuspComplement a.constantData.gluing := hx0.1
  have key : a.initialTimeFunction x = a.initialTimeFunction x' ∧ a.geometricCutoff s (a.pathGeometricChart s x) = a.geometricCutoff s (a.pathGeometricChart s x') := by
    rcases hrel with hD | ⟨x'', hF, hD⟩
    · exact initialTimeFunction_geometricCutoff_eq_of_isDeckRelated hB hG hxZ hD
    · have hx'Z : x' ∈ chartCuspComplement a.constantData.gluing := hx'.1.1
      have hD' : IsDeckRelated a.constantData.gluing x' x'' := (hDeck x'' x' hD).1
      have hx'' : x'' ∈ a.domainAwayFromTube := (hDZ x' hx'Z x'' hD').2.2.2.2 hx'
      obtain ⟨-, -, -, hb1, -, -⟩ := hrel2 x hxZ x' (Or.inr ⟨x'', hF, hD⟩)
      obtain ⟨-, -, -, hb2, -, -⟩ := hrel2 x' hx'Z x'' (Or.inl hD')
      have h1 := initialTimeFunction_geometricCutoff_eq_of_isFoldRelated hB hS hG hR hT (s := s) hx hx'' hF (hb2.trans hb1)
      have h2 := initialTimeFunction_geometricCutoff_eq_of_isDeckRelated hB hG (s := s) hx''.1.1 hD
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  obtain ⟨-, -, -, -, hSl⟩ := hSt x hx0
  obtain ⟨hrE, hzT⟩ := hSl hx x' hx' hrel
  constructor
  · unfold DeformationData.timeFunction DeformationData.terminalTimeFunction; rw [key.1, hrE]
  · unfold DeformationData.cutoff; rw [key.2, hzT]

end MonopoleEquations.TimeFunctionInvariance

namespace MonopoleEquations.BubbleGluing

theorem timeFunctionRelationInvariantForAdmissible [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact SchedulePropertiesHold] [Fact CutoffFunctionProperties] [Fact RadiusCutoffStripFormulaForAdmissible] [Fact GeometricChartPropertiesHold] :
    TimeFunctionRelationInvariantForAdmissible := by
  have h := HoldsForAdmissibleData.and_const (Fact.out : LargeParametersForAdmissible) (HoldsForAdmissibleData.and_const (Fact.out : GeometricPropertiesForAdmissible) (HoldsForAdmissibleData.and_const (Fact.out : SchedulePropertiesHold)
    (HoldsForAdmissibleData.and_const (Fact.out : RadiusCutoffStripFormulaForAdmissible) (Fact.out : GeometricChartPropertiesHold))))
  refine HoldsForAdmissibleData.mono h ?_
  rintro a C' C₁ - - ⟨⟨C₂, hB⟩, hG, hS, hSt, hT⟩
  exact MonopoleEquations.TimeFunctionInvariance.timeFunctionRelationInvariant_of_largeParameters hB hS hG (Fact.out) hSt hT

instance instFactTimeFunctionRelationInvariantForAdmissible [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible]
    [Fact SchedulePropertiesHold] [Fact CutoffFunctionProperties] [Fact RadiusCutoffStripFormulaForAdmissible] [Fact GeometricChartPropertiesHold] : Fact TimeFunctionRelationInvariantForAdmissible :=
  ⟨timeFunctionRelationInvariantForAdmissible⟩

end MonopoleEquations.BubbleGluing
