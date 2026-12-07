import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.ProngChartConditions
open MonopoleEquations.BubbleGluing

theorem timeCutoffProperties_of_smooth_of_invariant_of_values (a : DeformationData) (h1 : TimeFunctionSmooth a) (h2 : TimeFunctionRelationInvariant a) (h3 : TimeFunctionValues a) : TimeCutoffProperties a := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h1
  obtain ⟨h3₁, h3₂, hlast⟩ := h3
  refine ⟨s1, s2, s3, s4, s5, fun s x hx => ?_, h3₂, hlast⟩
  obtain ⟨p1, p2, p3, p4⟩ := h3₁ s x hx
  exact ⟨p1, p2, p3, fun x' hx' hr => h2 s x hx x' hx' hr, p4⟩

theorem isOpen_truncatedSlab (N : ℝ) : IsOpen (truncatedSlab N) := by
  have c0 : Continuous fun x : RealFourSpace => x 0 := by fun_prop
  have c2 : Continuous fun x : RealFourSpace => x 2 := by fun_prop
  exact (isOpen_lt c0.abs continuous_const).inter
    ((isOpen_lt continuous_const c2).inter (isOpen_lt c2 continuous_const))

theorem collarChart_apply_one {g : GluingData} (X : ExtendedCollar g) (y : RealFourSpace) : X.collarChart y 1 = y 3 := by
  simp [ExtendedCollar.collarChart, complexPairToRealFourSpace]

theorem secondComplexCoord_collarChart {g : GluingData} (X : ExtendedCollar g) (y : RealFourSpace) : secondComplexCoordinate (X.collarChart y) = X.collarMap (y 1, y 0) := by
  apply Complex.ext <;> simp [ExtendedCollar.collarChart, complexPairToRealFourSpace, secondComplexCoordinate, realFourSpaceToComplexPair]

theorem evenCoordsNorm_angleShift (p q : ℝ) (y : RealFourSpace) : evenCoordsNorm (TubeModelGeometry.angleShift p q y) = evenCoordsNorm y := by
  have : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.angleShift p q y) = TubeModelGeometry.evenCoordsToComplex y := by apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.angleShift]
  simp only [evenCoordsNorm, this]

theorem evenCoordsNorm_negPlaneInvolution (y : RealFourSpace) : evenCoordsNorm (TubeModelGeometry.negPlaneInvolution y) = evenCoordsNorm y := by
  have : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.negPlaneInvolution y) = -TubeModelGeometry.evenCoordsToComplex y := by apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.negPlaneInvolution]
  simp only [evenCoordsNorm, this, norm_neg]

theorem exp_neg_div_pi_le_half_sub_arctanSinh_div_pi (gd : ArctanSinhProperties) {h N : ℝ} (hN : 0 ≤ N) (hh : h ≤ N) :
    Real.exp (-N) / π ≤ 1 / 2 - TubeModelGeometry.arctanSinh h / π := by
  obtain ⟨_, mono, H, _⟩ := gd
  have h1 := ((H N).2.2.2.2 hN).1
  have h2 : TubeModelGeometry.arctanSinh h ≤ TubeModelGeometry.arctanSinh N := mono.monotone hh
  have hp := Real.pi_pos
  rw [show (1 / 2 : ℝ) - TubeModelGeometry.arctanSinh h / π = (π / 2 - TubeModelGeometry.arctanSinh h) / π by field_simp]
  gcongr
  linarith

theorem one_div_ten_pow_six_le_exp_neg_eleven_div_pi : (1 : ℝ) / 10 ^ 6 ≤ Real.exp (-11) / π := by
  have h1 : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 11 ≤ 3 ^ 11 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 11
  have h3 : Real.exp (-11) = (Real.exp 11)⁻¹ := Real.exp_neg 11
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_four
  have hE := Real.exp_pos 11
  have h4 : (1 : ℝ) / 177147 ≤ (Real.exp 11)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hE (by rw [h1]; linarith [h2, show (3 : ℝ) ^ 11 = 177147 by norm_num])
  rw [h3, le_div_iff₀ hp]
  nlinarith

theorem two_mul_depth_le_fullWidth (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) : 2 * a.depth ≤ a.constantData.fullWidth := by
  obtain ⟨_, _, _, _, _, _, _, hA, _, _⟩ := ok.constant_bounds
  have hA' : 1 ≤ a.constantData.constants.lengthOffset := hA
  show 2 * a.depth ≤ 2 * a.constantData.gluing.depth + 2 * a.constantData.constants.lengthOffset
  have : a.depth = a.constantData.gluing.depth := rfl
  linarith

theorem two_mul_depth_le_widthOfDepth_zero (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hL : 1 ≤ a.depth) {p : ℝ} (hy : 0 ≤ a.constantData.widthExponent p) :
    2 * a.depth ≤ a.constantData.widthOfDepth p 0 := by
  have hML := two_mul_depth_le_fullWidth a ok
  have : a.constantData.fullWidth ≤ a.constantData.widthOfDepth p 0 := by
    unfold BubblingData.widthOfDepth
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (mul_nonneg hy (Real.smoothTransition.nonneg _)))
  linarith

theorem prongChartCondition_of_isAdmissible (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hL : 1 ≤ a.depth) (tu : CollarTubeProperties a) (ex : ExactCoordsCarryFrame a)
    (gd : ArctanSinhProperties) (sch : ScheduleProperties a) : ProngChartCondition a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hs⟩ := sch
  obtain ⟨_, _, _, _, d5, _, _⟩ := ok.domain_estimate a.collar ok.isAdaptedExtendedCollar
  obtain ⟨_, _, r3⟩ := ok.relative_estimate
  obtain ⟨r4, _, _⟩ := r3 a.collar ok.isAdaptedExtendedCollar
  obtain ⟨_, _, _, _, _, _, _, _, hκ0, hκ⟩ := ok.constant_bounds
  intro y hy h3
  have hyE : y ∈ truncatedSlab 11 := ⟨by linarith [hy.1], hy.2.1, by linarith [hy.2.2]⟩
  refine ⟨1, fun s => ?_⟩
  obtain ⟨q1, q2, _⟩ := hs s
  obtain ⟨e1, _, _, _, e5, _, _⟩ := (tu s).1 y hyE
  have hM := two_mul_depth_le_widthOfDepth_zero a ok hL q1
  have hg : (1 : ℝ) / 10 ^ 6 ≤ 1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π :=
    one_div_ten_pow_six_le_exp_neg_eleven_div_pi.trans (exp_neg_div_pi_le_half_sub_arctanSinh_div_pi gd (by norm_num) (by linarith [hy.2.2]))
  have hL0 : 0 < a.depth := by linarith
  have hah : 2 * a.depth * (1 / 10 ^ 6) ≤ BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y)) := by
    rw [e1]; exact mul_le_mul hM hg (by norm_num) (by linarith)
  have hpos : 0 < BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y)) := lt_of_lt_of_le (by positivity) hah
  refine ex s a.collar.collarChart y (r4 y hyE).2.1 h3 hy.2.1 (d5 y hy h3) ?_ (Or.inl ?_) ?_
  · filter_upwards [Icc_mem_nhds (show BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y)) / 4 < _ by linarith)
      (show _ < 4 * BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y)) by linarith)] with t ht
    exact e5 t ht
  · have : a.constantData.kappa * a.depth ≤ 1 / 10 ^ 8 * a.depth := by gcongr
    have h8 : (1 : ℝ) / 10 ^ 8 * a.depth < a.depth * (1 / 10 ^ 6) := by nlinarith
    linarith
  · filter_upwards [(isOpen_truncatedSlab 11).mem_nhds hyE] with y' hy'
    obtain ⟨c1, _, c3, _⟩ := (tu s).1 y' hy'
    refine ⟨collarChart_apply_one _ _, c3, ?_, c1⟩
    rw [secondComplexCoord_collarChart]
    exact (ok.baseGeometry.coord_collar_eq (a.foldValue s) q2.1).1 (y' 1) (y' 0) (by linarith [hy'.1])

theorem two_mul_depth_rpow_lt_fullWidth_mul_half_sub_arctanSinh (a : DeformationData) {C₁ : ℝ} (big : LargeParameters a C₁) (gd : ArctanSinhProperties) {h v : ℝ} (hh : h ≤ a.defaultRadius)
    (hv : v = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh h / π)) : 2 * a.depth ^ (1 / 5 : ℝ) < v := by
  obtain ⟨ok, _, hN, hL, _, _, hB⟩ := big
  obtain ⟨hCB, _, hC, hC₁, hR, _, _, hA, hκ0, hκ⟩ := ok.constant_bounds
  have hL0 : 0 < a.depth := by linarith
  have hKB : Real.exp a.defaultRadius ≤ a.dominatingConstant C₁ := by
    unfold DeformationData.dominatingConstant
    have h0 : 0 ≤ a.constant * (a.capRadius + 8) := by positivity
    have e1 : Real.exp a.defaultRadius ≤ Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30) := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ a.lengthOffset + a.boundConstant + C₁ + 1 := by linarith
    exact e1.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1)
  have hP : 0 < a.depth ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h1 := hB (1 / 5) (1 / 2) (by norm_num)
  have hsq : a.depth ^ (1 / 2 : ℝ) ≤ a.depth := by
    calc a.depth ^ (1 / 2 : ℝ) ≤ a.depth ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = a.depth := Real.rpow_one _
  have h2 : Real.exp a.defaultRadius * a.depth ^ (1 / 5 : ℝ) ≤ 1 / 10 ^ 8 * a.depth :=
    calc Real.exp a.defaultRadius * a.depth ^ (1 / 5 : ℝ) ≤ a.dominatingConstant C₁ * a.depth ^ (1 / 5 : ℝ) := by gcongr
      _ ≤ a.constantData.kappa * a.depth ^ (1 / 2 : ℝ) := h1
      _ ≤ 1 / 10 ^ 8 * a.depth := mul_le_mul hκ hsq (by positivity) (by norm_num)
  have hg := exp_neg_div_pi_le_half_sub_arctanSinh_div_pi gd (by linarith) hh
  have hML := two_mul_depth_le_fullWidth a ok
  have hp := Real.pi_pos
  have hE := Real.exp_pos a.defaultRadius
  have h5 : 2 * a.depth ^ (1 / 5 : ℝ) < 2 * a.depth * (Real.exp (-a.defaultRadius) / π) := by
    have h6 : Real.exp a.defaultRadius * a.depth ^ (1 / 5 : ℝ) * π ≤ 1 / 10 ^ 8 * a.depth * 4 :=
      mul_le_mul h2 Real.pi_lt_four.le hp.le (by positivity)
    have h7 : 2 * a.depth * (Real.exp (-a.defaultRadius) / π) = 2 * a.depth / (Real.exp a.defaultRadius * π) := by
      rw [Real.exp_neg]; field_simp
    rw [h7, lt_div_iff₀ (by positivity)]
    nlinarith
  have h8 : 2 * a.depth * (Real.exp (-a.defaultRadius) / π) ≤ v := by
    rw [hv]; exact mul_le_mul hML hg (by positivity) (by linarith)
  linarith

theorem carriesFrameFunctionAt_of_isEndpointChart (a : DeformationData) {C₁ : ℝ} (big : LargeParameters a C₁) (ex : ExactCoordsCarryFrame a) (gd : ArctanSinhProperties) (sch : ScheduleProperties a)
    (geo : GeometricProperties a) (str : RadiusCutoffStripFormula a) (ψ : RealFourSpace → RealFourSpace) (hT : IsEndpointChart a ψ) (y : RealFourSpace) (hy : y ∈ truncatedSlab a.defaultRadius)
    (h3 : 3 < evenCoordsNorm y) : ψ y ∈ a.domainAwayFromTube ∧ ∃ sg,
      CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) (a.periodScale 1) (a.angularPeriod 1)) (a.pulledBackFrame 1) (fun _ => a.productOffsetAlongPath 1) (a.pulledBackLogVolumeRatio 1) ψ sg y ∧
        a.timeFunction 1 (ψ y) = a.timeOfRadius (evenCoordsNorm y) ∧ a.cutoff 1 (ψ y) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y) := by
  have hbig : ∀ v, v = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) → 2 * a.depth ^ (1 / 5 : ℝ) < v :=
    fun v hv => two_mul_depth_rpow_lt_fullWidth_mul_half_sub_arctanSinh a big gd hy.2.2.le hv
  obtain ⟨ok, _, hN, hL, _, _, hB⟩ := big
  obtain ⟨t1, t2, _, _, t5, _⟩ := hT
  obtain ⟨_, _, _, _, _, _, _, _, _, hs⟩ := sch
  obtain ⟨_, _, _, _, _, _, _, _, g9, _, _⟩ := geo
  obtain ⟨_, _, q3, _, q5, q6, _⟩ := hs 1
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := t2 y hy
  have hU : ψ y ∈ a.domainAwayFromTube := by
    refine ⟨u2, fun y' hy' hr => ?_⟩
    rw [← t1 y' hy'] at hr
    have hyN : y' ∈ truncatedSlab a.defaultRadius := ⟨by linarith [hy'.1], hy'.2.1, by linarith [hy'.2.2]⟩
    obtain ⟨m, n, h⟩ := t5 y' hyN y hy hr
    rcases h with h | h
    · rw [h, evenCoordsNorm_angleShift] at h3; exact h3
    · rw [h, evenCoordsNorm_angleShift, evenCoordsNorm_negPlaneInvolution] at h3; exact h3
  have hpp : DeformationData.widthParameter 1 = -1 := (q5 (by norm_num)).1
  have hsf : a.foldValue 1 = a.deformationTime + 1 := (q6 (by norm_num)).1
  have hwidth : a.constantData.widthOfDepth (DeformationData.widthParameter 1) 0 = a.constantData.fullWidth := g9 _ _ (by rw [hpp]; norm_num)
  refine ⟨hU, 1, ?_, ?_, ?_⟩
  · refine ex 1 ψ y u1 h3 hy.2.1 hU ?_ (Or.inr (by rw [hpp]; norm_num)) ?_
    · filter_upwards [lt_mem_nhds (hbig _ u6)] with t ht
      exact (q3 t).2.2.1 (Or.inr ⟨by norm_num, ht.le⟩)
    · filter_upwards [(isOpen_truncatedSlab a.defaultRadius).mem_nhds hy] with y' hy'
      obtain ⟨_, _, c1, c2, c3, c4, _⟩ := t2 y' hy'
      rw [hsf, hwidth]
      exact ⟨c1, c2, c3, c4⟩
  · have h6 : staggeredStep 6 1 = 1 := by
      unfold staggeredStep
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [DeformationData.timeFunction, h6, DeformationData.terminalTimeFunction, u7]
    ring
  · have hz : a.geometricCutoff 1 (a.pathGeometricChart 1 (ψ y)) = 1 := by
      unfold DeformationData.geometricCutoff
      norm_num
    obtain ⟨_, _, _, w4, w5, _⟩ := (str (ψ y) u2).1 0 0 u4
    simp only [DeformationData.cutoff, hz, mul_one, w5]
    have : ‖a.stripHeightPoint 0 0 (ψ y)‖ = ‖TubeModelGeometry.evenCoordsToComplex y‖ := by rw [← w4, u7]; rfl
    unfold TubeModelGeometry.outerCutoff
    rw [this]

end MonopoleEquations.ProngChartConditions

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ProngChartConditions

theorem timeCutoffPropertiesHold [Fact TimeFunctionSmoothForAdmissible] [Fact TimeFunctionRelationInvariantForAdmissible] [Fact TimeFunctionValuesForAdmissible] : TimeCutoffPropertiesHold := by
  have h1 : HoldsForAdmissibleData fun a _ => TimeFunctionSmooth a ∧ TimeFunctionRelationInvariant a :=
    HoldsForAdmissibleData.and_const (P := TimeFunctionSmooth) (Q := TimeFunctionRelationInvariant) (Fact.out : TimeFunctionSmoothForAdmissible) (Fact.out : TimeFunctionRelationInvariantForAdmissible)
  have h2 : HoldsForAdmissibleData fun a _ => (TimeFunctionSmooth a ∧ TimeFunctionRelationInvariant a) ∧ TimeFunctionValues a :=
    HoldsForAdmissibleData.and_const (P := fun a => TimeFunctionSmooth a ∧ TimeFunctionRelationInvariant a) (Q := TimeFunctionValues) h1 (Fact.out : TimeFunctionValuesForAdmissible)
  exact HoldsForAdmissibleData.mono h2 fun a _ _ _ _ h => timeCutoffProperties_of_smooth_of_invariant_of_values a h.1.1 h.1.2 h.2

instance instFactTimeCutoffPropertiesHold [Fact TimeFunctionSmoothForAdmissible] [Fact TimeFunctionRelationInvariantForAdmissible] [Fact TimeFunctionValuesForAdmissible] :
    Fact TimeCutoffPropertiesHold := ⟨timeCutoffPropertiesHold⟩

theorem endpointChartTopology [Fact ExistsEndpointChartCoordsForAdmissible] [Fact EndpointCoordsImplyEndpointChart] : ExistsEndpointChart := by
  have h : HoldsForAdmissibleData fun a _ => (∃ ψ, EndpointChartCoords a ψ) ∧ ∀ ψ, EndpointChartCoords a ψ → IsEndpointChart a ψ :=
    HoldsForAdmissibleData.and_const (P := fun a => ∃ ψ, EndpointChartCoords a ψ) (Q := fun a => ∀ ψ, EndpointChartCoords a ψ → IsEndpointChart a ψ)
      (Fact.out : ExistsEndpointChartCoordsForAdmissible) (Fact.out : EndpointCoordsImplyEndpointChart)
  refine HoldsForAdmissibleData.mono h fun a _ _ _ _ h => ?_
  obtain ⟨⟨ψ, h1⟩, h2⟩ := h
  exact ⟨ψ, h2 ψ h1⟩

instance instFactExistsEndpointChart [Fact ExistsEndpointChartCoordsForAdmissible] [Fact EndpointCoordsImplyEndpointChart] : Fact ExistsEndpointChart := ⟨endpointChartTopology⟩

theorem prongChartConditionForAdmissible [Fact LargeParametersForAdmissible] [Fact CollarTubePropertiesHold] [Fact ExactCoordsCarryFrameForAdmissible] [Fact ArctanSinhProperties] [Fact SchedulePropertiesHold] : ProngChartConditionHolds := by
  have h1 : HoldsForAdmissibleData fun a _ => (∃ C₁, LargeParameters a C₁) ∧ CollarTubeProperties a :=
    HoldsForAdmissibleData.and_const (P := fun a => ∃ C₁, LargeParameters a C₁) (Q := CollarTubeProperties) (Fact.out : LargeParametersForAdmissible) (Fact.out : CollarTubePropertiesHold)
  have h2 : HoldsForAdmissibleData fun a _ => ExactCoordsCarryFrame a ∧ ScheduleProperties a :=
    HoldsForAdmissibleData.and_const (P := ExactCoordsCarryFrame) (Q := ScheduleProperties) (Fact.out : ExactCoordsCarryFrameForAdmissible) (Fact.out : SchedulePropertiesHold)
  have h3 := HoldsForAdmissibleData.and_const (P := fun a => (∃ C₁, LargeParameters a C₁) ∧ CollarTubeProperties a) (Q := fun a => ExactCoordsCarryFrame a ∧ ScheduleProperties a) h1 h2
  refine HoldsForAdmissibleData.mono h3 fun a _ _ _ _ h => ?_
  obtain ⟨⟨⟨C₁, hb⟩, tu⟩, ex, sch⟩ := h
  exact prongChartCondition_of_isAdmissible a hb.1 hb.2.2.2.1 tu ex (Fact.out : ArctanSinhProperties) sch

instance instFactProngChartConditionHolds [Fact LargeParametersForAdmissible] [Fact CollarTubePropertiesHold] [Fact ExactCoordsCarryFrameForAdmissible]
    [Fact ArctanSinhProperties] [Fact SchedulePropertiesHold] : Fact ProngChartConditionHolds := ⟨prongChartConditionForAdmissible⟩

theorem endpointChartCarriesFrame [Fact LargeParametersForAdmissible] [Fact ExactCoordsCarryFrameForAdmissible] [Fact ArctanSinhProperties] [Fact SchedulePropertiesHold] [Fact GeometricPropertiesForAdmissible] [Fact RadiusCutoffStripFormulaForAdmissible] : EndpointChartCarriesFrame := by
  have h1 : HoldsForAdmissibleData fun a _ => (∃ C₁, LargeParameters a C₁) ∧ ExactCoordsCarryFrame a :=
    HoldsForAdmissibleData.and_const (P := fun a => ∃ C₁, LargeParameters a C₁) (Q := ExactCoordsCarryFrame) (Fact.out : LargeParametersForAdmissible) (Fact.out : ExactCoordsCarryFrameForAdmissible)
  have h2 : HoldsForAdmissibleData fun a _ => ScheduleProperties a ∧ GeometricProperties a :=
    HoldsForAdmissibleData.and_const (P := ScheduleProperties) (Q := GeometricProperties) (Fact.out : SchedulePropertiesHold) (Fact.out : GeometricPropertiesForAdmissible)
  have h3 := HoldsForAdmissibleData.and_const (P := fun a => (∃ C₁, LargeParameters a C₁) ∧ ExactCoordsCarryFrame a) (Q := fun a => ScheduleProperties a ∧ GeometricProperties a) h1 h2
  have h4 := HoldsForAdmissibleData.and_const (P := fun a => ((∃ C₁, LargeParameters a C₁) ∧ ExactCoordsCarryFrame a) ∧ ScheduleProperties a ∧ GeometricProperties a) (Q := RadiusCutoffStripFormula) h3
    (Fact.out : RadiusCutoffStripFormulaForAdmissible)
  refine HoldsForAdmissibleData.mono h4 fun a _ _ _ _ h => ?_
  obtain ⟨⟨⟨⟨C₁, hb⟩, ex⟩, sch, geo⟩, str⟩ := h
  exact fun ψ hT y hy h3 => carriesFrameFunctionAt_of_isEndpointChart a hb ex (Fact.out : ArctanSinhProperties) sch geo str ψ hT y hy h3

instance instFactEndpointChartCarriesFrame [Fact LargeParametersForAdmissible] [Fact ExactCoordsCarryFrameForAdmissible]
    [Fact ArctanSinhProperties] [Fact SchedulePropertiesHold] [Fact GeometricPropertiesForAdmissible] [Fact RadiusCutoffStripFormulaForAdmissible] : Fact EndpointChartCarriesFrame := ⟨endpointChartCarriesFrame⟩

end MonopoleEquations.BubbleGluing
