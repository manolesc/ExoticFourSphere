import MonopoleEquations.TimeFunctionCharts.EndpointChartFoldRelation
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndpointChartDeckInjectivity
open MonopoleEquations.BubbleGluing

variable {a : DeformationData} {C₁ : ℝ} {ψ : RealFourSpace → RealFourSpace}

theorem exists_angleShift_of_isDeckOrFoldRelated (H : EndpointChartHypotheses a C₁ ψ) : ∀ y ∈ truncatedSlab a.defaultRadius, ∀ y' ∈ truncatedSlab a.defaultRadius, IsDeckOrFoldRelated a.constantData.gluing (ψ y) (ψ y') → ∃ m n : ℤ,
    y' = TubeModelGeometry.angleShift (m * (2 * π)) (n * (2 * π)) y ∨ y' = TubeModelGeometry.angleShift (m * (2 * π)) (n * (2 * π)) (TubeModelGeometry.negPlaneInvolution y) := by
  intro y hy y' hy' hR
  rcases hR with hD | ⟨x'', hF, hD⟩
  · obtain ⟨m, n, h⟩ := exists_angleShift_eq_of_isDeckRelated H hy hy' hD; exact ⟨m, n, Or.inl h⟩
  · have e1 : x'' 0 = -ψ y 0 := by
      have := congrArg Complex.re hF.1; simpa [realFourSpaceToComplexPair] using this
    have e2 : ψ y' 0 = x'' 0 := by
      obtain ⟨j, k, m, hjk⟩ := hD
      have := congrArg (fun p => p.1.re) hjk; simpa [realFourSpaceToComplexPair] using this
    obtain ⟨-, hx', -⟩ := H.endpointChartCoords.2 y' hy'
    have hlt : ψ y 0 < collarHeight a.constantData.constants a.depth (TubeModelGeometry.invTubeRadius / 2) := by
      have := hx'.2.1; rw [e2, e1] at this; simp only [DeformationData.depth]; linarith
    have h2 := lt_of_coord_zero_lt_collarHeight H hy (by norm_num [TubeModelGeometry.invTubeRadius, abs_le]) hlt
    have hN := H.twelve_le_N
    have hty : TubeModelGeometry.negPlaneInvolution y ∈ truncatedSlab a.defaultRadius := by
      refine ⟨by rw [negPlaneInvolution_apply_zero, abs_neg]; exact hy.1, by rw [negPlaneInvolution_apply_two]; linarith, ?_⟩
      rw [negPlaneInvolution_apply_two]; have := hy.2.1; norm_num [TubeModelGeometry.invTubeRadius] at this ⊢; linarith
    have hFt := isFoldRelated_negPlaneInvolution H hy hty
    have hx'' : x'' = ψ (TubeModelGeometry.negPlaneInvolution y) := (H.geometricProperties.2.2.2.1 _ _ _ hFt).2 hF
    rw [hx''] at hD
    obtain ⟨m, n, h⟩ := exists_angleShift_eq_of_isDeckRelated H hty hy' hD
    exact ⟨m, n, Or.inr h⟩

theorem timeFunction_one (a : DeformationData) (x : RealFourSpace) : a.timeFunction 1 x = a.timeOfRadius (a.radius x) := by
  have : staggeredStep 6 1 = 1 := by
    simp only [staggeredStep]; exact Real.smoothTransition.one_of_one_le (by norm_num)
  simp only [DeformationData.timeFunction, DeformationData.terminalTimeFunction, this]; ring

theorem exists_mem_truncatedSlab_isDeckOrFoldRelated (H : EndpointChartHypotheses a C₁ ψ) : ∀ x ∈ a.domainAwayFromTube, a.timeFunction 1 x ≤ a.capRadius + 1 →
    ∃ y ∈ truncatedSlab a.defaultRadius, evenCoordsNorm y ≤ a.defaultRadius - 5 ∧ IsDeckOrFoldRelated a.constantData.gluing (ψ y) x := by
  intro x hxU hτ
  have hx0 : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := hxU.1
  rw [timeFunction_one] at hτ
  obtain ⟨-, -, -, -, hT⟩ := H.cutoffFunctionProperties.timeProfile_properties a H.isAdmissible.constant_bounds.2.2.1 H.isAdmissible.constant_bounds.2.2.2.2.1
  have hrE : a.radius x < a.defaultRadius - 10 := by
    by_contra hc; push Not at hc
    rw [(hT (a.radius x)).2.2.2.2.1 hc] at hτ; linarith
  obtain ⟨hIn, hOut, -⟩ := H.radiusCutoffStripFormula x hx0
  have hex : ∃ j k, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x) := by
    by_contra hne; push Not at hne
    have := (hOut hne).self_of_nhds.1; linarith
  obtain ⟨j, k, hjk⟩ := hex
  obtain ⟨-, -, -, hrE', -, him, hah⟩ := hIn j k hjk
  have hσ := baseData_deformationTime_le a
  have hlp := periodScale_deformationTime_add_one_pos H
  have hmg := H.isAdmissible.baseGeometry.threshold_margin_bounds.2.2.1
  set Zc := (a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k) with hZc
  have hIS : |Zc.re| < π / a.constantData.baseData.periodScale (a.deformationTime + 1) - a.constantData.baseData.stripMargin := hjk
  set nn := a.constantData.stripCoord (a.deformationTime + 1) j k x with hnn
  have hnn' : nn = Real.arsinh (Real.tan (a.constantData.baseData.periodScale (a.deformationTime + 1) * Zc.re / 2)) := rfl
  have hu : |a.constantData.baseData.periodScale (a.deformationTime + 1) * Zc.re / 2| < π / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hlp, abs_two]
    have h1 : |Zc.re| < π / a.constantData.baseData.periodScale (a.deformationTime + 1) := by linarith
    have h2 : a.constantData.baseData.periodScale (a.deformationTime + 1) * |Zc.re| < a.constantData.baseData.periodScale (a.deformationTime + 1) * (π / a.constantData.baseData.periodScale (a.deformationTime + 1)) :=
      mul_lt_mul_of_pos_left h1 hlp
    rw [mul_div_cancel₀ _ hlp.ne'] at h2
    linarith
  have hgd : TubeModelGeometry.arctanSinh nn = a.constantData.baseData.periodScale (a.deformationTime + 1) * Zc.re / 2 := by rw [hnn']; exact (H.arctanSinhProperties.2.2.2.1 _ hu).1
  set hG := a.geometricHeight (-1) (a.pathGeometricChart 1 x) with hhG
  set y : RealFourSpace := WithLp.toLp 2 ![nn, Zc.im / 2 - 2 / 3 * TubeModelGeometry.argStep nn, hG, x 1] with hy
  have y0 : y 0 = nn := by simp [y]
  have y1 : y 1 = Zc.im / 2 - 2 / 3 * TubeModelGeometry.argStep nn := by simp [y]
  have y2 : y 2 = hG := by simp [y]
  have y3 : y 3 = x 1 := by simp [y]
  have hpz : TubeModelGeometry.evenCoordsToComplex y = a.stripHeightPoint j k x := by
    apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, DeformationData.stripHeightPoint, y0, y2, nn, hG]
  have hrr : evenCoordsNorm y = a.radius x := by rw [evenCoordsNorm, hpz, hrE']
  have hN := H.twelve_le_N
  have hyT : y ∈ truncatedSlab a.defaultRadius := by
    have ha := Complex.abs_re_le_norm (a.stripHeightPoint j k x)
    have hb := Complex.abs_im_le_norm (a.stripHeightPoint j k x)
    have e0 : (a.stripHeightPoint j k x).re = y 0 := by rw [y0]; rfl
    have e2 : (a.stripHeightPoint j k x).im = y 2 := by rw [y2]; rfl
    rw [e0] at ha; rw [e2] at hb him
    refine ⟨by linarith, him, ?_⟩
    have := le_abs_self (y 2); linarith
  refine ⟨y, hyT, by linarith, ?_⟩
  obtain ⟨-, hxt, hxt1, -, hxtZ, hxtah, -⟩ := H.endpointChartCoords.2 y hyT
  obtain ⟨hmem, -⟩ := H.isAdmissible.baseGeometry.lattice_translate_coord_add (a.deformationTime + 1) j k (secondComplexCoordinate x) hx0.1
  have hzt : secondComplexCoordinate (ψ y) = secondComplexCoordinate x + a.constantData.gluing.torusLattice j k := by
    apply H.isAdmissible.baseGeometry.injOn_coord_cuspComplement (a.deformationTime + 1) hxt.1 hmem
    rw [hxtZ, periodScale_one H, y0, y1, hgd]
    apply Complex.ext
    · rw [re_two_mul_ofReal_add_ofReal_mul_I]; field_simp; rfl
    · rw [im_two_mul_ofReal_add_ofReal_mul_I]; ring
  set xs := complexPairToRealFourSpace ((realFourSpaceToComplexPair x).1, secondComplexCoordinate x + a.constantData.gluing.torusLattice j k) with hxs
  have hD : IsDeckRelated a.constantData.gluing x xs := ⟨j, k, 0, by rw [hxs, realFourSpaceToComplexPair_complexPairToRealFourSpace]; simp; rfl⟩
  have hzxs : secondComplexCoordinate xs = secondComplexCoordinate x + a.constantData.gluing.torusLattice j k := by show (realFourSpaceToComplexPair xs).2 = _; rw [hxs, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  obtain ⟨-, -, hah6, -⟩ := H.geometricProperties.2.2.2.2.2.1 x hx0.1 xs hD
  have heq : xs = ψ y := by
    apply eq_of_mem_chartCuspComplement_of_height_eq H.isAdmissible H.one_le_kappa_mul_sqrt_depth (widthExponent_widthParameter_one_nonneg H)
    · show secondComplexCoordinate xs ∈ a.constantData.gluing.cuspComplement; rw [hzxs]; exact hmem
    · exact hxt.1
    · rw [hah6 1, hah, hxtah, y2]; rfl
    · show (realFourSpaceToComplexPair xs).1.im = _; rw [hxs, realFourSpaceToComplexPair_complexPairToRealFourSpace, hxt1, y3]; rfl
    · rw [hzxs, hzt]
  rw [← heq]
  exact Or.inl (H.geometricProperties.2.2.2.2.1 x xs hD).1

theorem isEndpointChart (H : EndpointChartHypotheses a C₁ ψ) : IsEndpointChart a ψ :=
  ⟨H.endpointChartCoords.1, H.endpointChartCoords.2, isDeckRelated_angleShift H, fun y hy hty => Or.inr ⟨_, isFoldRelated_negPlaneInvolution H hy hty, ⟨0, 0, 0, by simp [torusLattice_zero_zero]⟩⟩,
    exists_angleShift_of_isDeckOrFoldRelated H, exists_mem_truncatedSlab_isDeckOrFoldRelated H⟩

end MonopoleEquations.EndpointChartDeckInjectivity
