import MonopoleEquations.TimeFunctionCharts.StripHeightSmoothness
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.StripHeightCoordinates
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem mem_truncatedSlab_of_mem_prongChartDomain {y : RealFourSpace} (hy : y ∈ prongChartDomain) : y ∈ truncatedSlab 11 := by
  obtain ⟨h0, h1, h2⟩ := hy
  exact ⟨by linarith, h1, by linarith⟩

theorem radiusCutoffStripFormula_of_largeParameters {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (geo : GeometricProperties a) (sch : ScheduleProperties a) (tu : CollarTubeProperties a)
    (th : DepthMapProperties a) (gd : ArctanSinhProperties) (cut : TubeModelGeometry.CutoffCoordinateBounds) : RadiusCutoffStripFormula a := by
  intro x hx
  have ok := hB.1
  obtain ⟨hN, -, -, -, -⟩ := bounds_of_largeParameters hB
  have z1 : ∀ z : ℂ, 4 ≤ ‖z‖ → TubeModelGeometry.outerCutoff z = 1 := fun z h => (cut.2.1 z).2.2.2.2.2.2.2.2.2 h
  have c1 : ∀ j k, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x) → a.constantData.baseData.depth (secondComplexCoordinate x) = 0 ∧ IsSmoothNear (a.stripHeightPoint j k) x ∧
      (∀ᶠ y in 𝓝 x, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate y)) ∧ a.radius x = ‖a.stripHeightPoint j k x‖ ∧
      a.prongCutoff x = TubeModelGeometry.outerCutoff (a.stripHeightPoint j k x) ∧ -(TubeModelGeometry.invTubeRadius / 2) < (a.stripHeightPoint j k x).im ∧
      BubblingData.height (a.pathGeometricChart 1 x) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (a.stripHeightPoint j k x).im / π) := by
    intro j k hI
    have hbe := depth_eq_zero_of_inStrip ok hx.1 hI
    have hev := eventually_inStrip_and_height_pos_lt_fullWidth hB sch geo gd hx hI
    obtain ⟨hr, hah⟩ := geometricHeight_gt_and_height_eq_of_depth_eq_zero hB sch geo gd hx hbe
    refine ⟨hbe, hev.mono fun y hy => contDiffAt_stripHeightPoint hB sch geo hy.1 hy.2.1 hy.2.2.1 hy.2.2.2,
      hev.mono fun y hy => hy.2.1, radius_eq_norm_of_inStrip tu hx.1 hI, prongCutoff_eq_outerCutoff_of_inStrip hB sch geo tu cut hx hI, ?_, ?_⟩
    · rw [stripHeightPoint_im]; exact hr
    · rw [stripHeightPoint_im]; exact hah
  have c2 : (∀ j k, ¬ a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) → ∀ᶠ y in 𝓝 x, a.defaultRadius ≤ a.radius y ∧ a.prongCutoff y = 1 := by
    intro hn
    filter_upwards [eventually_defaultRadius_lt_abs_stripCoord_of_not_inStrip hB gd hx hn] with y hy
    obtain ⟨hyU, hf⟩ := hy
    constructor
    · by_cases hI : ∃ j k, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate y)
      · obtain ⟨j, k, hjk⟩ := hI
        rw [radius_eq_norm_of_inStrip tu hyU.1 hjk]
        have h1 := hf j k hjk
        have h2 := Complex.abs_re_le_norm (a.stripHeightPoint j k y)
        rw [stripHeightPoint_re] at h2
        linarith
      · push Not at hI
        rw [radius_eq_defaultRadius_of_not_inStrip hI]
    · exact prongCutoff_eq_one_of_ten_le_abs_stripCoord hB sch geo tu hyU (fun j k h => by have := hf j k h; linarith)
  refine ⟨c1, c2, ?_, ?_, ?_⟩
  · intro h4
    by_cases hI : ∃ j k, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)
    · obtain ⟨j, k, hjk⟩ := hI
      obtain ⟨-, -, -, hrE, hzT, -⟩ := c1 j k hjk
      rw [hrE] at h4
      rw [hzT]; exact z1 _ h4
    · push Not at hI
      exact (c2 hI).self_of_nhds.2
  · intro hl
    by_cases hI : ∃ j k, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)
    · obtain ⟨j, k, hjk⟩ := hI
      have hbe := depth_eq_zero_of_inStrip ok hx.1 hjk
      have h1 := defaultRadius_le_geometricHeight_of_logConformalFactor_le hB sch geo gd hx hbe hl
      rw [radius_eq_norm_of_inStrip tu hx.1 hjk]
      have h2 := Complex.abs_im_le_norm (a.stripHeightPoint j k x)
      rw [stripHeightPoint_im] at h2
      linarith [le_abs_self (a.geometricHeight (-1) (a.pathGeometricChart 1 x))]
    · push Not at hI
      rw [radius_eq_defaultRadius_of_not_inStrip hI]
  · intro hxU x' hx' hr
    obtain ⟨-, hsymm, -, -, -, -⟩ := ok.relative_estimate.2.1 x hx.1 x' hr
    constructor
    · by_cases hI : ∃ j k, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)
      · obtain ⟨j, k, hjk⟩ := hI
        obtain ⟨j', k', hI', hn'⟩ := exists_inStrip_norm_stripHeightPoint_eq_of_isDeckOrFoldRelated hB sch geo th gd hxU hx' hr hjk
        rw [radius_eq_norm_of_inStrip tu hx'.1.1 hI', radius_eq_norm_of_inStrip tu hx.1 hjk, hn']
      · have hI' : ∀ j k, ¬ a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x') := by
          intro j k h'
          obtain ⟨j'', k'', h'', -⟩ := exists_inStrip_norm_stripHeightPoint_eq_of_isDeckOrFoldRelated hB sch geo th gd hx' hxU hsymm h'
          exact hI ⟨j'', k'', h''⟩
        push Not at hI
        rw [radius_eq_defaultRadius_of_not_inStrip hI', radius_eq_defaultRadius_of_not_inStrip hI]
    · have hZt : ∀ y ∈ prongChartDomain, a.collar.collarChart y ∈ chartCuspComplement a.constantData.gluing := fun y hy =>
        ((ok.relative_estimate.2.2 a.collar ok.isAdaptedExtendedCollar).1 y (mem_truncatedSlab_of_mem_prongChartDomain hy)).1
      have trans : ∀ y ∈ prongChartDomain, ∀ u v, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) u → IsDeckOrFoldRelated a.constantData.gluing u v →
          IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) v := fun y hy u v h1 h2 =>
        (ok.relative_estimate.2.1 _ (hZt y hy) u h1).2.2.2.2.2 v h2
      by_cases hex : ∃ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x
      · obtain ⟨y, hy, hry⟩ := hex
        rw [prongCutoff_eq_of_isDeckOrFoldRelated tu hx'.1 hy (trans y hy x x' hry hr), prongCutoff_eq_of_isDeckOrFoldRelated tu hx hy hry]
      · have hex' : ¬ ∃ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x' := by
          rintro ⟨y, hy, hry⟩
          exact hex ⟨y, hy, trans y hy x' x hry hsymm⟩
        rw [prongCutoff_eq_one_of_not_exists hex', prongCutoff_eq_one_of_not_exists hex]

end MonopoleEquations.StripHeightCoordinates

namespace MonopoleEquations.BubbleGluing

theorem radiusCutoffStripFormulaForAdmissible_holds [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact SchedulePropertiesHold] [Fact CollarTubePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact ArctanSinhProperties]
    [Fact TubeModelGeometry.CutoffCoordinateBounds] : RadiusCutoffStripFormulaForAdmissible := by
  have h1 : HoldsForAdmissibleData fun a _ => ∃ C₁, LargeParameters a C₁ := (Fact.out : LargeParametersForAdmissible)
  have h2 : HoldsForAdmissibleData fun a _ => GeometricProperties a := (Fact.out : GeometricPropertiesForAdmissible)
  have h3 : HoldsForAdmissibleData fun a _ => ScheduleProperties a := (Fact.out : SchedulePropertiesHold)
  have h4 : HoldsForAdmissibleData fun a _ => CollarTubeProperties a := (Fact.out : CollarTubePropertiesHold)
  have h5 : HoldsForAdmissibleData fun a _ => DepthMapProperties a := (Fact.out : GeometricChartPropertiesHold)
  have h := (((h1.and_const h2).and_const h3).and_const h4).and_const h5
  show HoldsForAdmissibleData fun a _ => RadiusCutoffStripFormula a
  exact HoldsForAdmissibleData.mono h fun a _ _ _ _ ⟨⟨⟨⟨⟨_, hB⟩, hG⟩, hS⟩, hT⟩, hTh⟩ =>
    StripHeightCoordinates.radiusCutoffStripFormula_of_largeParameters hB hG hS hT hTh (Fact.out : ArctanSinhProperties) (Fact.out : TubeModelGeometry.CutoffCoordinateBounds)

instance instFactRadiusCutoffStripFormulaForAdmissible
    [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact SchedulePropertiesHold] [Fact CollarTubePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact ArctanSinhProperties] [Fact TubeModelGeometry.CutoffCoordinateBounds] :
    Fact RadiusCutoffStripFormulaForAdmissible := ⟨radiusCutoffStripFormulaForAdmissible_holds⟩

end MonopoleEquations.BubbleGluing
