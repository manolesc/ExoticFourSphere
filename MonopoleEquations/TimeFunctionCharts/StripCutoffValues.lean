import MonopoleEquations.TimeFunctionCharts.StripHeightFunction
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter
noncomputable section
namespace MonopoleEquations.StripHeightCoordinates
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem baseDeformationTime_le_add_one (a : DeformationData) : a.constantData.baseData.deformationTime ≤ a.deformationTime + 1 := by show a.deformationTime ≤ a.deformationTime + 1; linarith

theorem stripCoord_eq (a : DeformationData) (σ : ℝ) (j k : ℤ) (x : RealFourSpace) :
    a.constantData.stripCoord σ j k x = BubblingData.arsinhTanHalf (a.constantData.baseData.periodScale σ) ((a.constantData.baseData.baseData σ).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).re := rfl

theorem stripHeightPoint_re (a : DeformationData) (j k : ℤ) (x : RealFourSpace) : (a.stripHeightPoint j k x).re = a.constantData.stripCoord (a.deformationTime + 1) j k x := rfl
theorem stripHeightPoint_im (a : DeformationData) (j k : ℤ) (x : RealFourSpace) : (a.stripHeightPoint j k x).im = a.geometricHeight (-1) (a.pathGeometricChart 1 x) := rfl

theorem inStrip_iff (a : DeformationData) (σ : ℝ) (j k : ℤ) (z : ℂ) :
    a.InStrip σ j k z ↔ |((a.constantData.baseData.baseData σ).coord (z + a.constantData.gluing.torusLattice j k)).re| < π / a.constantData.baseData.periodScale σ - a.constantData.baseData.stripMargin := Iff.rfl

theorem coord_add_torusLattice_re {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) {σ : ℝ} (hσ : a.constantData.baseData.deformationTime ≤ σ) {z : ℂ} (hz : z ∈ a.constantData.gluing.cuspComplement)
    (j k : ℤ) : ((a.constantData.baseData.baseData σ).coord (z + a.constantData.gluing.torusLattice j k)).re =
      ((a.constantData.baseData.baseData σ).coord z).re + (2 * j + k) * (a.constantData.baseData.periods σ 0 1).re := by
  obtain ⟨-, e, -⟩ := ok.baseGeometry.lattice_translate_coord_add σ j k z hz
  rw [e, Complex.add_re, (ok.baseGeometry.length_bounds_and_period σ hσ).2.2.2.2.2 j k]

theorem depth_eq_zero_of_inStrip {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) {z : ℂ} (hz : z ∈ a.constantData.gluing.cuspComplement) {j k : ℤ}
    (hI : a.InStrip (a.deformationTime + 1) j k z) : a.constantData.baseData.depth z = 0 := by
  obtain ⟨hmem, -, -, hbe, -⟩ := ok.baseGeometry.lattice_translate_coord_add (a.deformationTime + 1) j k z hz
  have := ((ok.baseGeometry.coord_surjOn_strip (a.deformationTime + 1) (baseDeformationTime_le_add_one a)).2 _ hmem (le_of_lt hI)).1
  rwa [hbe] at this

theorem exists_inStrip_of_isDeckRelated_collarChart {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (tu : CollarTubeProperties a)
    {x y : RealFourSpace} (hy : y ∈ prongChartDomain) (hd : IsDeckRelated a.constantData.gluing (a.collar.collarChart y) x) :
    ∃ j k : ℤ, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x) ∧ a.constantData.stripCoord (a.deformationTime + 1) j k x = y 0 ∧ a.geometricHeight (-1) (a.pathGeometricChart 1 x) = y 2 := by
  have ok := hB.1
  obtain ⟨pp1, sf1, -⟩ := widthParameter_one_and_foldValue_one sch
  have hyT : y ∈ truncatedSlab 11 := by
    obtain ⟨h0, h1, h2⟩ := hy
    exact ⟨by linarith, h1, by linarith⟩
  obtain ⟨-, h2, h3, h4, -⟩ := (tu 1).1 y hyT
  rw [pp1] at h2
  rw [sf1] at h3 h4
  obtain ⟨j0, k0, hz⟩ := exists_secondComplexCoord_eq_add_torusLattice hd
  have key : secondComplexCoordinate x + a.constantData.gluing.torusLattice (-j0) (-k0) = secondComplexCoordinate (a.collar.collarChart y) + a.constantData.gluing.torusLattice 0 0 := by
    rw [hz, add_assoc, torusLattice_add]; simp
  have hZA : a.collar.collarChart y ∈ chartCuspComplement a.constantData.gluing := ((ok.relative_estimate.2.2 a.collar ok.isAdaptedExtendedCollar).1 y hyT).1
  refine ⟨-j0, -k0, ?_, ?_, ?_⟩
  · rw [inStrip_iff, key]; exact h3
  · rw [stripCoord_eq, key]; exact h4
  · rw [geometricHeight_geometricChart_one_of_isDeckRelated hB sch geo hZA hd]; exact h2

theorem outerCutoff_eq_of_evenCoordsNorm_eq {y y' : RealFourSpace} (h : evenCoordsNorm y' = evenCoordsNorm y) : TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y') = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y) := by
  unfold TubeModelGeometry.outerCutoff; unfold evenCoordsNorm at h; rw [h]

theorem prongCutoff_eq_of_isDeckOrFoldRelated {a : DeformationData} (tu : CollarTubeProperties a) {x : RealFourSpace} (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) {y : RealFourSpace} (hy : y ∈ prongChartDomain)
    (hr : IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x) : a.prongCutoff x = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y) := by
  obtain ⟨y', -, -, hrr, hz⟩ := (tu 1).2.2.2 x hx y hy hr
  rw [hz]; exact outerCutoff_eq_of_evenCoordsNorm_eq hrr

theorem prongCutoff_eq_one_of_not_exists {a : DeformationData} {x : RealFourSpace} (h : ¬ ∃ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x) : a.prongCutoff x = 1 := by
  unfold DeformationData.prongCutoff; rw [dif_neg h]

theorem prongCutoff_eq_one_of_ten_le_abs_stripCoord {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (tu : CollarTubeProperties a)
    {x : RealFourSpace} (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing)
    (h : ∀ j k : ℤ, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x) → 10 ≤ |a.constantData.stripCoord (a.deformationTime + 1) j k x|) : a.prongCutoff x = 1 := by
  apply prongCutoff_eq_one_of_not_exists
  rintro ⟨y, hy, hr⟩
  obtain ⟨y', hy', hd, -⟩ := (tu 1).2.2.2 x hx y hy hr
  obtain ⟨j, k, hI, hn, -⟩ := exists_inStrip_of_isDeckRelated_collarChart hB sch geo tu hy' hd
  have := h j k hI
  rw [hn] at this
  linarith [hy'.1]

theorem stripCoord_eq_of_inStrip {a : DeformationData} (tu : CollarTubeProperties a) {x : RealFourSpace} (hx : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement) {j k j' k' : ℤ}
    (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) (hI' : a.InStrip (a.deformationTime + 1) j' k' (secondComplexCoordinate x)) :
    a.constantData.stripCoord (a.deformationTime + 1) j k x = a.constantData.stripCoord (a.deformationTime + 1) j' k' x := by
  rw [stripCoord_eq, stripCoord_eq, (tu 1).2.2.1 (a.deformationTime + 1) (baseDeformationTime_le_add_one a) (secondComplexCoordinate x) hx j k j' k' hI hI']

theorem radius_eq_norm_of_inStrip {a : DeformationData} (tu : CollarTubeProperties a) {x : RealFourSpace} (hx : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement) {j k : ℤ}
    (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) : a.radius x = ‖a.stripHeightPoint j k x‖ := by
  have hex : ∃ j : ℤ × ℤ, a.InStrip (a.deformationTime + 1) j.1 j.2 (secondComplexCoordinate x) := ⟨(j, k), hI⟩
  unfold DeformationData.radius; rw [dif_pos hex]
  have e := stripCoord_eq_of_inStrip tu hx hex.choose_spec hI
  rw [e]; rfl

theorem radius_eq_defaultRadius_of_not_inStrip {a : DeformationData} {x : RealFourSpace} (h : ∀ j k : ℤ, ¬ a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) : a.radius x = a.defaultRadius := by
  unfold DeformationData.radius
  rw [dif_neg]
  rintro ⟨⟨j, k⟩, hjk⟩
  exact h j k hjk

theorem prongCutoff_eq_outerCutoff_of_inStrip {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (tu : CollarTubeProperties a)
    (cut : TubeModelGeometry.CutoffCoordinateBounds) {x : RealFourSpace} (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) {j k : ℤ} (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) :
    a.prongCutoff x = TubeModelGeometry.outerCutoff (a.stripHeightPoint j k x) := by
  obtain ⟨pp1, sf1, -⟩ := widthParameter_one_and_foldValue_one sch
  by_cases hex : ∃ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x
  · obtain ⟨y, hy, hr⟩ := hex
    obtain ⟨y', hy', hd, -, hz⟩ := (tu 1).2.2.2 x hx y hy hr
    obtain ⟨j', k', hI', hn', hh'⟩ := exists_inStrip_of_isDeckRelated_collarChart hB sch geo tu hy' hd
    have hnn := stripCoord_eq_of_inStrip tu hx.1 hI hI'
    rw [hz]
    congr 1
    apply Complex.ext
    · rw [stripHeightPoint_re, hnn, hn']; rfl
    · rw [stripHeightPoint_im, hh']; rfl
  · rw [prongCutoff_eq_one_of_not_exists hex]
    have hbig : 4 ≤ ‖a.stripHeightPoint j k x‖ := by
      by_contra hlt
      push Not at hlt
      have hn : |a.constantData.stripCoord (a.deformationTime + 1) j k x| < 10 := by
        have := Complex.abs_re_le_norm (a.stripHeightPoint j k x)
        rw [stripHeightPoint_re] at this; linarith
      have hh : a.geometricHeight (-1) (a.pathGeometricChart 1 x) < 10 := by
        have := Complex.abs_im_le_norm (a.stripHeightPoint j k x)
        rw [stripHeightPoint_im] at this; linarith [le_abs_self (a.geometricHeight (-1) (a.pathGeometricChart 1 x))]
      obtain ⟨y, hy, hd, -⟩ := (tu 1).2.1 x hx j k (by rw [sf1]; exact hI) (by rw [sf1]; exact hn)
        (by rw [pp1]; exact hh)
      exact hex ⟨y, hy, Or.inl hd⟩
    exact ((cut.2.1 _).2.2.2.2.2.2.2.2.2 hbig).symm

end MonopoleEquations.StripHeightCoordinates
