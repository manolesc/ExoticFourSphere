import MonopoleEquations.TimeFunctionCharts.StripHeightBounds
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter
noncomputable section
namespace MonopoleEquations.StripHeightCoordinates
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem exists_inStrip_stripHeightPoint_eq_of_isDeckRelated {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) {x x' : RealFourSpace}
    (hx : x ∈ chartCuspComplement a.constantData.gluing) (hd : IsDeckRelated a.constantData.gluing x x') {j k : ℤ} (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) :
    ∃ j' k' : ℤ, a.InStrip (a.deformationTime + 1) j' k' (secondComplexCoordinate x') ∧ a.stripHeightPoint j' k' x' = a.stripHeightPoint j k x := by
  obtain ⟨j0, k0, hz⟩ := exists_secondComplexCoord_eq_add_torusLattice hd
  have key : secondComplexCoordinate x' + a.constantData.gluing.torusLattice (j - j0) (k - k0) = secondComplexCoordinate x + a.constantData.gluing.torusLattice j k := by
    rw [hz, add_assoc, torusLattice_add, show j0 + (j - j0) = j by ring, show k0 + (k - k0) = k by ring]
  refine ⟨j - j0, k - k0, ?_, ?_⟩
  · rw [inStrip_iff, key]; exact hI
  · apply Complex.ext
    · rw [stripHeightPoint_re, stripHeightPoint_re, stripCoord_eq, stripCoord_eq, key]
    · rw [stripHeightPoint_im, stripHeightPoint_im, geometricHeight_geometricChart_one_of_isDeckRelated hB sch geo hx hd]

theorem exists_inStrip_stripHeightPoint_eq_neg_of_isFoldRelated {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (th : DepthMapProperties a)
    (gd : ArctanSinhProperties) {x x'' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx'' : x'' ∈ a.domainAwayFromTube) (hf : IsFoldRelated a.constantData.gluing x x'') {j k : ℤ}
    (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) :
    ∃ j' k' : ℤ, a.InStrip (a.deformationTime + 1) j' k' (secondComplexCoordinate x'') ∧ a.stripHeightPoint j' k' x'' = -a.stripHeightPoint j k x := by
  have ok := hB.1
  obtain ⟨pp1, -, -⟩ := widthParameter_one_and_foldValue_one sch
  have hx0 : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := hx.1
  have hz : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement := hx0.1
  have hbe := depth_eq_zero_of_inStrip ok hz hI
  obtain ⟨h0, -, h2, hM⟩ := height_geometricChart_one_bounds_of_depth_eq_zero hB sch geo gd hx0 hbe
  obtain ⟨-, -, -, -, -, hF⟩ := (th 1).1 x hx
  obtain ⟨-, -, -, -, hr⟩ := hF x'' hx'' hf
  have e := (hr (fun _ => secondComplexCoordinate x'')).self_of_nhds hf.2
  have hxe : complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair x).1, secondComplexCoordinate x'') = x'' := by
    rw [← hf.1]; exact complexPairToRealFourSpace_realFourSpaceToComplexPair x''
  rw [hxe] at e
  obtain ⟨-, -, gbe, -⟩ := geo.2.2.2.2.2.2.1 1 x hz
  have hah : BubblingData.height (a.pathGeometricChart 1 x'') = a.constantData.fullWidth - BubblingData.height (a.pathGeometricChart 1 x) := by
    have e0 : BubblingData.height (a.pathGeometricChart 1 x'') = a.constantData.oppositeHeight (DeformationData.widthParameter 1) (a.pathGeometricChart 1 x) := by
      unfold BubblingData.height; rw [e]; unfold BubblingData.foldMap; rw [complexPairToRealFourSpace_apply_zero]; simp
    rw [e0]; unfold BubblingData.oppositeHeight; rw [pp1, widthAt_neg_one geo]
    have : a.constantData.baseDepth (a.pathGeometricChart 1 x) = 0 := by rw [gbe, hbe]
    rw [this]; ring
  have hh : a.geometricHeight (-1) (a.pathGeometricChart 1 x'') = -a.geometricHeight (-1) (a.pathGeometricChart 1 x) := by
    rw [geometricHeight_neg_one_eq geo, geometricHeight_neg_one_eq geo, hah, heightOfDepth_sub gd hM h0 h2]
  obtain ⟨m, hm⟩ := ok.baseGeometry.coord_re_of_isReflection (a.deformationTime + 1) (baseDeformationTime_le_add_one a) (secondComplexCoordinate x) hz (secondComplexCoordinate x'') hf.2
  have hz'' : secondComplexCoordinate x'' ∈ a.constantData.gluing.cuspComplement := hx''.1.1
  have hre : ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate x'' + a.constantData.gluing.torusLattice 0 (-m - (2 * j + k)))).re =
      -((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).re := by
    rw [coord_add_torusLattice_re ok (baseDeformationTime_le_add_one a) hz'', coord_add_torusLattice_re ok (baseDeformationTime_le_add_one a) hz, hm]; push_cast; ring
  refine ⟨0, -m - (2 * j + k), ?_, ?_⟩
  · rw [inStrip_iff, hre, abs_neg]; exact hI
  · apply Complex.ext
    · rw [stripHeightPoint_re, Complex.neg_re, stripHeightPoint_re, stripCoord_eq, stripCoord_eq, hre]
      exact gd.2.2.2.2.2 _ _
    · rw [stripHeightPoint_im, Complex.neg_im, stripHeightPoint_im, hh]

theorem exists_inStrip_norm_stripHeightPoint_eq_of_isDeckOrFoldRelated {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (th : DepthMapProperties a)
    (gd : ArctanSinhProperties) {x x' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx' : x' ∈ a.domainAwayFromTube) (hr : IsDeckOrFoldRelated a.constantData.gluing x x') {j k : ℤ}
    (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) :
    ∃ j' k' : ℤ, a.InStrip (a.deformationTime + 1) j' k' (secondComplexCoordinate x') ∧ ‖a.stripHeightPoint j' k' x'‖ = ‖a.stripHeightPoint j k x‖ := by
  rcases hr with hd | ⟨x'', hf, hd⟩
  · obtain ⟨j', k', h1, h2⟩ := exists_inStrip_stripHeightPoint_eq_of_isDeckRelated hB sch geo hx.1.1 hd hI
    exact ⟨j', k', h1, by rw [h2]⟩
  · have g5 := geo.2.2.2.2.1
    have g6 := geo.2.2.2.2.2.1
    have hd' : IsDeckRelated a.constantData.gluing x' x'' := (g5 x'' x' hd).1
    have hx'' : x'' ∈ a.domainAwayFromTube := (g6 x' hx'.1.1 x'' hd').2.2.2.2 hx'
    obtain ⟨j1, k1, hI1, hn1⟩ := exists_inStrip_stripHeightPoint_eq_neg_of_isFoldRelated hB sch geo th gd hx hx'' hf hI
    obtain ⟨j2, k2, hI2, hn2⟩ := exists_inStrip_stripHeightPoint_eq_of_isDeckRelated hB sch geo hx''.1.1 hd hI1
    exact ⟨j2, k2, hI2, by rw [hn2, hn1, norm_neg]⟩

end MonopoleEquations.StripHeightCoordinates
