import MonopoleEquations.TimeFunctionCharts.StripHeightDeckFoldRelation
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter
noncomputable section
namespace MonopoleEquations.StripHeightCoordinates
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem contDiffAt_coord_of_mem_cuspComplement {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (σ : ℝ) {z : ℂ} (hz : z ∈ a.constantData.gluing.cuspComplement) :
    ContDiffAt ℝ ∞ (a.constantData.baseData.baseData σ).coord z := by
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (a.constantData.baseData.baseData p.1).coord p.2) (univ ×ˢ a.constantData.gluing.cuspComplement) := ok.baseGeometry.contDiffOn_coord
  have h2 : ContDiffOn ℝ ∞ ((fun p : ℝ × ℂ => (a.constantData.baseData.baseData p.1).coord p.2) ∘ fun z : ℂ => (σ, z)) a.constantData.gluing.cuspComplement :=
    h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨mem_univ _, hz⟩)
  exact h2.contDiffAt (ok.baseGeometry.isOpen_cuspComplement.mem_nhds hz)

theorem contDiffAt_re_coord_add_torusLattice {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (σ : ℝ) (j k : ℤ) {y : RealFourSpace} (hy : secondComplexCoordinate y ∈ a.constantData.gluing.cuspComplement) :
    ContDiffAt ℝ ∞ (fun y : RealFourSpace => ((a.constantData.baseData.baseData σ).coord (secondComplexCoordinate y + a.constantData.gluing.torusLattice j k)).re) y := by
  have hm : secondComplexCoordinate y + a.constantData.gluing.torusLattice j k ∈ a.constantData.gluing.cuspComplement := (ok.baseGeometry.lattice_translate_coord_add σ j k _ hy).1
  have h1 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => secondComplexCoordinate y + a.constantData.gluing.torusLattice j k) y := contDiff_secondComplexCoord.contDiffAt.add contDiffAt_const
  exact Complex.reCLM.contDiff.contDiffAt.comp y ((contDiffAt_coord_of_mem_cuspComplement ok σ hm).comp y h1)

theorem contDiffAt_stripCoord_of_inStrip {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) {j k : ℤ} {y : RealFourSpace} (hy : secondComplexCoordinate y ∈ a.constantData.gluing.cuspComplement)
    (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate y)) : ContDiffAt ℝ ∞ (a.constantData.stripCoord (a.deformationTime + 1) j k) y := by
  obtain ⟨hl, -⟩ := ok.baseGeometry.length_bounds_and_period (a.deformationTime + 1) (baseDeformationTime_le_add_one a)
  have hmg : 1 ≤ a.constantData.baseData.stripMargin := ok.baseGeometry.threshold_margin_bounds.2.2.1
  set l := a.constantData.baseData.periodScale (a.deformationTime + 1)
  set t := ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate y + a.constantData.gluing.torusLattice j k)).re
  have hI' : |t| < π / l - a.constantData.baseData.stripMargin := hI
  have hp := Real.pi_pos
  have hlt : |l * t / 2| < π / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hl, abs_two]
    have : l * |t| < π := by
      have : |t| < π / l := by linarith
      rw [lt_div_iff₀ hl] at this; linarith
    linarith
  have hc : Real.cos (l * t / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (abs_lt.1 hlt)).ne'
  have hg : ContDiffAt ℝ ∞ (fun y : RealFourSpace => l * ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate y + a.constantData.gluing.torusLattice j k)).re / 2) y :=
    (contDiffAt_const.mul (contDiffAt_re_coord_add_torusLattice ok (a.deformationTime + 1) j k hy)).div_const _
  have h3 : ContDiffAt ℝ ∞ (Real.arsinh ∘ Real.tan ∘
      fun y : RealFourSpace => l * ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate y + a.constantData.gluing.torusLattice j k)).re / 2) y :=
    Real.contDiff_arsinh.contDiffAt.comp y ((Real.contDiffAt_tan.2 hc).comp y hg)
  exact h3

theorem contDiffAt_height_geometricChart {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) {y : RealFourSpace} (hy : y ∈ chartCuspComplement a.constantData.gluing) :
    ContDiffAt ℝ ∞ (fun y => BubblingData.height (a.pathGeometricChart 1 y)) y := by
  obtain ⟨hO, hC, -⟩ := contDiffOn_geometricChart_one_and_deck_invariant hB sch
  have hΘ : ContDiffAt ℝ ∞ (a.pathGeometricChart 1) y := hC.contDiffAt (hO.mem_nhds hy)
  exact ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff.contDiffAt.comp y hΘ).neg

theorem contDiffAt_stripHeightPoint {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) {j k : ℤ} {y : RealFourSpace}
    (hy : y ∈ chartCuspComplement a.constantData.gluing) (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate y)) (h0 : 0 < BubblingData.height (a.pathGeometricChart 1 y))
    (h1 : BubblingData.height (a.pathGeometricChart 1 y) < a.constantData.fullWidth) : ContDiffAt ℝ ∞ (a.stripHeightPoint j k) y := by
  have hM : 0 < a.constantData.fullWidth := by linarith
  have hn := contDiffAt_stripCoord_of_inStrip hB.1 hy hI
  have hh : ContDiffAt ℝ ∞ (fun y => a.geometricHeight (-1) (a.pathGeometricChart 1 y)) y := by
    have e : (fun y => a.geometricHeight (-1) (a.pathGeometricChart 1 y)) = fun y => heightOfDepth a.constantData.fullWidth (BubblingData.height (a.pathGeometricChart 1 y)) := by
      funext y; exact geometricHeight_neg_one_eq geo _
    rw [e]; exact contDiffAt_heightOfDepth_comp hM (contDiffAt_height_geometricChart hB sch hy) h0 h1
  have e : a.stripHeightPoint j k = fun y => (a.constantData.stripCoord (a.deformationTime + 1) j k y : ℂ) + (a.geometricHeight (-1) (a.pathGeometricChart 1 y) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [stripHeightPoint_re, stripHeightPoint_im]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hn).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hh).mul contDiffAt_const)

theorem eventually_inStrip_and_height_pos_lt_fullWidth {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (gd : ArctanSinhProperties)
    {x : RealFourSpace} (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) {j k : ℤ} (hI : a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) :
    ∀ᶠ y in 𝓝 x, y ∈ chartCuspComplement a.constantData.gluing ∧ a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate y) ∧ 0 < BubblingData.height (a.pathGeometricChart 1 y) ∧
      BubblingData.height (a.pathGeometricChart 1 y) < a.constantData.fullWidth := by
  have ok := hB.1
  have hbe := depth_eq_zero_of_inStrip ok hx.1 hI
  obtain ⟨h0, -, h2, -⟩ := height_geometricChart_one_bounds_of_depth_eq_zero hB sch geo gd hx hbe
  have hZA : chartCuspComplement a.constantData.gluing ∈ 𝓝 x := (contDiffOn_geometricChart_one_and_deck_invariant hB sch).1.mem_nhds hx.1
  have hF := (contDiffAt_re_coord_add_torusLattice ok (a.deformationTime + 1) j k hx.1).continuousAt
  have hA := (contDiffAt_height_geometricChart hB sch hx.1).continuousAt
  have e1 : ∀ᶠ y in 𝓝 x, |((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate y + a.constantData.gluing.torusLattice j k)).re| <
      π / a.constantData.baseData.periodScale (a.deformationTime + 1) - a.constantData.baseData.stripMargin := hF.abs.eventually (eventually_lt_nhds hI)
  have e2 : ∀ᶠ y in 𝓝 x, 0 < BubblingData.height (a.pathGeometricChart 1 y) := hA.eventually (eventually_gt_nhds h0)
  have e3 : ∀ᶠ y in 𝓝 x, BubblingData.height (a.pathGeometricChart 1 y) < a.constantData.fullWidth := hA.eventually (eventually_lt_nhds h2)
  filter_upwards [hZA, e1, e2, e3] with y a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

theorem eventually_defaultRadius_lt_abs_stripCoord_of_not_inStrip {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (gd : ArctanSinhProperties) {x : RealFourSpace} (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing)
    (hn : ∀ j k : ℤ, ¬ a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) :
    ∀ᶠ y in 𝓝 x, y ∈ domainWithoutTube a.constantData.constants a.constantData.gluing ∧ ∀ j k : ℤ, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate y) →
      a.defaultRadius < |a.constantData.stripCoord (a.deformationTime + 1) j k y| := by
  have ok := hB.1
  obtain ⟨hN, -, -, -, hm⟩ := bounds_of_largeParameters hB
  obtain ⟨hl, -⟩ := ok.baseGeometry.length_bounds_and_period (a.deformationTime + 1) (baseDeformationTime_le_add_one a)
  have hmg : 1 ≤ a.constantData.baseData.stripMargin := ok.baseGeometry.threshold_margin_bounds.2.2.1
  have hU : domainWithoutTube a.constantData.constants a.constantData.gluing ∈ 𝓝 x := ok.zero_depth_estimate.1.mem_nhds hx
  have hG := (contDiffAt_re_coord_add_torusLattice ok (a.deformationTime + 1) 0 0 hx.1).continuousAt
  have e1 : ∀ᶠ y in 𝓝 x, |((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate y + a.constantData.gluing.torusLattice 0 0)).re -
      ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice 0 0)).re| < 1 :=
    (hG.sub continuousAt_const).abs.eventually (eventually_lt_nhds (by simp))
  filter_upwards [hU, e1] with y hy hy1
  refine ⟨hy, fun j k hI => ?_⟩
  rw [torusLattice_zero_zero, add_zero, add_zero] at hy1
  have hnx := hn j k
  rw [inStrip_iff, not_lt, coord_add_torusLattice_re ok (baseDeformationTime_le_add_one a) hx.1] at hnx
  have hI' := hI
  rw [inStrip_iff, coord_add_torusLattice_re ok (baseDeformationTime_le_add_one a) hy.1] at hI'
  rw [stripCoord_eq]
  apply lt_abs_arsinhTanHalf gd hl (by linarith) hm
  · rw [coord_add_torusLattice_re ok (baseDeformationTime_le_add_one a) hy.1]
    have := abs_sub_abs_le_abs_sub (((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate x)).re + (2 * j + k) * (a.constantData.baseData.periods (a.deformationTime + 1) 0 1).re)
      (((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate y)).re + (2 * j + k) * (a.constantData.baseData.periods (a.deformationTime + 1) 0 1).re)
    have e : ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate x)).re + (2 * j + k) * (a.constantData.baseData.periods (a.deformationTime + 1) 0 1).re -
        (((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate y)).re + (2 * j + k) * (a.constantData.baseData.periods (a.deformationTime + 1) 0 1).re) =
        -(((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate y)).re - ((a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate x)).re) := by ring
    rw [e, abs_neg] at this
    linarith
  · rw [coord_add_torusLattice_re ok (baseDeformationTime_le_add_one a) hy.1]; linarith

end MonopoleEquations.StripHeightCoordinates
