import MonopoleEquations.TimeFunctionCharts.StripCutoffValues
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter
noncomputable section
namespace MonopoleEquations.StripHeightCoordinates
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem fullWidth_eq (a : DeformationData) : a.constantData.fullWidth = 2 * a.depth + 2 * a.lengthOffset := rfl

theorem bounds_of_largeParameters {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) :
    12 ≤ a.defaultRadius ∧ 1 ≤ a.depth ∧ a.depth ^ (1 / 2 : ℝ) ≤ a.depth / 10 ^ 7 ∧
      π * Real.exp a.defaultRadius * (a.lengthOffset + a.depth ^ (1 / 2 : ℝ)) < a.constantData.fullWidth ∧
      a.constantData.baseData.periodScale (a.deformationTime + 1) * (a.constantData.baseData.stripMargin + 1) ≤ Real.exp (-a.defaultRadius) := by
  obtain ⟨ok, -, hN, hL, -, -, hpq⟩ := hB
  obtain ⟨hCB, -, hC, hC1, hR, -, -, hA, hk0, hk⟩ := ok.constant_bounds
  have p1 := hpq (1 / 2) 1 (by norm_num)
  have p0 := hpq 0 1 (by norm_num)
  rw [Real.rpow_one] at p1
  rw [Real.rpow_zero, mul_one, Real.rpow_one] at p0
  set E := Real.exp (a.constant * (a.capRadius + 8) + 30) with hEdef
  have hCR : 0 ≤ a.constant * (a.capRadius + 8) := by positivity
  have hE : 31 ≤ E := by have := Real.add_one_le_exp (a.constant * (a.capRadius + 8) + 30); linarith
  have hKB : a.dominatingConstant C₁ = (a.lengthOffset + a.boundConstant + C₁ + 1) * (Real.exp a.defaultRadius * E) := by
    unfold DeformationData.dominatingConstant; rw [hEdef, ← Real.exp_add]; ring_nf
  have eN : 1 ≤ Real.exp a.defaultRadius := Real.one_le_exp (by linarith)
  have kb1 : 4 * Real.exp a.defaultRadius * (a.lengthOffset + 1) ≤ a.dominatingConstant C₁ := by
    rw [hKB]
    have := mul_le_mul (show a.lengthOffset + 1 ≤ a.lengthOffset + a.boundConstant + C₁ + 1 by linarith)
      (show Real.exp a.defaultRadius * 4 ≤ Real.exp a.defaultRadius * E by nlinarith) (by positivity) (by linarith)
    linarith
  have kb2 : (a.boundConstant + 1) * Real.exp a.defaultRadius ≤ a.dominatingConstant C₁ := by
    rw [hKB]
    have := mul_le_mul (show a.boundConstant + 1 ≤ a.lengthOffset + a.boundConstant + C₁ + 1 by linarith)
      (show Real.exp a.defaultRadius * 1 ≤ Real.exp a.defaultRadius * E by nlinarith) (by positivity) (by linarith)
    linarith
  set s := a.depth ^ (1 / 2 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hL (by norm_num)
  have hkL : a.constantData.kappa * a.depth ≤ a.depth / 10 ^ 8 := by
    have : a.constantData.kappa * a.depth ≤ 1 / 10 ^ 8 * a.depth := mul_le_mul_of_nonneg_right hk (by linarith)
    linarith
  have hKB1 : 1 ≤ a.dominatingConstant C₁ := by nlinarith
  refine ⟨hN, hL, ?_, ?_, ?_⟩
  · have : s ≤ a.dominatingConstant C₁ * s := le_mul_of_one_le_left (by linarith) hKB1
    linarith
  · have t1 : a.lengthOffset + s ≤ (a.lengthOffset + 1) * s := by nlinarith
    have t2 : π * Real.exp a.defaultRadius ≤ 4 * Real.exp a.defaultRadius :=
      mul_le_mul_of_nonneg_right Real.pi_le_four (Real.exp_pos _).le
    have t3 : π * Real.exp a.defaultRadius * (a.lengthOffset + s) ≤ 4 * Real.exp a.defaultRadius * ((a.lengthOffset + 1) * s) :=
      mul_le_mul t2 t1 (by linarith) (by positivity)
    have hdom : 4 * Real.exp a.defaultRadius * ((a.lengthOffset + 1) * s) ≤ a.dominatingConstant C₁ * s := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right kb1 (by linarith)
    rw [fullWidth_eq]
    linarith
  · have hmg : a.constantData.baseData.stripMargin ≤ a.boundConstant := ok.baseGeometry.threshold_margin_bounds.2.2.2
    have hell : a.constantData.baseData.periodScale (a.deformationTime + 1) = (a.depth ^ 3)⁻¹ := ok.baseGeometry.antitoneOn_length.2.2
    have hL3 : a.depth ≤ a.depth ^ 3 := le_self_pow₀ hL (by norm_num)
    have h1 : (a.constantData.baseData.stripMargin + 1) * Real.exp a.defaultRadius ≤ a.depth ^ 3 := by
      have : (a.constantData.baseData.stripMargin + 1) * Real.exp a.defaultRadius ≤ (a.boundConstant + 1) * Real.exp a.defaultRadius :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      linarith
    have hL3p : 0 < a.depth ^ 3 := by positivity
    rw [hell, inv_mul_le_iff₀ hL3p]
    have e : Real.exp (-a.defaultRadius) * Real.exp a.defaultRadius = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-a.defaultRadius)]

theorem height_geometricChart_one_bounds_of_depth_eq_zero {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (gd : ArctanSinhProperties)
    {x : RealFourSpace} (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) (hbe : a.constantData.baseData.depth (secondComplexCoordinate x) = 0) :
    0 < BubblingData.height (a.pathGeometricChart 1 x) ∧ BubblingData.height (a.pathGeometricChart 1 x) < a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π) ∧
      BubblingData.height (a.pathGeometricChart 1 x) < a.constantData.fullWidth ∧ 0 < a.constantData.fullWidth := by
  have ok := hB.1
  obtain ⟨pp1, -, -⟩ := widthParameter_one_and_foldValue_one sch
  have hL : 1 ≤ a.depth := hB.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hA, -, -⟩ := ok.constant_bounds
  have hA' : (1 : ℝ) ≤ a.lengthOffset := hA
  have g7 := geo.2.2.2.2.2.2.1
  obtain ⟨-, -, gbe, -, -, gh, gt, -⟩ := g7 1 x hx.1
  have hlam : 0 < logConformalFactor a.constantData.constants a.constantData.gluing x := by
    have h1 : sixteenthRoot a.constantData.gluing.depth < logConformalFactor a.constantData.constants a.constantData.gluing x := hx.2.2
    have h2 : 0 ≤ sixteenthRoot a.constantData.gluing.depth := Real.rpow_nonneg (by change 0 ≤ a.depth; linarith) _
    linarith
  have hpos : 0 < BubblingData.height (a.pathGeometricChart 1 x) := by
    have := (gt 0 (div_nonneg (by linarith) (by norm_num))).1 hlam
    linarith
  have hML : 0 < a.constantData.fullWidth := by rw [fullWidth_eq]; linarith
  have hgd := gd.2.2.1
  have hHH : collarHeight a.constantData.constants a.depth (-(TubeModelGeometry.invTubeRadius / 2)) = -collarHeight a.constantData.constants a.depth (TubeModelGeometry.invTubeRadius / 2) := by
    unfold collarHeight; rw [(hgd (TubeModelGeometry.invTubeRadius / 2)).1]; ring
  have hx0 : -collarHeight a.constantData.constants a.depth (TubeModelGeometry.invTubeRadius / 2) < x 0 := hx.2.1
  obtain ⟨i1, i2⟩ := gh (-(TubeModelGeometry.invTubeRadius / 2)) (by rw [abs_le]; constructor <;> norm_num [TubeModelGeometry.invTubeRadius])
  have hXX : a.constantData.shiftedHeight (a.pathGeometricChart 1 x) = BubblingData.height (a.pathGeometricChart 1 x) := by
    unfold BubblingData.shiftedHeight; rw [gbe, hbe]; ring
  rw [pp1, widthAt_neg_one geo, hXX] at i1 i2
  have n1 : ¬ (a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π) < BubblingData.height (a.pathGeometricChart 1 x)) := by
    intro h; have := i1.2 h; rw [hHH] at this; linarith
  have n2 : BubblingData.height (a.pathGeometricChart 1 x) ≠ a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π) := by
    intro h; have := i2.2 h; rw [hHH] at this; linarith
  have hlt := lt_of_le_of_ne (not_lt.1 n1) n2
  have hp := Real.pi_pos
  have hb := (hgd (-(TubeModelGeometry.invTubeRadius / 2))).2.1
  have hb2 : 1 / 2 - TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π < 1 := by
    have : -(π / 2) < TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) := (abs_lt.1 hb).1
    have : -(1 / 2) < TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π := by
      rw [lt_div_iff₀ hp]; linarith
    linarith
  refine ⟨hpos, hlt, ?_, hML⟩
  have : a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π) < a.constantData.fullWidth * 1 := mul_lt_mul_of_pos_left hb2 hML
  linarith

theorem geometricHeight_gt_and_height_eq_of_depth_eq_zero {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (gd : ArctanSinhProperties)
    {x : RealFourSpace} (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) (hbe : a.constantData.baseData.depth (secondComplexCoordinate x) = 0) :
    -(TubeModelGeometry.invTubeRadius / 2) < a.geometricHeight (-1) (a.pathGeometricChart 1 x) ∧
      BubblingData.height (a.pathGeometricChart 1 x) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (a.geometricHeight (-1) (a.pathGeometricChart 1 x)) / π) := by
  obtain ⟨h0, h1, h2, hM⟩ := height_geometricChart_one_bounds_of_depth_eq_zero hB sch geo gd hx hbe
  rw [geometricHeight_neg_one_eq geo]
  exact ⟨lt_heightOfDepth gd hM h0 h2 h1, eq_mul_sub_arctanSinh_heightOfDepth gd hM h0 h2⟩

theorem defaultRadius_le_geometricHeight_of_logConformalFactor_le {a : DeformationData} {C₁ : ℝ} (hB : LargeParameters a C₁) (sch : ScheduleProperties a) (geo : GeometricProperties a) (gd : ArctanSinhProperties)
    {x : RealFourSpace} (hx : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) (hbe : a.constantData.baseData.depth (secondComplexCoordinate x) = 0)
    (hl : logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth ^ (1 / 2 : ℝ)) : a.defaultRadius ≤ a.geometricHeight (-1) (a.pathGeometricChart 1 x) := by
  obtain ⟨hN, hL, hsq, hπ, -⟩ := bounds_of_largeParameters hB
  obtain ⟨h0, -, h2, hM⟩ := height_geometricChart_one_bounds_of_depth_eq_zero hB sch geo gd hx hbe
  obtain ⟨-, e⟩ := geometricHeight_gt_and_height_eq_of_depth_eq_zero hB sch geo gd hx hbe
  have g7 := geo.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, g8⟩ := g7 1 x hx.1
  have hah : BubblingData.height (a.pathGeometricChart 1 x) = a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x := g8 (by linarith)
  set h := a.geometricHeight (-1) (a.pathGeometricChart 1 x)
  by_contra hc
  push Not at hc
  obtain ⟨-, mono, H, -⟩ := gd
  have he := ((H a.defaultRadius).2.2.2.2 (by linarith)).1
  have hgm : TubeModelGeometry.arctanSinh h ≤ TubeModelGeometry.arctanSinh a.defaultRadius := mono.monotone hc.le
  have hp := Real.pi_pos
  have k1 : a.constantData.fullWidth * Real.exp (-a.defaultRadius) ≤ π * BubblingData.height (a.pathGeometricChart 1 x) := by
    have : BubblingData.height (a.pathGeometricChart 1 x) * π = a.constantData.fullWidth * (π / 2 - TubeModelGeometry.arctanSinh h) := by rw [e]; field_simp
    have : a.constantData.fullWidth * Real.exp (-a.defaultRadius) ≤ a.constantData.fullWidth * (π / 2 - TubeModelGeometry.arctanSinh h) :=
      mul_le_mul_of_nonneg_left (by linarith) hM.le
    linarith
  have k2 : π * BubblingData.height (a.pathGeometricChart 1 x) * Real.exp a.defaultRadius < a.constantData.fullWidth := by
    have : π * BubblingData.height (a.pathGeometricChart 1 x) * Real.exp a.defaultRadius ≤ π * Real.exp a.defaultRadius * (a.lengthOffset + a.depth ^ (1 / 2 : ℝ)) := by
      rw [hah]
      have : a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.lengthOffset + a.depth ^ (1 / 2 : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left this (mul_pos hp (Real.exp_pos a.defaultRadius)).le
      linarith
    linarith
  have e2 : Real.exp (-a.defaultRadius) * Real.exp a.defaultRadius = 1 := by rw [← Real.exp_add]; simp
  have : a.constantData.fullWidth * Real.exp (-a.defaultRadius) * Real.exp a.defaultRadius ≤ π * BubblingData.height (a.pathGeometricChart 1 x) * Real.exp a.defaultRadius :=
    mul_le_mul_of_nonneg_right k1 (Real.exp_pos _).le
  rw [mul_assoc, e2, mul_one] at this
  linarith

end MonopoleEquations.StripHeightCoordinates
