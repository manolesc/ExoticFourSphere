import MonopoleEquations.CollarDepthCharts.GeometricChartGluingRegion
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GeometricChartDepth
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hH : CollarHeightSpec)
  (hN : LargeParameterInequalities a.constantData.constants.lengthOffset a.constantData.kappa a.boundConstant C₁ a.constantData.gluing.depth)
include ok hS hH hN

theorem abs_bound_of_isFoldRelated {x x' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx' : x' ∈ a.domainAwayFromTube) (hF : IsFoldRelated a.constantData.gluing x x') :
    |x 0| < collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) := by
  have h0 : x' 0 = -x 0 := by
    have := congrArg Complex.re hF.1
    simpa [realFourSpaceToComplexPair] using this
  have h2 := hx'.1.2.1
  rw [h0] at h2
  exact abs_lt.mpr ⟨hx.1.2.1, by linarith⟩

theorem shiftedHeight_gt_and_height_gt_of_isFoldRelated (s : ℝ) {x x' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx' : x' ∈ a.domainAwayFromTube) (hF : IsFoldRelated a.constantData.gluing x x') :
    9 / 20 * a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) < a.constantData.shiftedHeight (a.pathGeometricChart s x) ∧ a.depth / 10 ≤ logConformalFactor a.constantData.constants a.constantData.gluing x ∧
    9 / 20 * widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) - a.constantData.gluing.depth / 4 < BubblingData.height (a.pathGeometricChart s x) := by
  obtain ⟨h1, h2, hy⟩ := kappa_bounds_and_widthExponent_nonneg ok hS hN s
  have hD := ok.depth_estimate
  obtain ⟨hHp, hHl, hHr, hML, -, -⟩ := collarHeight_half_invTubeRadius_bounds ok hS hH hN
  have hL : 1 < a.constantData.gluing.depth := hN.1
  have hMLpos : 0 < lengthScale a.constantData.constants a.constantData.gluing.depth := by linarith
  have hxZ : x ∈ chartCuspComplement a.constantData.gluing := hx.1.1
  have habs := abs_bound_of_isFoldRelated ok hS hH hN hx hx' hF
  have hmid := add_geometricDepth_add_half_eq_widthScale_mul (S := a.stepFunctions) hD h1 h2 hy hxZ (abs_div_lengthScale_le_of_abs_lt ok hS hH hN (habs.trans hHl))
  have hq : x 0 / lengthScale a.constantData.constants a.constantData.gluing.depth < 1 / 20 := by
    rw [div_lt_iff₀ hMLpos]; have := le_abs_self (x 0); linarith
  have hMW := lengthScale_le_widthScale hD a.stepFunctions h1 h2 hy hxZ (be := a.constantData.baseData.depth)
  have hMWpos : 0 < widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) := by linarith
  have hm := mul_lt_mul_of_pos_left (show (9 / 20 : ℝ) < 1 / 2 - x 0 / lengthScale a.constantData.constants a.constantData.gluing.depth by linarith) hMWpos
  have hh0 := ok.lowest_order_estimate.2.2.2 (secondComplexCoordinate x) hxZ
  have hbe0 := hh0.2.1
  have hbe1 := hh0.2.2.1
  have hDD := hh0.2.2.2.1
  unfold heightExcess at hDD
  refine ⟨?_, ?_, ?_⟩
  · rw [shiftedHeight_geometricChart, widthAt_geometricChart, hmid]; linarith
  · change a.constantData.gluing.depth / 10 ≤ piecewiseDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate x) - x 0
    have h6 := hN.2.2.2.2.2.2.1
    have := le_abs_self (x 0)
    linarith
  · rw [height_geometricChart]; linarith

theorem secondComplexCoord_ne_of_isFoldRelated {x x' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx' : x' ∈ a.domainAwayFromTube) (hF : IsFoldRelated a.constantData.gluing x x') :
    ∀ θ n j k, |n| ≤ 1 → secondComplexCoordinate x ≠ a.collar.collarMap (θ, n) + a.constantData.gluing.torusLattice j k := by
  obtain ⟨hHp, hHl, hHr, hML, hcont, hodd⟩ := collarHeight_half_invTubeRadius_bounds ok hS hH hN
  have habs := abs_bound_of_isFoldRelated ok hS hH hN hx hx' hF
  intro θ n j k hn heq
  have hmem : x 0 ∈ Ioo (collarHeight a.constantData.constants a.constantData.gluing.depth (-(TubeModelGeometry.invTubeRadius / 2))) (collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2)) := by
    rw [hodd]; exact ⟨hx.1.2.1, (le_abs_self _).trans_lt habs⟩
  obtain ⟨h, ⟨hl, hr⟩, hHh⟩ := intermediate_value_Ioo (show -(TubeModelGeometry.invTubeRadius / 2) ≤ TubeModelGeometry.invTubeRadius / 2 by norm_num [TubeModelGeometry.invTubeRadius])
    hcont.continuousOn hmem
  set yv : RealFourSpace := WithLp.toLp 2 ![n, θ, h, x 1] with hyv
  have hr0 : TubeModelGeometry.invTubeRadius / 2 = 1 / 2000 := by norm_num [TubeModelGeometry.invTubeRadius]
  have hTP : yv ∈ prongChartDomain := by
    show |yv 0| < 10 ∧ -(TubeModelGeometry.invTubeRadius / 2) < yv 2 ∧ yv 2 < 10
    simp only [hyv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by linarith, hl, by linarith⟩
  have hrel : IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart yv) x := by
    left
    refine ⟨j, k, 0, ?_⟩
    have ht : realFourSpaceToComplexPair (a.collar.collarChart yv) = ((collarHeight a.constantData.constants a.constantData.gluing.depth h : ℂ) + (x 1 : ℂ) * Complex.I, a.collar.collarMap (θ, n)) := by
      simp only [ExtendedCollar.collarChart]; rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, ok.isAdaptedExtendedCollar.1]; simp [hyv]
    rw [ht]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [realFourSpaceToComplexPair, hHh]
    · simp [realFourSpaceToComplexPair]
    · simp only [Int.cast_zero, zero_mul, add_zero]; exact heq
  have h3 := hx.2 yv hTP hrel
  have hrr : evenCoordsNorm yv ≤ |n| + |h| := by
    have := Complex.norm_le_abs_re_add_abs_im (TubeModelGeometry.evenCoordsToComplex yv)
    simpa [evenCoordsNorm, TubeModelGeometry.evenCoordsToComplex, hyv] using this
  have : |h| < 1 / 2000 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith
end
end MonopoleEquations.GeometricChartDepth
