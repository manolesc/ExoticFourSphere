import MonopoleEquations.QuotientGluingModel.LevelPathEndpoints
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.LevelConnectingPaths
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

theorem neckProfileAtZero_eq_neg_div_four (P : g.CutoffProfileProperties) {w : ℂ} {K : ℝ} (hK : 5 ≤ K) (hv : logNorm (transitionAtZero w) = -K) (hx : 0 ≤ logNorm (localCoordAtOne w)) :
    neckProfileAtZero w = -K / 4 := by
  unfold neckProfileAtZero; rw [hv, neg_neg, P.smoothRamp_eq_self_of_le K hK, P.smoothRamp_eq_zero_of_le (-logNorm (localCoordAtOne w)) (by linarith)]; ring

theorem neckProfileAtZero_eq_div_four (P : g.CutoffProfileProperties) {w : ℂ} {K : ℝ} (hK : 5 ≤ K) (hx : logNorm (localCoordAtOne w) = -K) (hv : 0 ≤ logNorm (transitionAtZero w)) :
    neckProfileAtZero w = K / 4 := by
  unfold neckProfileAtZero; rw [hx, neg_neg, P.smoothRamp_eq_self_of_le K hK, P.smoothRamp_eq_zero_of_le (-logNorm (transitionAtZero w)) (by linarith)]; ring

theorem neckProfileAtInfinity_eq_div_four (P : g.CutoffProfileProperties) {w : ℂ} {K : ℝ} (hK : 5 ≤ K) (hx : logNorm (localCoordAtOne w) = -K) (hv : 0 ≤ logNorm (transitionAtInfinity w)) :
    neckProfileAtInfinity w = K / 4 := by
  unfold neckProfileAtInfinity; rw [hx, neg_neg, P.smoothRamp_eq_self_of_le K hK, P.smoothRamp_eq_zero_of_le (-logNorm (transitionAtInfinity w)) (by linarith)]; ring

theorem logNorm_ofReal_nonneg_of_one_le_abs {x : ℝ} (h : 1 ≤ |x|) : 0 ≤ logNorm (x : ℂ) := by
  rw [logNorm_ofReal]; exact Real.log_nonneg h

theorem exp_neg_heightUnit_lt_cutoffRadius (P : g.CutoffProfileProperties) : Real.exp (-g.heightUnit) < g.params.cutoffRadius := by
  obtain ⟨h1, h2, h3, h4⟩ := P.tubeRadius_bounds
  have h5 : g.params.cutoffRadius ^ 4 / 1000 ≤ g.params.cutoffRadius := by
    have : g.params.cutoffRadius ^ 4 ≤ g.params.cutoffRadius := by
      have : g.params.cutoffRadius ^ 3 ≤ 1 := pow_le_one₀ h2.le (by linarith)
      nlinarith [pow_succ g.params.cutoffRadius 3]
    linarith
  have e : -g.depth / 1000 = -g.heightUnit := by unfold GluingData.heightUnit; ring
  rw [e] at h4; linarith

theorem two_mul_expHeightScaled_lt_cutoffRadius (P : g.CutoffProfileProperties) {a : ℝ} (ha : a ≤ -2) : 2 * expHeightScaled g a < g.params.cutoffRadius := by
  have hr := hundred_le_heightUnit P
  have h1 : 100 ≤ Real.exp (-g.heightUnit - g.heightUnit * a) := hundred_le_exp_of_le (by nlinarith)
  have h2 : Real.exp (-g.heightUnit) = expHeightScaled g a * Real.exp (-g.heightUnit - g.heightUnit * a) := by
    unfold expHeightScaled; rw [← Real.exp_add]; congr 1; ring
  have h3 := expHeightScaled_pos (g := g) a
  have := exp_neg_heightUnit_lt_cutoffRadius P
  nlinarith

theorem verticalChart_pathInFaceCoords_one_eq (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) (N : g.TubeNeighborProperties) (ha : pathInFaceCoords g 1 ∈ g.normalizedTubeDomain .vertical) :
    g.normalizedTubeChart .vertical (pathInFaceCoords g 1) = g.normalizedTubeChart .horizontalNegDeck (lowerLevelRightPoint g) := by
  have hb := lowerLevelRightPoint_mem_normalizedTubeDomain P N (g := g)
  have hr := hundred_le_heightUnit P
  have z0 : (0 : ℝ) ≤ 1 := zero_le_one
  have o1 : (1 : ℝ) ≤ 1 := le_rfl
  have hV := pathBaseValue_pos_and_abs_le P z0 o1 (g := g)
  have hbd := basePointTwoMulDivTwoAdd_pathBaseValue_bounds P z0 o1 (g := g)
  have hv : transitionAtZero (pathInFaceCoords g 1).2 = ((pathUpperOffsetValue g 1 : ℝ) : ℂ) := transitionAtZero_basePointTwoMulDivTwoAdd hV.2
  have hrV : neckProfileAtZero (pathInFaceCoords g 1).2 = -(g.heightUnit * (36 + 2000 / 3)) / 4 := by
    refine neckProfileAtZero_eq_neg_div_four P (by nlinarith) ?_ ?_
    · rw [hv, pathUpperOffsetValue, logNorm_expHeightScaled]; ring
    · show 0 ≤ logNorm (localCoordAtOne ((basePointTwoMulDivTwoAdd (pathUpperOffsetValue g 1) : ℝ) : ℂ))
      rw [localCoordAtOne_ofReal]; exact logNorm_ofReal_nonneg_of_one_le_abs hbd.2.2.2.2
  refine ((hg.1.tubeOverlapsAtCorners .vertical .horizontalNegDeck (by decide) _ ha.2.2 _ hb.2.2).2 (Or.inr ?_))
  show IsCornerInfinityZero (g.fromNormalized .horizontalNegDeck (lowerLevelRightPoint g)) (g.fromNormalized .vertical (pathInFaceCoords g 1))
  constructor
  · have e1 : (g.fromNormalized .vertical (pathInFaceCoords g 1)).1 =
        ((expHeightScaled g (27 * 1) * Real.exp (-g.depth / 2 - neckProfileAtZero (pathInFaceCoords g 1).2) : ℝ) : ℂ) := by
      show (pathInFaceCoords g 1).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (pathInFaceCoords g 1).2) : ℝ) : ℂ) = _
      simp [pathInFaceCoords]
    rw [e1]
    show _ = -((lowerLevelBaseCoord g : ℝ) : ℂ)⁻¹
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg]
    congr 1
    rw [hrV, depth_eq_thousand_mul_heightUnit, lowerLevelBaseCoord, inv_neg, neg_neg]
    unfold expHeightScaled; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  · show transitionAtZero (pathInFaceCoords g 1).2 = -((1 * (g.expNegDepth : ℂ)) * ((lowerLevelBaseCoord g : ℝ) : ℂ))
    rw [hv]
    have : pathUpperOffsetValue g 1 = -(g.expNegDepth * lowerLevelBaseCoord g) := by
      unfold pathUpperOffsetValue lowerLevelBaseCoord expHeightScaled GluingData.expNegDepth; rw [depth_eq_thousand_mul_heightUnit, mul_neg, neg_neg, ← Real.exp_add]; congr 1; ring
    rw [this]; push_cast; ring

theorem verticalInvChart_pathNormalizedCoords_zero_eq (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) (N : g.TubeNeighborProperties) (ha : pathNormalizedCoords g 0 ∈ g.normalizedTubeDomain .verticalInv) :
    g.normalizedTubeChart .verticalInv (pathNormalizedCoords g 0) = g.normalizedTubeChart .horizontal (lowerLevelLeftPoint g) := by
  have hb := lowerLevelLeftPoint_mem_normalizedTubeDomain P N (g := g)
  have hr := hundred_le_heightUnit P
  have z0 : (0 : ℝ) ≤ 0 := le_rfl
  have o1 : (0 : ℝ) ≤ 1 := zero_le_one
  have hV := negBaseValueAlongPath_pos_and_abs_neg_le P z0 o1 (g := g)
  have hbd := basePointTwoMulDivTwoAdd_neg_negBaseValueAlongPath_bounds P z0 o1 (g := g)
  have hv : transitionAtZero (pathNormalizedCoords g 0).2 = ((-negBaseValueAlongPath g 0 : ℝ) : ℂ) := transitionAtZero_basePointTwoMulDivTwoAdd hV.2
  have hrV : neckProfileAtZero (pathNormalizedCoords g 0).2 = -(g.heightUnit * (36 + 2000 / 3)) / 4 := by
    refine neckProfileAtZero_eq_neg_div_four P (by nlinarith) ?_ ?_
    · rw [hv, negBaseValueAlongPath, logNorm_neg_expHeightScaled]; ring
    · show 0 ≤ logNorm (localCoordAtOne ((basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g 0) : ℝ) : ℂ))
      rw [localCoordAtOne_ofReal]; exact logNorm_ofReal_nonneg_of_one_le_abs hbd.2.2.2.2
  refine ((hg.1.tubeOverlapsAtCorners .verticalInv .horizontal (by decide) _ ha.2.2 _ hb.2.2).2 (Or.inr ?_))
  show IsCornerInfinityZero (g.fromNormalized .horizontal (lowerLevelLeftPoint g)) (g.fromNormalized .verticalInv (pathNormalizedCoords g 0))
  constructor
  · have e1 : (g.fromNormalized .verticalInv (pathNormalizedCoords g 0)).1 =
        ((expHeightScaled g (27 - 27 * 0) * Real.exp (-g.depth / 2 - neckProfileAtZero (pathNormalizedCoords g 0).2) : ℝ) : ℂ) := by
      show (pathNormalizedCoords g 0).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (pathNormalizedCoords g 0).2) : ℝ) : ℂ) = _
      simp [pathNormalizedCoords]
    rw [e1]
    show _ = -((lowerLevelBaseCoord g : ℝ) : ℂ)⁻¹
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg]
    congr 1
    rw [hrV, depth_eq_thousand_mul_heightUnit, lowerLevelBaseCoord, inv_neg, neg_neg]
    unfold expHeightScaled; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  · show transitionAtZero (pathNormalizedCoords g 0).2 = -((-1 * (g.expNegDepth : ℂ)) * ((lowerLevelBaseCoord g : ℝ) : ℂ))
    rw [hv]
    have : negBaseValueAlongPath g 0 = -(g.expNegDepth * lowerLevelBaseCoord g) := by
      unfold negBaseValueAlongPath lowerLevelBaseCoord expHeightScaled GluingData.expNegDepth; rw [depth_eq_thousand_mul_heightUnit, mul_neg, neg_neg, ← Real.exp_add]; congr 1; ring
    rw [this]; push_cast; ring

theorem verticalInvChart_facePath_one_eq (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) (N : g.TubeNeighborProperties) (ha : facePath g 1 ∈ g.normalizedTubeDomain .verticalInv) :
    g.normalizedTubeChart .verticalInv (facePath g 1) = g.normalizedTubeChart .verticalInvDeck (upperLevelLeftPoint g) := by
  have hb := upperLevelLeftPoint_mem_normalizedTubeDomain P N (g := g)
  have hr := hundred_le_heightUnit P
  have z0 : (0 : ℝ) ≤ 1 := zero_le_one
  have o1 : (1 : ℝ) ≤ 1 := le_rfl
  have hA3 := pathBaseValue_mem_Ioc P z0 o1 (g := g)
  have hb3 := basePointTwoAddDivTwoSub_pathBaseValue_bounds P z0 o1 (g := g)
  have hA1 := upperLevelExpHeight_pos_and_le P (g := g)
  have hb1 := basePointTwoAddDivTwoSub_bounds hA1.1 hA1.2
  have hx3 : localCoordAtOne (facePath g 1).2 = ((pathLowerOffsetValue g 1 : ℝ) : ℂ) := localCoordAtOne_basePointTwoAddDivTwoSub (by rw [abs_of_pos hA3.1]; exact hA3.2)
  have hx1 : localCoordAtOne (upperLevelLeftPoint g).2 = ((upperLevelExpHeight g : ℝ) : ℂ) := localCoordAtOne_basePointTwoAddDivTwoSub (by rw [abs_of_pos hA1.1]; exact hA1.2)
  have hrV : neckProfileAtZero (facePath g 1).2 = g.heightUnit * (36 + 2000 / 3) / 4 := by
    refine neckProfileAtZero_eq_div_four P (by nlinarith) ?_ ?_
    · rw [hx3, pathLowerOffsetValue, logNorm_expHeightScaled]; ring
    · show 0 ≤ logNorm (transitionAtZero ((basePointTwoAddDivTwoSub (pathLowerOffsetValue g 1) : ℝ) : ℂ))
      rw [transitionAtZero_ofReal]; exact logNorm_ofReal_nonneg_of_one_le_abs hb3.2.2.2.1
  have hr45 : neckProfileAtInfinity (upperLevelLeftPoint g).2 = g.heightUnit * (2000 / 3 - 72) / 4 := by
    refine neckProfileAtInfinity_eq_div_four P (by nlinarith) ?_ ?_
    · rw [hx1, upperLevelExpHeight, logNorm_expHeightScaled]; ring
    · show 0 ≤ logNorm (transitionAtInfinity ((basePointTwoAddDivTwoSub (upperLevelExpHeight g) : ℝ) : ℂ))
      rw [transitionAtInfinity_ofReal]; exact logNorm_ofReal_nonneg_of_one_le_abs hb1.2.2.2.2
  refine ((hg.1.tubeOverlapsAtCorners .verticalInv .verticalInvDeck (by decide) _ ha.2.2 _ hb.2.2).2 (Or.inr ?_))
  show IsCornerIndexTwo g.params (g.fromNormalized .verticalInvDeck (upperLevelLeftPoint g)) (g.fromNormalized .verticalInv (facePath g 1))
  have e1 : (g.fromNormalized .verticalInv (facePath g 1)).1 =
      ((-expHeightScaled g (27 * 1) * Real.exp (-g.depth / 2 - neckProfileAtZero (facePath g 1).2) : ℝ) : ℂ) := by
    show (facePath g 1).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (facePath g 1).2) : ℝ) : ℂ) = _
    simp [facePath]
  have e2 : (g.fromNormalized .verticalInvDeck (upperLevelLeftPoint g)).1 = ((-Real.exp (-g.depth / 2 - neckProfileAtInfinity (upperLevelLeftPoint g).2) : ℝ) : ℂ) := by
    show (upperLevelLeftPoint g).1 * ((Real.exp (-g.depth / 2 - neckProfileAtInfinity (upperLevelLeftPoint g).2) : ℝ) : ℂ) = _
    simp [upperLevelLeftPoint]
  have key : -Real.exp (-g.depth / 2 - neckProfileAtInfinity (upperLevelLeftPoint g).2) = -expHeightScaled g (27 * 1) * Real.exp (-g.depth / 2 - neckProfileAtZero (facePath g 1).2) := by
    rw [hrV, hr45, depth_eq_thousand_mul_heightUnit]; unfold expHeightScaled; rw [neg_mul, ← Real.exp_add]; congr 2; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ‖((basePointTwoAddDivTwoSub (upperLevelExpHeight g) : ℝ) : ℂ) - 1‖ < g.params.cutoffRadius
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt hb1.2.2.1 (two_mul_expHeightScaled_lt_cutoffRadius P (by norm_num))
  · show ‖((basePointTwoAddDivTwoSub (pathLowerOffsetValue g 1) : ℝ) : ℂ) - 1‖ < g.params.cutoffRadius
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt hb3.2.2.1 (two_mul_expHeightScaled_lt_cutoffRadius P (by norm_num))
  · rw [e1, e2, key]
  · show localCoordAtOne (upperLevelLeftPoint g).2 * localCoordAtOne (facePath g 1).2 = (g.fromNormalized .verticalInvDeck (upperLevelLeftPoint g)).1 ^ 2
    rw [hx1, hx3, e2, ← Complex.ofReal_mul, ← Complex.ofReal_pow]
    congr 1
    rw [hr45, depth_eq_thousand_mul_heightUnit, neg_sq, ← Real.exp_nat_mul]
    unfold upperLevelExpHeight pathLowerOffsetValue expHeightScaled; rw [← Real.exp_add]; congr 1; push_cast; ring

end MonopoleEquations.LevelConnectingPaths
