import MonopoleEquations.GeometricFamilyAssembly.MiddleDomainFaceBounds
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

variable {c : ConstantChoice} {g : GluingData}

theorem constants_pos_and_le_sixteenthRoot (h : ConstantGluingHypotheses c g) : 0 < depthThreshold c.parameters ∧ depthThreshold c.parameters + 1 < c.initialDepth ∧ 1 ≤ c.lengthOffset ∧ 0 ≤ c.terminalDepth ∧
    1000 * (c.lengthOffset + c.initialDepth + c.terminalDepth + 10) ≤ sixteenthRoot g.depth ∧ sixteenthRoot g.depth ≤ g.depth / 1000 ∧ 100 ≤ g.depth / 1000 := by
  have := depthThreshold_pos h; have := h.two_mul_depthThreshold_add_two_le; have := h.two_mul_initialDepth_add_four_le; have := h.four_mul_depthBound_le; have := h.one_le_lengthOffset; have := h.constants_le_sixteenthRoot
  have := h.sixteenthRoot_le_depth; have := h.hundredThousand_le_depth
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem constants_le_depth_and_sixteenthRoot (h : ConstantGluingHypotheses c g) : c.initialDepth ≤ g.depth / 1000 ∧ c.lengthOffset ≤ g.depth / 1000 ∧ c.terminalDepth ≤ g.depth / 1000 ∧
    1000 * c.lengthOffset ≤ sixteenthRoot g.depth ∧ 1000 * c.initialDepth ≤ sixteenthRoot g.depth ∧ 1000 * c.terminalDepth ≤ sixteenthRoot g.depth ∧ 10000 ≤ sixteenthRoot g.depth := by
  obtain ⟨h0, h1, h2, h3, h5, h6, hℓ⟩ := constants_pos_and_le_sixteenthRoot h
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9; linarith

theorem log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := log_two_le_one; push_cast; linarith

theorem fromNormalized_coords_ne_of_mem (h : ConstantGluingHypotheses c g) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) :
    p.1 ≠ 0 ∧ (g.fromNormalized D p).1 ≠ 0 ∧ (g.fromNormalized D p).2 ≠ 0 ∧ (g.fromNormalized D p).2 ≠ 1 := by
  have h1 := h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain D p hp
  obtain ⟨h2, h3, -⟩ := hp
  have := (h.fromNormalizedProperties.bijOn_fromNormalized D).mapsTo (show p ∈ {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} from ⟨h1, h2, h3⟩)
  exact ⟨h1, this⟩

theorem half_depth_le_tubeLogWeight_vertical_faces (h : ConstantGluingHypotheses c g) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hu : g.normalizedTubeChart D p ∈ g.middleDomain) (hr : logNorm p.1 < g.depth / 1000) : g.depth / 2 ≤ tubeLogWeight (depthThreshold c.parameters) D (g.fromNormalized D p) := by
  obtain ⟨hs0, hs01, -, -, -, -, hℓ⟩ := constants_pos_and_le_sixteenthRoot h
  have hs1ℓ := (constants_le_depth_and_sixteenthRoot h).1
  have hp1 := h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain D p hp
  obtain ⟨e1, e2⟩ := logNorm_fromNormalized_vertical g D hD p hp1
  have hv : isVertical D = true := by rcases hD with rfl | rfl | rfl <;> rfl
  rw [tubeLogWeight_of_isVertical _ D hv, e1, e2]
  unfold neckProfileAtZero
  obtain ⟨c0, c2⟩ := middleDomain_bounds_vertical_faces h D hD p hp hu
  have hN := neg_lt_logNorm_fst_of_mem_middleDomain h D p hp hu
  have sep : depthThreshold c.parameters ≤ -logNorm (localCoordAtOne p.2) → -logNorm (transitionAtZero p.2) ≤ 2 := by
    have := h.endDepth_le_two_of_depthThreshold_le D p.2 2 0 (by decide)
    rcases hD with rfl | rfl | rfl <;> simpa [endDepth, isVertical] using this
  by_cases hb : depthThreshold c.parameters ≤ -logNorm (localCoordAtOne p.2)
  · have h0 := h.cutoffProfileProperties.smoothRamp_eq_zero_of_le _ (show -logNorm (transitionAtZero p.2) ≤ 4 by linarith [sep hb])
    have := sub_five_le_smoothRamp h (-logNorm (localCoordAtOne p.2))
    have := smoothRamp_le_of_le (depthThreshold c.parameters) (-logNorm (localCoordAtOne p.2)) (-logNorm (localCoordAtOne p.2)) le_rfl (by linarith)
    linarith
  · push Not at hb
    have := smoothRamp_le_of_le (depthThreshold c.parameters) (-logNorm (localCoordAtOne p.2)) (depthThreshold c.parameters) hb.le hs0.le
    have := (h.cutoffProfileProperties.smoothRamp_nonneg_and_le_max (-logNorm (localCoordAtOne p.2))).1
    have := smoothRamp_le_of_le_of_nonneg h (-logNorm (transitionAtZero p.2)) (2008 / 3 * (g.depth / 1000)) (by linarith) (by positivity)
    linarith

theorem half_depth_le_tubeLogWeight_verticalInvDeck (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hu : g.normalizedTubeChart .verticalInvDeck p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : g.depth / 2 ≤ tubeLogWeight (depthThreshold c.parameters) .verticalInvDeck (g.fromNormalized .verticalInvDeck p) := by
  obtain ⟨hs0, hs01, -, -, -, -, hℓ⟩ := constants_pos_and_le_sixteenthRoot h
  have hs1ℓ := (constants_le_depth_and_sixteenthRoot h).1
  have hp1 := h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain .verticalInvDeck p hp
  obtain ⟨e1, e2⟩ := logNorm_fromNormalized_verticalInvDeck g p hp1
  rw [tubeLogWeight_of_isVertical _ .verticalInvDeck rfl, e1, e2]
  unfold neckProfileAtInfinity
  obtain ⟨c1, c2⟩ := middleDomain_bounds_verticalInvDeck h p hp hu
  have hN := neg_lt_logNorm_fst_of_mem_middleDomain h .verticalInvDeck p hp hu
  have sep : depthThreshold c.parameters ≤ -logNorm (localCoordAtOne p.2) → -logNorm (transitionAtInfinity p.2) ≤ 2 := by
    have := h.endDepth_le_two_of_depthThreshold_le .verticalInvDeck p.2 2 1 (by decide)
    simpa [endDepth, isVertical] using this
  by_cases hb : depthThreshold c.parameters ≤ -logNorm (localCoordAtOne p.2)
  · have h0 := h.cutoffProfileProperties.smoothRamp_eq_zero_of_le _ (show -logNorm (transitionAtInfinity p.2) ≤ 4 by linarith [sep hb])
    have := sub_five_le_smoothRamp h (-logNorm (localCoordAtOne p.2))
    have := smoothRamp_le_of_le (depthThreshold c.parameters) (-logNorm (localCoordAtOne p.2)) (-logNorm (localCoordAtOne p.2)) le_rfl (by linarith)
    linarith
  · push Not at hb
    have := smoothRamp_le_of_le (depthThreshold c.parameters) (-logNorm (localCoordAtOne p.2)) (depthThreshold c.parameters) hb.le hs0.le
    have := (h.cutoffProfileProperties.smoothRamp_nonneg_and_le_max (-logNorm (localCoordAtOne p.2))).1
    have := smoothRamp_le_of_le_of_nonneg h (-logNorm (transitionAtInfinity p.2)) (2008 / 3 * (g.depth / 1000)) (by linarith) (by positivity)
    linarith

theorem half_depth_le_tubeLogWeight_horizontal_faces (h : ConstantGluingHypotheses c g) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hu : g.normalizedTubeChart D p ∈ g.middleDomain) (hr : logNorm p.1 < g.depth / 1000) : g.depth / 2 ≤ tubeLogWeight (depthThreshold c.parameters) D (g.fromNormalized D p) := by
  obtain ⟨hs0, hs01, -, -, -, -, hℓ⟩ := constants_pos_and_le_sixteenthRoot h
  have hs1ℓ := (constants_le_depth_and_sixteenthRoot h).1
  have hp1 := h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain D p hp
  obtain ⟨e1, e2⟩ := logNorm_fromNormalized_horizontal g D hD p hp1
  have hv : isVertical D = false := by rcases hD with rfl | rfl <;> rfl
  rw [tubeLogWeight_of_not_isVertical _ D hv, e1, e2]
  obtain ⟨c0, c1⟩ := middleDomain_bounds_horizontal_faces h D hD p hp hu
  have hN := neg_lt_logNorm_fst_of_mem_middleDomain h D p hp hu
  have := smoothRamp_le_of_le (depthThreshold c.parameters) (2 * logNorm p.2) (670 * (g.depth / 1000)) (by linarith) (by positivity)
  linarith

theorem half_depth_le_tubeLogWeight_horizontalDeck (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hu : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : g.depth / 2 ≤ tubeLogWeight (depthThreshold c.parameters) .horizontalDeck (g.fromNormalized .horizontalDeck p) ∧
      19 / 10 * g.depth ≤ tubeLogWeight (depthThreshold c.parameters) .horizontalDeck (g.fromNormalized .horizontalDeck p) := by
  obtain ⟨hs0, hs01, -, -, -, -, hℓ⟩ := constants_pos_and_le_sixteenthRoot h
  have hs1ℓ := (constants_le_depth_and_sixteenthRoot h).1
  obtain ⟨hp1, -, -, -⟩ := fromNormalized_coords_ne_of_mem h .horizontalDeck p hp
  obtain ⟨hw0, hw1, hpd⟩ := hp
  have hpp := h.cutoffProfileProperties.cutoffOneSub_ne_zero p.2 hw0 hw1
  obtain ⟨e1, e2⟩ := logNorm_fromNormalized_horizontalDeck g p hp1 hpp
  rw [tubeLogWeight_of_not_isVertical _ .horizontalDeck rfl, e1, e2]
  obtain ⟨c0, c1, c2⟩ := middleDomain_bounds_horizontalDeck h p ⟨hw0, hw1, hpd⟩ hu
  have hN := neg_lt_logNorm_fst_of_mem_middleDomain h .horizontalDeck p ⟨hw0, hw1, hpd⟩ hu
  have l1 := (logNorm_cutoffOneSub_near_logNorm_one_sub h p.2 hw0 hw1).1
  have l2 := le_logNorm_one_sub p.2 hw1
  have l3 : -(1001 * (g.depth / 1000)) ≤ min 0 (logNorm (localCoordAtOne p.2)) := le_min (by linarith) (by linarith)
  have l4 : smoothRamp (depthThreshold c.parameters) (2 * logNorm p.2) ≤ 2 * max (logNorm p.2) 0 :=
    smoothRamp_le_of_le _ _ _ (by linarith [le_max_left (logNorm p.2) 0]) (by linarith [le_max_right (logNorm p.2) 0])
  have := log_two_le_one; have := log_four_le_two; have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have := Real.log_pos (by norm_num : (1:ℝ) < 4)
  constructor <;> linarith

theorem half_depth_le_tubeLogWeight_horizontalNeg (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hu : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : g.depth / 2 ≤ tubeLogWeight (depthThreshold c.parameters) .horizontalNeg (g.fromNormalized .horizontalNeg p) := by
  obtain ⟨hs0, hs01, -, -, -, -, hℓ⟩ := constants_pos_and_le_sixteenthRoot h
  have hs1ℓ := (constants_le_depth_and_sixteenthRoot h).1
  obtain ⟨hp1, -, -, -⟩ := fromNormalized_coords_ne_of_mem h .horizontalNeg p hp
  obtain ⟨hw0, hw1, hpd⟩ := hp
  have hi0 : p.2⁻¹ ≠ 0 := inv_ne_zero hw0
  have hi1 : p.2⁻¹ ≠ 1 := by intro e; apply hw1; rw [← inv_inv p.2, e, inv_one]
  have hpp := h.cutoffProfileProperties.cutoffOneSub_ne_zero _ hi0 hi1
  obtain ⟨e1, e2⟩ := logNorm_fromNormalized_horizontalNeg g p hp1 hpp
  rw [tubeLogWeight_of_not_isVertical _ .horizontalNeg rfl, e1, e2]
  obtain ⟨c0, c1, c2⟩ := middleDomain_bounds_horizontalNeg h p ⟨hw0, hw1, hpd⟩ hu
  have hN := neg_lt_logNorm_fst_of_mem_middleDomain h .horizontalNeg p ⟨hw0, hw1, hpd⟩ hu
  have l1 := (logNorm_cutoffOneSub_near_logNorm_one_sub h _ hi0 hi1).2
  have e3 : logNorm (1 - p.2⁻¹) = logNorm (p.2 - 1) - logNorm p.2 := by
    rw [show (1 : ℂ) - p.2⁻¹ = (p.2 - 1) / p.2 by field_simp]
    exact logNorm_div (sub_ne_zero.mpr hw1) hw0
  have l2 := logNorm_sub_one_le p.2
  have l4 : smoothRamp (depthThreshold c.parameters) (2 * logNorm p.2) ≤ 2 * max (logNorm p.2) 0 :=
    smoothRamp_le_of_le _ _ _ (by linarith [le_max_left (logNorm p.2) 0]) (by linarith [le_max_right (logNorm p.2) 0])
  have l5 : max (logNorm p.2) 0 ≤ 335 * (g.depth / 1000) := max_le (by linarith) (by positivity)
  have := log_two_le_one
  rcases le_total 0 (logNorm p.2) with hw | hw
  · rw [max_eq_left hw] at l2 l4 l5; linarith
  · rw [max_eq_right hw] at l2 l4 l5; linarith

theorem fromNormalized_mem_deepLocus_of_le (h : ConstantGluingHypotheses c g) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hr : g.depth / 2 ≤ tubeLogWeight (depthThreshold c.parameters) D (g.fromNormalized D p)) : g.fromNormalized D p ∈ c.deepLocus D := by
  obtain ⟨-, hn1, hn2, hn3⟩ := fromNormalized_coords_ne_of_mem h D p hp
  obtain ⟨-, h1, -, -, h5, h6, hℓ⟩ := constants_pos_and_le_sixteenthRoot h
  refine ⟨hn1, hn2, hn3, ?_⟩
  have := (constants_le_depth_and_sixteenthRoot h).1
  linarith

end MonopoleEquations.GluedDepthEstimates
