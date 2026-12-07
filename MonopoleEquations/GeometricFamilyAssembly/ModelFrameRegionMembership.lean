import MonopoleEquations.GeometricFamilyAssembly.DepthOnGluingCharts
import MonopoleEquations.GeometricFamilyAssembly.ModelFrameRegionDepthBounds
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

variable {c : ConstantChoice} {g : GluingData}

theorem mem_modelFrameRegion_iff (u : ComplexTwoSpace) : u ∈ modelFrameRegion c g 2 (2 / 5) ↔ u ∈ g.middleDomain ∧
    (c.depth .horizontalNeg u ≤ 5 / 4 * g.depth ∧ c.depth .horizontalDeck u ≤ 5 / 4 * g.depth) ∧ c.depth .horizontalDeck u < 2 * sixteenthRoot g.depth ∧
    (c.depth .horizontalNeg u < 2 * sixteenthRoot g.depth ∨ 2 / 5 * g.depth < c.depth .verticalDeck u + c.depth .verticalInvDeck u) := Iff.rfl

theorem logNorm_localCoordAtOne_conj (w : ℂ) : logNorm (localCoordAtOne (conj w)) = logNorm (localCoordAtOne w) := by
  have : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by simp [localCoordAtOne, map_div₀, map_ofNat]
  rw [this, logNorm_conj]

theorem logNorm_transitionAtInfinity_one_sub_inv (w : ℂ) (hw : w ≠ 0) : logNorm (transitionAtInfinity (1 - w⁻¹)) = logNorm (transitionAtZero w) := by
  by_cases h2 : w = 2
  · subst h2; norm_num [transitionAtInfinity, transitionAtZero, logNorm]
  have h2' : (2 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  have h2'' : w - 2 ≠ 0 := sub_ne_zero.mpr h2
  have : transitionAtInfinity (1 - w⁻¹) = -transitionAtZero w := by
    simp only [transitionAtInfinity, transitionAtZero]
    rw [show 2 * (1 - w⁻¹) - 1 = (w - 2) / w by field_simp; ring]
    rw [show (2 : ℂ) - w = -(w - 2) by ring]
    field_simp
  rw [this, logNorm_neg]

theorem sixteenthRoot_bounds (h : ConstantGluingHypotheses c g) : 0 < sixteenthRoot g.depth ∧ 2 * sixteenthRoot g.depth ≤ 5 / 4 * g.depth ∧ 2 * sixteenthRoot g.depth < g.depth / 2 ∧
    2 / 5 * g.depth < g.depth / 2 ∧ 0 < g.depth := by
  obtain ⟨-, -, -, -, h5, h6, hℓ⟩ := constants_pos_and_le_sixteenthRoot h
  have := (constants_le_depth_and_sixteenthRoot h).2.2.2.2.2.2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem smoothRamp_firstScale_nonneg (h : ConstantGluingHypotheses c g) (s : ℝ) : 0 ≤ smoothRamp c.initialDepth s := smoothRamp_nonneg _ _ (by linarith [(constants_pos_and_le_sixteenthRoot h).2.1, (constants_pos_and_le_sixteenthRoot h).1])

theorem mem_modelFrameRegion_iff_horizontalGluingMap (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : horizontalGluingMap p ∈ g.normalizedTubeDomain .horizontalNegDeck)
    (hu : g.normalizedTubeChart .horizontal p ∈ g.middleDomain) (hu' : g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) ∈ g.middleDomain) (hr : logNorm p.1 < g.depth / 1000) :
    g.normalizedTubeChart .horizontal p ∈ modelFrameRegion c g 2 (2 / 5) ↔ g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) ∈ modelFrameRegion c g 2 (2 / 5) := by
  have hN := neg_lt_logNorm_fst_of_mem_middleDomain h .horizontal p hp hu
  have hr' : logNorm (horizontalGluingMap p).1 < g.depth / 1000 := by simp only [horizontalGluingMap, logNorm_neg, logNorm_inv, logNorm_conj]; linarith
  obtain ⟨a1, a2, a3⟩ := depths_on_horizontal_chart h p hp hu hr
  obtain ⟨b1, b2, b3, b4⟩ := depths_on_horizontalNegDeck_chart h _ hp' hu' hr'
  have e : (horizontalGluingMap p).2 = conj p.2 := rfl
  rw [e, logNorm_localCoordAtOne_conj] at b4
  have := smoothRamp_firstScale_nonneg h (-logNorm (localCoordAtOne p.2)); obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  rw [mem_modelFrameRegion_iff, mem_modelFrameRegion_iff, a1, a2, a3, b1, b2, b3, b4]
  constructor
  · rintro ⟨-, -, h2, -⟩; exact ⟨hu', ⟨by linarith, by linarith⟩, by linarith, Or.inl h2⟩
  · rintro ⟨-, -, -, h2 | h2⟩
    · exact ⟨hu, ⟨by linarith, by linarith⟩, h2, Or.inl (by linarith)⟩
    · linarith

theorem mem_modelFrameRegion_iff_verticalGluingMap (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hp' : verticalGluingMap p ∈ g.normalizedTubeDomain .vertical)
    (hu : g.normalizedTubeChart .verticalInvDeck p ∈ g.middleDomain) (hu' : g.normalizedTubeChart .vertical (verticalGluingMap p) ∈ g.middleDomain) (hr : logNorm p.1 < g.depth / 1000) :
    g.normalizedTubeChart .verticalInvDeck p ∈ modelFrameRegion c g 2 (2 / 5) ↔ g.normalizedTubeChart .vertical (verticalGluingMap p) ∈ modelFrameRegion c g 2 (2 / 5) := by
  have hN := neg_lt_logNorm_fst_of_mem_middleDomain h .verticalInvDeck p hp hu
  have hr' : logNorm (verticalGluingMap p).1 < g.depth / 1000 := by simp only [verticalGluingMap, logNorm_neg, logNorm_inv]; linarith
  obtain ⟨a1, a2, a3⟩ := depths_on_verticalInvDeck_chart h p hp hu hr
  obtain ⟨b1, b2, b3⟩ := depths_on_vertical_chart h _ hp' hu' hr'
  have e : (verticalGluingMap p).2 = 1 - p.2⁻¹ := rfl
  rw [e, logNorm_transitionAtInfinity_one_sub_inv _ hp.1] at b3
  obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  have l13 := (ModelFrameRegionBounds.depth_horizontalNeg_le h hu).2 (by rw [a1]; linarith)
  have := smoothRamp_firstScale_nonneg h (-logNorm (transitionAtZero p.2))
  rw [mem_modelFrameRegion_iff, mem_modelFrameRegion_iff, a1, a3, b1, b2, b3]
  constructor
  · rintro ⟨-, -, h2, -⟩; exact ⟨hu', ⟨by linarith, by linarith⟩, by linarith, Or.inl (by linarith)⟩
  · rintro ⟨-, -, h2, -⟩
    exact ⟨hu, ⟨l13, by linarith⟩, h2, Or.inr (by linarith)⟩

theorem normalizedTubeChart_verticalDeck_mem_modelFrameRegion (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (hu : g.normalizedTubeChart .verticalDeck p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : g.normalizedTubeChart .verticalDeck p ∈ modelFrameRegion c g 2 (2 / 5) := by
  obtain ⟨a1, a2, a3⟩ := depths_on_verticalDeck_chart h p hp hu hr
  obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  have l13 := (ModelFrameRegionBounds.depth_horizontalNeg_le h hu).2 (by rw [a2]; linarith)
  rw [mem_modelFrameRegion_iff, a1, a2]
  exact ⟨hu, ⟨l13, by linarith⟩, by linarith, Or.inr (by linarith)⟩

theorem normalizedTubeChart_verticalInv_mem_modelFrameRegion (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalInv) (hu : g.normalizedTubeChart .verticalInv p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : g.normalizedTubeChart .verticalInv p ∈ modelFrameRegion c g 2 (2 / 5) := by
  obtain ⟨a1, a2⟩ := depths_on_verticalInv_chart h p hp hu hr
  obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  rw [mem_modelFrameRegion_iff, a1, a2]
  exact ⟨hu, ⟨by linarith, by linarith⟩, by linarith, Or.inl (by linarith)⟩

theorem mem_modelFrameRegion_foldingMap_of_mem (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : horizontalNegFoldingMap p ∈ g.normalizedTubeDomain .horizontalNeg)
    (hu : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain) (hu' : g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p) ∈ g.middleDomain) (hr : logNorm p.1 < g.depth / 1000) :
    g.normalizedTubeChart .horizontalNeg p ∈ modelFrameRegion c g 2 (2 / 5) → g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p) ∈ modelFrameRegion c g 2 (2 / 5) := by
  have hN := neg_lt_logNorm_fst_of_mem_middleDomain h .horizontalNeg p hp hu
  have hr' : logNorm (horizontalNegFoldingMap p).1 < g.depth / 1000 := by simp only [horizontalNegFoldingMap, logNorm_inv, logNorm_conj]; linarith
  obtain ⟨a1, a2, a3, a4⟩ := depths_on_horizontalNeg_chart h p hp hu hr
  obtain ⟨b1, b2, b3, b4⟩ := depths_on_horizontalNeg_chart h _ hp' hu' hr'
  have e : logNorm (horizontalNegFoldingMap p).2 = -logNorm p.2 := by simp only [horizontalNegFoldingMap, logNorm_inv, logNorm_conj]
  rw [e] at b3 b4
  obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  rw [mem_modelFrameRegion_iff, mem_modelFrameRegion_iff, a1, a3, a4, b1, b3, b4]
  rintro ⟨-, -, -, h2 | h2⟩
  · linarith
  · have hs : 2 / 5 * g.depth < smoothRamp c.initialDepth (-(2 * -logNorm p.2)) + smoothRamp c.initialDepth (-(2 * -logNorm p.2) * -1 / 1) := by
      ring_nf; ring_nf at h2; linarith
    have l13 := (ModelFrameRegionBounds.depth_horizontalNeg_le h hu').2 (by rw [b3, b4]; ring_nf; ring_nf at h2; linarith)
    refine ⟨hu', ⟨l13, by linarith⟩, by linarith, Or.inr (by ring_nf; ring_nf at h2; linarith)⟩

theorem mem_modelFrameRegion_of_pairGluing_or_foldGluing (h : ConstantGluingHypotheses c g) : ∀ a b : LabeledPiece × ComplexTwoSpace, g.PairGluingSymm a b ∨ g.FoldGluing a b → a.2 ∈ modelFrameRegion c g 2 (2 / 5) →
    b.2 ∈ modelFrameRegion c g 2 (2 / 5) := by
  intro a b hab ha
  have strip : ∀ D p, p ∈ g.normalizedTubeDomain D → g.scaledLogNorm p.1 < 1 → logNorm p.1 < g.depth / 1000 := by
    intro D p _ hr
    rw [logNorm_eq_scaledLogNorm_mul g (depth_pos h)]; have := depth_pos h; nlinarith
  rcases hab with (hG | hG) | hP
  · rcases hG with hW | hW
    · obtain ⟨-, -, -, -, hbM, p, hp, p', hp', ea, eb, hr, rfl⟩ := hW
      rw [← ea] at ha; rw [← eb]
      exact (mem_modelFrameRegion_iff_horizontalGluingMap h p hp hp' (ea ▸ ha.1) (eb ▸ hbM) (strip _ p hp hr)).1 ha
    · obtain ⟨-, -, -, -, hbM, p, hp, p', hp', ea, eb, hr, rfl⟩ := hW
      rw [← ea] at ha; rw [← eb]
      exact (mem_modelFrameRegion_iff_verticalGluingMap h p hp hp' ha.1 (eb ▸ hbM) (strip _ p hp hr)).1 ha
  · rcases hG with hW | hW
    · obtain ⟨-, -, -, haM, -, p, hp, p', hp', eb, ea, hr, rfl⟩ := hW
      rw [← ea] at ha; rw [← eb]
      exact (mem_modelFrameRegion_iff_horizontalGluingMap h p hp hp' (eb ▸ haM) ha.1 (strip _ p hp hr)).2 ha
    · obtain ⟨-, -, -, haM, -, p, hp, p', hp', eb, ea, hr, rfl⟩ := hW
      rw [← ea] at ha; rw [← eb]
      exact (mem_modelFrameRegion_iff_verticalGluingMap h p hp hp' (eb ▸ haM) ha.1 (strip _ p hp hr)).2 ha
  · rcases hP with hF | hF | hF | hF
    · obtain ⟨-, -, -, haM, hbM, p, hp, p', hp', ea, eb, hr, rfl⟩ := hF
      have hN := neg_lt_logNorm_fst_of_mem_middleDomain h .verticalDeck p hp (ea ▸ haM)
      rw [← eb]
      exact normalizedTubeChart_verticalDeck_mem_modelFrameRegion h _ hp' (eb ▸ hbM) (by simp only [verticalFoldingMap, logNorm_neg, logNorm_inv, logNorm_conj]; linarith)
    · obtain ⟨-, -, -, haM, hbM, p, hp, p', hp', ea, eb, hr, rfl⟩ := hF
      have hN := neg_lt_logNorm_fst_of_mem_middleDomain h .verticalInv p hp (ea ▸ haM)
      rw [← eb]
      exact normalizedTubeChart_verticalInv_mem_modelFrameRegion h _ hp' (eb ▸ hbM) (by simp only [verticalFoldingMap, logNorm_neg, logNorm_inv, logNorm_conj]; linarith)
    · obtain ⟨-, -, -, haM, hbM, p, hp, p', hp', ea, eb, hr, rfl⟩ := hF
      rw [← ea] at ha; rw [← eb]
      exact mem_modelFrameRegion_foldingMap_of_mem h p hp hp' ha.1 (eb ▸ hbM) (strip _ p hp hr) ha
    · exfalso
      obtain ⟨-, -, -, haM, -, p, hp, p', hp', ea, -, hr, -⟩ := hF
      rw [← ea] at ha
      have := depth_ge_on_horizontalDeck_chart h p hp ha.1 (strip _ p hp hr)
      obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
      have := ha.2.2.1; linarith

end MonopoleEquations.GluedDepthEstimates
