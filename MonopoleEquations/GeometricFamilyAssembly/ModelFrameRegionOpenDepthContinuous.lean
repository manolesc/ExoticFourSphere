import MonopoleEquations.GeometricFamilyAssembly.ModelFrameRegionMembership
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

variable {c : ConstantChoice} {g : GluingData}

theorem modelFrameRegion_centre_subset (h : ConstantGluingHypotheses c g) : modelFrameRegion c g (3 / 2) (9 / 20) ⊆ modelFrameRegion c g 2 (2 / 5) := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  rintro u ⟨hu, hs, h23, h13⟩
  exact ⟨hu, hs, by linarith, h13.imp (fun x => by linarith) (fun x => by linarith)⟩

theorem notMem_modelFrameRegion_of_horizontalDeckFold (h : ConstantGluingHypotheses c g) : ∀ a b, g.TubeGluing .horizontalDeck .horizontalDeck true g.HorizontalDeckFoldRel a b → a.2 ∉ modelFrameRegion c g 2 (2 / 5) := by
  intro a b hF ha
  obtain ⟨-, -, -, haM, -, p, hp, p', hp', ea, -, hr, -⟩ := hF
  rw [← ea] at ha
  have hr' : logNorm p.1 < g.depth / 1000 := by
    rw [logNorm_eq_scaledLogNorm_mul g (depth_pos h)]; have := depth_pos h; nlinarith
  have := depth_ge_on_horizontalDeck_chart h p hp ha.1 hr'
  obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  have := ha.2.2.1; linarith

theorem mem_tubeStrip_and_le_logNorm_of_mem_modelFrameRegion (h : ConstantGluingHypotheses c g) : ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, g.scaledLogNorm p.1 < 1 → g.normalizedTubeChart .horizontalNeg p ∈ modelFrameRegion c g 2 (2 / 5) →
    p ∈ g.tubeStrip .horizontalNeg 1 ∧ c.terminalDepth + 2 ≤ |logNorm p.2| := by
  intro p hp hr hU
  have hr' : logNorm p.1 < g.depth / 1000 := by
    rw [logNorm_eq_scaledLogNorm_mul g (depth_pos h)]; have := depth_pos h; nlinarith
  obtain ⟨hρ, hj⟩ := (h.normalizedTubeChart_mem_middleDomain_iff .horizontalNeg p hp).1 hU.1
  obtain ⟨hp1, -, -, -⟩ := fromNormalized_coords_ne_of_mem h .horizontalNeg p hp
  refine ⟨⟨hp1, hp.1, hp.2.1, hρ, hr, hj⟩, ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := depths_on_horizontalNeg_chart h p hp hU.1 hr'
  obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  have hs := (constants_le_depth_and_sixteenthRoot h).2.2.1
  have hℓ := (constants_pos_and_le_sixteenthRoot h).2.2.2.2.2.2
  rcases hU.2.2.2 with h13 | hs2
  · linarith
  rw [a3, a4] at hs2
  have t1 := smoothRamp_le_max_zero c.initialDepth (-(2 * logNorm p.2)); have t2 := smoothRamp_le_max_zero c.initialDepth (2 * logNorm p.2)
  rcases le_total 0 (logNorm p.2) with hw | hw
  · rw [max_eq_right (by linarith)] at t1; rw [max_eq_left (by linarith)] at t2
    rw [abs_of_nonneg hw]; linarith
  · rw [max_eq_left (by linarith)] at t1; rw [max_eq_right (by linarith)] at t2
    rw [abs_of_nonpos hw]; linarith

theorem continuousOn_depth (h : ConstantGluingHypotheses c g) (D : TubeFace) : ContinuousOn (c.depth D) g.middleDomain := by
  intro u hu
  exact ((h.depth_of_mem_genericLocus D u hu.1).1.self_of_nhds.continuousAt).continuousWithinAt

theorem isOpen_modelFrameRegion (h : ConstantGluingHypotheses c g) : IsOpen (modelFrameRegion c g 2 (2 / 5)) := by
  have hM : IsOpen g.middleDomain := h.topologicalProperties.isOpen_pieceDomain (.middle, true)
  obtain ⟨m1, m2, m3, m4, m5⟩ := sixteenthRoot_bounds h
  have e : modelFrameRegion c g 2 (2 / 5) = (g.middleDomain ∩ c.depth .horizontalDeck ⁻¹' Iio (2 * sixteenthRoot g.depth)) ∩
      ((g.middleDomain ∩ c.depth .horizontalNeg ⁻¹' Iio (2 * sixteenthRoot g.depth)) ∪
        (g.middleDomain ∩ (fun u => c.depth .verticalDeck u + c.depth .verticalInvDeck u) ⁻¹' Ioi (2 / 5 * g.depth))) := by
    ext u
    simp only [mem_modelFrameRegion_iff, mem_inter_iff, mem_union, mem_preimage, mem_Iio, mem_Ioi]
    constructor
    · rintro ⟨hu, -, h23, h13⟩
      exact ⟨⟨hu, h23⟩, h13.imp (fun x => ⟨hu, x⟩) (fun x => ⟨hu, x⟩)⟩
    · rintro ⟨⟨hu, h23⟩, ⟨-, h13⟩ | ⟨-, hs⟩⟩
      · exact ⟨hu, ⟨by linarith, by linarith⟩, h23, Or.inl h13⟩
      · exact ⟨hu, ⟨(ModelFrameRegionBounds.depth_horizontalNeg_le h hu).2 (by linarith), by linarith⟩, h23, Or.inr hs⟩
  rw [e]
  refine IsOpen.inter ((continuousOn_depth h _).isOpen_inter_preimage hM isOpen_Iio)
    (IsOpen.union ((continuousOn_depth h _).isOpen_inter_preimage hM isOpen_Iio)
      (((continuousOn_depth h _).add (continuousOn_depth h _)).isOpen_inter_preimage hM isOpen_Ioi))

end MonopoleEquations.GluedDepthEstimates
