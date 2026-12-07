import MonopoleEquations.GeometricFamilyAssembly.TubeLogWeightDepthBounds
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

variable {c : ConstantChoice} {g : GluingData}

theorem depth_eq_of_mem_deepLocus (h : ConstantGluingHypotheses c g) (D : TubeFace) (p : ComplexTwoSpace) (hd : g.fromNormalized D p ∈ c.deepLocus D) :
    c.depth D (g.normalizedTubeChart D p) = tubeLogWeight c.initialDepth D (g.fromNormalized D p) ∧
    (∀ j, c.depth (neighborFace D j) (g.normalizedTubeChart D p) = c.neighbourDepth D j (g.fromNormalized D p).2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (g.normalizedTubeChart D p) = 0 := by
  have e : g.normalizedTubeChart D p = tubeChart c.parameters D (g.fromNormalized D p) := by rw [GluingData.normalizedTubeChart, h.params_eq]
  rw [e]; exact h.depth_tubeChart_of_mem_deepLocus D _ hd

theorem tubeLogWeight_le_depth_of_mem_deepLocus (h : ConstantGluingHypotheses c g) (D : TubeFace) (p : ComplexTwoSpace) (hd : g.fromNormalized D p ∈ c.deepLocus D) :
    tubeLogWeight (depthThreshold c.parameters) D (g.fromNormalized D p) ≤ c.depth D (g.normalizedTubeChart D p) := by
  rw [(depth_eq_of_mem_deepLocus h D p hd).1]; exact h.tubeLogWeight_le D _

theorem depths_on_horizontal_chart (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontal) (hu : g.normalizedTubeChart .horizontal p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : c.depth .horizontalNeg (g.normalizedTubeChart .horizontal p) = 0 ∧ c.depth .verticalInvDeck (g.normalizedTubeChart .horizontal p) = 0 ∧
    c.depth .horizontalDeck (g.normalizedTubeChart .horizontal p) = smoothRamp c.initialDepth (-logNorm (localCoordAtOne p.2)) := by
  have hd := fromNormalized_mem_deepLocus_of_le h _ p hp (half_depth_le_tubeLogWeight_horizontal_faces h .horizontal (Or.inl rfl) p hp hu hr)
  obtain ⟨-, l1, l2⟩ := depth_eq_of_mem_deepLocus h .horizontal p hd
  have e2 := (logNorm_fromNormalized_horizontal g .horizontal (Or.inl rfl) p (h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ p hp)).2
  refine ⟨l2 .horizontalNeg (by decide) (by decide), l2 .verticalInvDeck (by decide) (by decide), ?_⟩
  have this : c.depth .horizontalDeck (g.normalizedTubeChart .horizontal p) = c.neighbourDepth .horizontal 2 (g.fromNormalized .horizontal p).2 := l1 2
  rw [this, e2]; simp [ConstantChoice.neighbourDepth, endDepth, isVertical]

theorem depths_on_horizontalNegDeck_chart (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (hu : g.normalizedTubeChart .horizontalNegDeck p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : c.depth .horizontalDeck (g.normalizedTubeChart .horizontalNegDeck p) = 0 ∧ c.depth .verticalDeck (g.normalizedTubeChart .horizontalNegDeck p) = 0 ∧
    c.depth .verticalInvDeck (g.normalizedTubeChart .horizontalNegDeck p) = 0 ∧ c.depth .horizontalNeg (g.normalizedTubeChart .horizontalNegDeck p) = smoothRamp c.initialDepth (-logNorm (localCoordAtOne p.2)) := by
  have hd := fromNormalized_mem_deepLocus_of_le h _ p hp (half_depth_le_tubeLogWeight_horizontal_faces h .horizontalNegDeck (Or.inr rfl) p hp hu hr)
  obtain ⟨-, l1, l2⟩ := depth_eq_of_mem_deepLocus h .horizontalNegDeck p hd
  have e2 := (logNorm_fromNormalized_horizontal g .horizontalNegDeck (Or.inr rfl) p (h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ p hp)).2
  refine ⟨l2 .horizontalDeck (by decide) (by decide), l2 .verticalDeck (by decide) (by decide),
    l2 .verticalInvDeck (by decide) (by decide), ?_⟩
  have this : c.depth .horizontalNeg (g.normalizedTubeChart .horizontalNegDeck p) = c.neighbourDepth .horizontalNegDeck 2 (g.fromNormalized .horizontalNegDeck p).2 := l1 2
  rw [this, e2]; simp [ConstantChoice.neighbourDepth, endDepth, isVertical]

theorem depths_on_verticalInvDeck_chart (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hu : g.normalizedTubeChart .verticalInvDeck p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : c.depth .verticalDeck (g.normalizedTubeChart .verticalInvDeck p) = 0 ∧ g.depth / 2 ≤ c.depth .verticalInvDeck (g.normalizedTubeChart .verticalInvDeck p) ∧
    c.depth .horizontalDeck (g.normalizedTubeChart .verticalInvDeck p) = smoothRamp c.initialDepth (-logNorm (transitionAtZero p.2)) := by
  have hd := fromNormalized_mem_deepLocus_of_le h _ p hp (half_depth_le_tubeLogWeight_verticalInvDeck h p hp hu hr)
  have hg := tubeLogWeight_le_depth_of_mem_deepLocus h .verticalInvDeck p hd
  have := half_depth_le_tubeLogWeight_verticalInvDeck h p hp hu hr
  obtain ⟨-, l1, l2⟩ := depth_eq_of_mem_deepLocus h .verticalInvDeck p hd
  have e2 := (logNorm_fromNormalized_verticalInvDeck g p (h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ p hp)).2
  refine ⟨l2 .verticalDeck (by decide) (by decide), by linarith, ?_⟩
  have this : c.depth .horizontalDeck (g.normalizedTubeChart .verticalInvDeck p) = c.neighbourDepth .verticalInvDeck 0 (g.fromNormalized .verticalInvDeck p).2 := l1 0
  rw [this, e2]; simp [ConstantChoice.neighbourDepth, endDepth, isVertical]

theorem depths_on_vertical_chart (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .vertical) (hu : g.normalizedTubeChart .vertical p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : c.depth .horizontalNeg (g.normalizedTubeChart .vertical p) = 0 ∧ c.depth .verticalInvDeck (g.normalizedTubeChart .vertical p) = 0 ∧
    c.depth .horizontalDeck (g.normalizedTubeChart .vertical p) = smoothRamp c.initialDepth (-logNorm (transitionAtInfinity p.2)) := by
  have hd := fromNormalized_mem_deepLocus_of_le h _ p hp (half_depth_le_tubeLogWeight_vertical_faces h .vertical (Or.inl rfl) p hp hu hr)
  obtain ⟨-, l1, l2⟩ := depth_eq_of_mem_deepLocus h .vertical p hd
  have e2 := (logNorm_fromNormalized_vertical g .vertical (Or.inl rfl) p (h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain _ p hp)).2
  refine ⟨l2 .horizontalNeg (by decide) (by decide), l2 .verticalInvDeck (by decide) (by decide), ?_⟩
  have this : c.depth .horizontalDeck (g.normalizedTubeChart .vertical p) = c.neighbourDepth .vertical 1 (g.fromNormalized .vertical p).2 := l1 1
  rw [this, e2]; simp [ConstantChoice.neighbourDepth, endDepth, isVertical]

theorem depths_on_verticalDeck_chart (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (hu : g.normalizedTubeChart .verticalDeck p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : c.depth .horizontalDeck (g.normalizedTubeChart .verticalDeck p) = 0 ∧ c.depth .verticalInvDeck (g.normalizedTubeChart .verticalDeck p) = 0 ∧
    g.depth / 2 ≤ c.depth .verticalDeck (g.normalizedTubeChart .verticalDeck p) := by
  have hd := fromNormalized_mem_deepLocus_of_le h _ p hp (half_depth_le_tubeLogWeight_vertical_faces h .verticalDeck (Or.inr (Or.inl rfl)) p hp hu hr)
  have hg := tubeLogWeight_le_depth_of_mem_deepLocus h .verticalDeck p hd
  have := half_depth_le_tubeLogWeight_vertical_faces h .verticalDeck (Or.inr (Or.inl rfl)) p hp hu hr
  obtain ⟨-, -, l2⟩ := depth_eq_of_mem_deepLocus h .verticalDeck p hd
  exact ⟨l2 .horizontalDeck (by decide) (by decide), l2 .verticalInvDeck (by decide) (by decide), by linarith⟩

theorem depths_on_verticalInv_chart (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .verticalInv) (hu : g.normalizedTubeChart .verticalInv p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : c.depth .horizontalNeg (g.normalizedTubeChart .verticalInv p) = 0 ∧ c.depth .horizontalDeck (g.normalizedTubeChart .verticalInv p) = 0 := by
  have hd := fromNormalized_mem_deepLocus_of_le h _ p hp (half_depth_le_tubeLogWeight_vertical_faces h .verticalInv (Or.inr (Or.inr rfl)) p hp hu hr)
  obtain ⟨-, -, l2⟩ := depth_eq_of_mem_deepLocus h .verticalInv p hd
  exact ⟨l2 .horizontalNeg (by decide) (by decide), l2 .horizontalDeck (by decide) (by decide)⟩

theorem depths_on_horizontalNeg_chart (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hu : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : c.depth .horizontalDeck (g.normalizedTubeChart .horizontalNeg p) = 0 ∧ g.depth / 2 ≤ c.depth .horizontalNeg (g.normalizedTubeChart .horizontalNeg p) ∧
    c.depth .verticalInvDeck (g.normalizedTubeChart .horizontalNeg p) = smoothRamp c.initialDepth (-(2 * logNorm p.2)) ∧
    c.depth .verticalDeck (g.normalizedTubeChart .horizontalNeg p) = smoothRamp c.initialDepth (2 * logNorm p.2) := by
  have hd := fromNormalized_mem_deepLocus_of_le h _ p hp (half_depth_le_tubeLogWeight_horizontalNeg h p hp hu hr)
  have hg := tubeLogWeight_le_depth_of_mem_deepLocus h .horizontalNeg p hd
  have := half_depth_le_tubeLogWeight_horizontalNeg h p hp hu hr
  obtain ⟨-, l1, l2⟩ := depth_eq_of_mem_deepLocus h .horizontalNeg p hd
  obtain ⟨hp1, -, -, -⟩ := fromNormalized_coords_ne_of_mem h .horizontalNeg p hp
  obtain ⟨hw0, hw1, -⟩ := hp
  have hi0 : p.2⁻¹ ≠ 0 := inv_ne_zero hw0
  have hi1 : p.2⁻¹ ≠ 1 := by intro e; apply hw1; rw [← inv_inv p.2, e, inv_one]
  have e2 := (logNorm_fromNormalized_horizontalNeg g p hp1 (h.cutoffProfileProperties.cutoffOneSub_ne_zero _ hi0 hi1)).2
  refine ⟨l2 .horizontalDeck (by decide) (by decide), by linarith, ?_, ?_⟩
  · have this : c.depth .verticalInvDeck (g.normalizedTubeChart .horizontalNeg p) = c.neighbourDepth .horizontalNeg 0 (g.fromNormalized .horizontalNeg p).2 := l1 0
    rw [this]; simp [ConstantChoice.neighbourDepth, endDepth, isVertical, e2]
  · have this : c.depth .verticalDeck (g.normalizedTubeChart .horizontalNeg p) = c.neighbourDepth .horizontalNeg 1 (g.fromNormalized .horizontalNeg p).2 := l1 1
    rw [this]; simp [ConstantChoice.neighbourDepth, endDepth, isVertical, e2]

theorem depth_ge_on_horizontalDeck_chart (h : ConstantGluingHypotheses c g) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hu : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain)
    (hr : logNorm p.1 < g.depth / 1000) : 19 / 10 * g.depth ≤ c.depth .horizontalDeck (g.normalizedTubeChart .horizontalDeck p) := by
  have d := half_depth_le_tubeLogWeight_horizontalDeck h p hp hu hr
  have hd := fromNormalized_mem_deepLocus_of_le h _ p hp d.1
  have hg := tubeLogWeight_le_depth_of_mem_deepLocus h .horizontalDeck p hd
  linarith [d.2]

end MonopoleEquations.GluedDepthEstimates
