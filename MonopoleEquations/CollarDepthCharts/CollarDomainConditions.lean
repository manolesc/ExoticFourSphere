import MonopoleEquations.CollarDepthCharts.CollarCoverConditions
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations.BubbleGluing

structure CollarDomainConditions (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (X : ExtendedCollar g) (C0 : ℝ) : Prop where
  thousand_le_depth : 1000 ≤ g.depth
  sixteenthRoot_depth_pos : 0 < sixteenthRoot g.depth
  add_two_sixteenthRoot_le_depth_div : C0 + c.lengthOffset + 2 * sixteenthRoot g.depth ≤ g.depth / 10 ^ 5
  isAdaptedExtendedCollar : IsAdaptedExtendedCollar c X be
  collarHeight_neg : ∀ h, collarHeight c g.depth (-h) = -collarHeight c g.depth h
  strictMono_collarHeight : StrictMono (collarHeight c g.depth)
  abs_collarHeight_half_invTubeRadius_lt : |collarHeight c g.depth (TubeModelGeometry.invTubeRadius * (1 / 2))| < g.depth / 1000
  depth_div_le_sub_collarHeight : ∀ h, h < 11 → g.depth / 10 ^ 5 ≤ c.lengthOffset + g.depth - collarHeight c g.depth h
  neg_le_of_mem_cuspComplement : ∀ z ∈ g.cuspComplement, -C0 ≤ heightExcess c g be z
  isOpen_chartDomain : IsOpen (domainWithoutTube c g)
  expChart_mem_extendedCoverDomain : ∀ x : RealFourSpace, secondComplexCoordinate x ∈ g.cuspComplement → -1 < g.scaledLogNorm (expChart x).1 → sixteenthRoot g.depth / 2 < logConformalFactor c g x → expChart x ∈ g.extendedCoverDomain
  depth_eq_of_hasExtendedCoverCoords : ∀ x a, g.HasExtendedCoverCoords (expChart x) a → (sixteenthRoot g.depth / 2 < logConformalFactor c g x ∨ sixteenthRoot g.depth / 2 < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2) →
    (secondComplexCoordinate x ∈ g.cuspComplement → c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2 = logConformalFactor c g x ∧
      (a.1.2 = false → c.depth .verticalDeck a.2 + c.depth .verticalInvDeck a.2 = be (secondComplexCoordinate x) ∧ c.depth .horizontalDeck a.2 = 0) ∧
      (a.1.2 = true → be (secondComplexCoordinate x) = 0 ∧ c.depth .horizontalNeg a.2 = 0) ∧
      ∃ p ∈ c.deepLocus (if a.1.2 then .horizontalDeck else .horizontalNeg), tubeChart c.parameters (if a.1.2 then .horizontalDeck else .horizontalNeg) p = a.2 ∧
        tubeLogWeight c.initialDepth (if a.1.2 then .horizontalDeck else .horizontalNeg) p = logConformalFactor c g x)
  eventually_forall_lt_radius_of_rel : ∀ ρ ≤ 9, ∀ x ∈ chartCuspComplement g, -collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) < x 0 → (∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x → ρ < evenCoordsNorm y) →
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x' → ρ < evenCoordsNorm y
  exists_angleShift_eq_of_isDeckOrFoldRelated : ∀ y ∈ truncatedSlab 11, ∀ y' ∈ truncatedSlab 11, IsDeckOrFoldRelated g (X.collarChart y) (X.collarChart y') → ∃ a b : ℤ,
    y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y ∨ y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution y)

variable {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} {X : ExtendedCollar g} {C0 : ℝ}

theorem CollarDomainConditions.collarHeight_zero (H : CollarDomainConditions c g be X C0) : collarHeight c g.depth 0 = 0 := by
  have := H.collarHeight_neg 0; simp at this; linarith

theorem CollarDomainConditions.collarHeight_pos_and_lt (H : CollarDomainConditions c g be X C0) :
    0 < collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) ∧ collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) < g.depth / 1000 := by
  have h1 : collarHeight c g.depth 0 < collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) := H.strictMono_collarHeight (by norm_num [TubeModelGeometry.invTubeRadius])
  rw [H.collarHeight_zero] at h1
  have h2 := H.abs_collarHeight_half_invTubeRadius_lt
  rw [show TubeModelGeometry.invTubeRadius * (1 / 2) = TubeModelGeometry.invTubeRadius / 2 by ring, abs_lt] at h2
  exact ⟨h1, h2.2⟩

theorem CollarDomainConditions.neg_one_lt_scaledLogNorm (H : CollarDomainConditions c g be X C0) {x : RealFourSpace} (hx : -collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) < x 0) :
    -1 < g.scaledLogNorm (expChart x).1 := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [logNorm_expChart_fst]
  have := H.collarHeight_pos_and_lt.2; have hL := H.thousand_le_depth
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem CollarDomainConditions.collarChart_spec_of_mem_prongChartDomain (H : CollarDomainConditions c g be X C0) {y : RealFourSpace} (hy : y ∈ prongChartDomain) :
    secondComplexCoordinate (X.collarChart y) ∈ g.cuspComplementBoundedLog ∧ be (secondComplexCoordinate (X.collarChart y)) = 0 ∧ -collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) < X.collarChart y 0 ∧
      2 * sixteenthRoot g.depth ≤ logConformalFactor c g (X.collarChart y) := by
  obtain ⟨h0, h1, h2⟩ := hy
  have hD := H.isAdaptedExtendedCollar.2 (y 1) (y 0) (by linarith)
  rw [secondComplexCoord_collarChart]
  refine ⟨hD.1, hD.2, ?_, ?_⟩
  · rw [collarChart_zero, H.isAdaptedExtendedCollar.1, ← H.collarHeight_neg]
    exact H.strictMono_collarHeight (by linarith)
  · unfold logConformalFactor
    rw [secondComplexCoord_collarChart, collarChart_zero, H.isAdaptedExtendedCollar.1]
    have hDD := H.neg_le_of_mem_cuspComplement _ hD.1.1
    unfold heightExcess at hDD; rw [hD.2] at hDD
    have := H.depth_div_le_sub_collarHeight (y 2) (by linarith)
    linarith [H.add_two_sixteenthRoot_le_depth_div]

theorem isOpen_domainAwayFromTube (H : CollarDomainConditions c g be X C0) : IsOpen (domainAwayFromTube c X) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : domainWithoutTube c g ∈ 𝓝 x := H.isOpen_chartDomain.mem_nhds hx.1
  have h2 := H.eventually_forall_lt_radius_of_rel 3 (by norm_num) x hx.1.1 hx.1.2.1 hx.2
  filter_upwards [h1, h2] with x' a b using ⟨a, b⟩

theorem innerRegion_subset_domainAwayFromTube (H : CollarDomainConditions c g be X C0) : innerRegion c X ⊆ domainAwayFromTube c X := by
  intro x hx
  obtain ⟨hz, hx0, hl, ht⟩ := hx
  refine ⟨⟨hz.1, by linarith [H.collarHeight_pos_and_lt.1], by linarith [H.sixteenthRoot_depth_pos]⟩, fun y hy hr => by linarith [ht y hy hr]⟩

theorem exists_coverCoords_depth_sum_gt (H : CollarDomainConditions c g be X C0) :
    ∀ x ∈ domainAwayFromTube c X, ∃ a, g.HasExtendedCoverCoords (expChart x) a ∧ sixteenthRoot g.depth < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2 := by
  intro x hx
  obtain ⟨⟨hz, hx0, hl⟩, -⟩ := hx
  have hlt : sixteenthRoot g.depth / 2 < logConformalFactor c g x := by linarith [H.sixteenthRoot_depth_pos]
  obtain ⟨a, ha⟩ := H.expChart_mem_extendedCoverDomain x hz (H.neg_one_lt_scaledLogNorm hx0) hlt
  obtain ⟨hs, -⟩ := H.depth_eq_of_hasExtendedCoverCoords x a ha (Or.inl hlt) hz
  exact ⟨a, ha, by linarith⟩

theorem exists_coverCoords_not_mem_modelFrameRegion (H : CollarDomainConditions c g be X C0) :
    ∀ x ∈ prongChartDomain, ∃ a, g.HasExtendedCoverCoords (expChart (X.collarChart x)) a ∧ a.2 ∉ modelFrameRegion c g 2 (2 / 5) := by
  intro x hx
  obtain ⟨hz, hbe, hx0, hl⟩ := H.collarChart_spec_of_mem_prongChartDomain hx
  have hlt : sixteenthRoot g.depth / 2 < logConformalFactor c g (X.collarChart x) := by linarith [H.sixteenthRoot_depth_pos]
  obtain ⟨a, ha⟩ := H.expChart_mem_extendedCoverDomain _ hz.1 (H.neg_one_lt_scaledLogNorm hx0) hlt
  obtain ⟨hs, hf, ht, -⟩ := H.depth_eq_of_hasExtendedCoverCoords _ a ha (Or.inl hlt) hz.1
  refine ⟨a, ha, fun hU => ?_⟩
  obtain ⟨-, -, h23, h13⟩ := hU
  cases hb : a.1.2
  · obtain ⟨h25, h230⟩ := hf hb
    rcases h13 with h13 | h13
    · linarith
    · rw [hbe] at h25; have := H.thousand_le_depth; linarith
  · obtain ⟨-, h130⟩ := ht hb
    linarith

theorem collarChart_mem_domainAwayFromTube_of_lt (H : CollarDomainConditions c g be X C0) : ∀ y ∈ prongChartDomain, 3 < evenCoordsNorm y → X.collarChart y ∈ domainAwayFromTube c X := by
  intro y hy hr
  obtain ⟨hz, -, hx0, hl⟩ := H.collarChart_spec_of_mem_prongChartDomain hy
  refine ⟨⟨hz.1, hx0, by linarith [H.sixteenthRoot_depth_pos]⟩, fun y' hy' hrel => ?_⟩
  obtain ⟨a, b, h | h⟩ := H.exists_angleShift_eq_of_isDeckOrFoldRelated y' (mem_truncatedSlab_of_mem_prongChartDomain hy') y (mem_truncatedSlab_of_mem_prongChartDomain hy) hrel
  · rw [h, evenCoordsNorm_angleShift] at hr; exact hr
  · rw [h, evenCoordsNorm_angleShift, evenCoordsNorm_negPlaneInvolution] at hr; exact hr

theorem logConformalFactor_lt_or_lt_of_mem_modelFrameRegion (H : CollarDomainConditions c g be X C0) : ∀ x ∈ domainAwayFromTube c X, ∀ a, g.HasExtendedCoverCoords (expChart x) a → a.2 ∈ modelFrameRegion c g 2 (2 / 5) →
    logConformalFactor c g x < 2 * sixteenthRoot g.depth ∨ 2 / 5 * g.depth < be (secondComplexCoordinate x) := by
  intro x hx a ha hU
  obtain ⟨⟨hz, -, hl⟩, -⟩ := hx
  have hlt : sixteenthRoot g.depth / 2 < logConformalFactor c g x := by linarith [H.sixteenthRoot_depth_pos]
  obtain ⟨hs, hf, ht, -⟩ := H.depth_eq_of_hasExtendedCoverCoords x a ha (Or.inl hlt) hz
  obtain ⟨-, -, h23, h13⟩ := hU
  cases hb : a.1.2
  · obtain ⟨h25, h230⟩ := hf hb
    rcases h13 with h13 | h13
    · left; linarith
    · right; linarith
  · obtain ⟨-, h130⟩ := ht hb
    left; linarith

end MonopoleEquations.CollarDomainCover
