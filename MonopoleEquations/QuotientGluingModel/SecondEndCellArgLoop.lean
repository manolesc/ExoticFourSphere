import MonopoleEquations.QuotientGluingModel.SectorPathEndGluing
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.SectorPaths

theorem secondEndCellArgLoop [Fact BubbleGluing.ClosedPieceMapCompatible] [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.TubeStripPropertiesHold]
    [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] : SecondEndCellArgLoop := by
  intro g hg C X _ _ _ M
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have S3 := fun (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) => sectorInFaceCoords_mem_cellSliceSet hg M h0 h1
  have S4 := fun (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) => sectorNormalizedCoords_mem_cellSliceSet hg M h0 h1
  have S5 := fun (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) => sectorPath_mem_cellSliceSet hg M h0 h1
  obtain ⟨_, -, heA, rfl⟩ := exists_verticalDeck_preimage_sectorInFaceCoords_one hg (S3 1 zero_le_one le_rfl).1
  change g.normalizedTubeChart .verticalDeck (sectorEndBoundaryPoint g) = _ at heA
  obtain ⟨_, -, heB, rfl⟩ := exists_horizontalNeg_preimage_sectorNormalizedCoords_one hg (S4 1 zero_le_one le_rfl).1
  obtain ⟨_, -, heC, rfl⟩ := exists_verticalInvDeck_preimage_horizontalNegFoldImage hg
  obtain ⟨hdA, hPcA⟩ := sectorEndBoundaryPoint_chart_mem_middlePieceAwayFromCorners hg
  obtain ⟨hdB, hPcB⟩ := sectorEndInHorizontalNegChart_chart_mem_middlePieceAwayFromCorners hg
  obtain ⟨hdH, hPcH⟩ := horizontalNegFoldImage_chart_mem_middlePieceAwayFromCorners hg
  obtain ⟨hd5, hPc5⟩ := sectorPath_one_chart_mem_middlePieceAwayFromCorners hg
  have hE := expMulHeightUnit_pos (g := g) (1000 / 3 - 36)
  have hbig : 100 ≤ expMulHeightUnit g (1000 / 3 - 36) := le_expMulHeightUnit_of_le hP (by norm_num)
  have hnB : ‖(sectorEndInHorizontalNegChart g).2‖ = expMulHeightUnit g (1000 / 3 - 36) := norm_neg_I_mul_ofReal _ hE
  have hYB : g.normalizedTubeChart .horizontalNeg (sectorEndInHorizontalNegChart g) ∈ M.offFixedPiece :=
    normalizedTubeChart_horizontalNeg_mem_offFixedPiece hg M hdB norm_neg_primitiveEighthRoot_inv hPcB (by rw [hnB]; linarith)
  have hYH : g.normalizedTubeChart .horizontalNeg (horizontalNegFoldImage g) ∈ M.offFixedPiece := by
    apply normalizedTubeChart_horizontalNeg_mem_offFixedPiece hg M hdH norm_neg_primitiveEighthRoot_inv hPcH
    show ‖-I * (((expMulHeightUnit g (1000 / 3 - 36))⁻¹ : ℝ) : ℂ)‖ ≠ 1
    rw [norm_neg_I_mul_ofReal _ (inv_pos.mpr hE)]
    have : (expMulHeightUnit g (1000 / 3 - 36))⁻¹ ≤ 1 / 100 := by
      rw [inv_le_comm₀ hE (by norm_num)]; norm_num; linarith
    linarith
  let β1 : C(unitInterval, ComplexTwoSpace) :=
    ⟨fun s => g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g s), continuous_normalizedTubeChart_comp_path hg .verticalDeck continuous_sectorNormalizedCoords (fun s h0 h1 => (S4 s h0 h1).1)⟩
  let β2 : C(unitInterval, ComplexTwoSpace) :=
    ⟨fun s => g.normalizedTubeChart .verticalInvDeck (sectorPath g s), continuous_normalizedTubeChart_comp_path hg .verticalInvDeck continuous_sectorPath (fun s h0 h1 => (S5 s h0 h1).1)⟩
  let β3 : C(unitInterval, ComplexTwoSpace) :=
    ⟨fun s => g.normalizedTubeChart .vertical (sectorInFaceCoords g s), continuous_normalizedTubeChart_comp_path hg .vertical continuous_sectorInFaceCoords (fun s h0 h1 => (S3 s h0 h1).1)⟩
  have hlg : 2 ≤ logNorm (sectorEndInHorizontalNegChart g).2 := by
    unfold logNorm; rw [hnB, expMulHeightUnit, Real.log_exp]; have := hundred_le_heightUnit hP; nlinarith
  have hbt := radialTwist_eq_neg_pi_div_two_of_two_le g hlg
  have hd2 : -2 * g.twists.radialTwist (logNorm (sectorEndInHorizontalNegChart g).2) + arg ((g.normalizedTubeChart .horizontalNeg (horizontalNegFoldImage g)).1 / (g.normalizedTubeChart .horizontalNeg (sectorEndInHorizontalNegChart g)).1 *
      exp ((2 * g.twists.radialTwist (logNorm (sectorEndInHorizontalNegChart g).2) : ℝ) * Complex.I)) = π := by
    obtain ⟨a4, ha4, hx4⟩ := exists_pos_normalizedTubeChart_verticalDeck_fst_eq_neg (g := g) 1
    obtain ⟨a5, ha5, hx5⟩ := exists_pos_normalizedTubeChart_verticalInvDeck_fst_eq (g := g) 0
    rw [← heC, heB, hx4, hx5, hbt]
    have hm : exp (((2 * -(π / 2) : ℝ)) * Complex.I) = -1 := by
      push_cast
      rw [show (2 : ℂ) * -((π : ℂ) / 2) * Complex.I = -((π : ℂ) * Complex.I) by ring, Complex.exp_neg,
        Complex.exp_pi_mul_I]; norm_num
    rw [hm, show (a5 : ℂ) / -(a4 : ℂ) * -1 = ((a5 / a4 : ℝ) : ℂ) by push_cast; ring,
      arg_ofReal_of_pos (div_pos ha5 ha4)]
    ring
  refine ⟨sliceTorusPoint, g.normalizedTubeChart .verticalDeck (sectorEndBoundaryPoint g), g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g 0), g.normalizedTubeChart .horizontalNeg (sectorEndInHorizontalNegChart g), g.normalizedTubeChart .horizontalNeg (horizontalNegFoldImage g),
    g.normalizedTubeChart .verticalInvDeck (sectorPath g 1), g.normalizedTubeChart .vertical (sectorInFaceCoords g 0), π, -2 * g.twists.radialTwist (logNorm (sectorEndInHorizontalNegChart g).2) +
      arg ((g.normalizedTubeChart .horizontalNeg (horizontalNegFoldImage g)).1 / (g.normalizedTubeChart .horizontalNeg (sectorEndInHorizontalNegChart g)).1 *
        exp ((2 * g.twists.radialTwist (logNorm (sectorEndInHorizontalNegChart g).2) : ℝ) * Complex.I)), 0, 0, 0, 0,
    β1, β2, β3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨sectorEndBoundaryPoint g, hdA, by show ‖(1 : ℂ)‖ = 1; simp, mem_offFixedPieceAwayFromCorners_of_mem M hPcA ?_, rfl, by rw [verticalFoldingMap_sectorEndBoundaryPoint]⟩, rfl⟩
    rw [heA]; exact (S3 1 zero_le_one le_rfl).2.2.1
  · exact ⟨sectorEndInHorizontalNegChart g, hdB, norm_neg_primitiveEighthRoot_inv, by rw [hnB]; linarith, mem_offFixedPieceAwayFromCorners_of_mem M hPcB hYB, rfl,
      by rw [horizontalNegFoldingMap_sectorEndInHorizontalNegChart], rfl⟩
  · refine ⟨⟨sectorPath g 1, hd5, by show ‖-(expMulHeightUnit g (27 - 27 * 1) : ℂ)‖ = 1; simp [expMulHeightUnit],
      mem_offFixedPieceAwayFromCorners_of_mem M hPc5 ((S5 1 zero_le_one le_rfl).2.2.1 one_pos), rfl, by rw [verticalGluingMap_sectorPath_one]⟩, rfl⟩
  · refine ⟨fun t => ?_, rfl, heB.symm, ⟨⟨fun _ => π, continuous_const⟩,
      fun t => ((S4 t t.2.1 t.2.2).2.2.2.2).symm, by simp⟩⟩
    by_cases ht : (t : ℝ) < 1
    · exact (S4 t t.2.1 t.2.2).2.2.1 ht
    · have h1 : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.mp ht)
      show g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g t) ∈ M.offFixedPiece
      rw [h1, ← heB]; exact hYB
  · refine ⟨fun t => ?_, heC, rfl, ⟨⟨fun _ => 0, continuous_const⟩,
      fun t => ((S5 t t.2.1 t.2.2).2.2.2.2).symm, by simp⟩⟩
    by_cases ht : 0 < (t : ℝ)
    · exact (S5 t t.2.1 t.2.2).2.2.1 ht
    · have h0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp ht) t.2.1
      show g.normalizedTubeChart .verticalInvDeck (sectorPath g t) ∈ M.offFixedPiece
      rw [h0, heC]; exact hYH
  · exact ⟨fun t => (S3 t t.2.1 t.2.2).2.2.1, rfl, heA.symm, ⟨⟨fun _ => 0, continuous_const⟩,
      fun t => ((S3 t t.2.1 t.2.2).2.2.2.2).symm, by simp⟩⟩
  · rw [hd2]; ring
  · intro s
    exact ⟨(S4 s s.2.1 s.2.2).2.2.2.1, (S5 s s.2.1 s.2.2).2.2.2.1, (S3 s s.2.1 s.2.2).2.2.2.1⟩

instance instFactOfChartHypotheses
    [Fact BubbleGluing.ClosedPieceMapCompatible] [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.TubeStripPropertiesHold]
    [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] : Fact SecondEndCellArgLoop := ⟨secondEndCellArgLoop⟩

end MonopoleEquations.BubbleGluing
