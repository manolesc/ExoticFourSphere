import MonopoleEquations.QuotientGluingModel.LevelPathChartIdentities
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.BubbleGluing

open MonopoleEquations.LevelConnectingPaths in
theorem firstEndCellArgLoop [Fact ClosedPieceMapCompatible] [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact ParameterBoundsHold] : FirstEndCellArgLoop := by
  intro g hg C X _ _ _ M
  have IM : ClosedPieceMapCompatible := Fact.out
  have IMem : TubeCoordMembership := Fact.out
  have IO : OffFixedPieceCharacterization := Fact.out
  have S := (Fact.out : TubeStripPropertiesHold) g hg
  have N := (Fact.out : NeighborPropertiesHold) g hg
  have P := (Fact.out : ParameterBoundsHold) g hg
  have m1 := fun s : I => mem_cellSliceSet_normalizedTubeChart_pathInFaceCoords hg M IM IMem IO N S P s.2.1 s.2.2
  have m2 := fun s : I => mem_cellSliceSet_normalizedTubeChart_pathNormalizedCoords hg M IM IMem IO N S P s.2.1 s.2.2
  have m3 := fun s : I => mem_cellSliceSet_normalizedTubeChart_facePath hg M IM IMem IO N S P s.2.1 s.2.2
  let β1 := normalizedTubePath g .vertical (pathInFaceCoords g) ((continuous_pathInFaceCoords g).comp continuous_subtype_val)
    (fun s => continuousAt_normalizedTubeChart S .vertical (m1 s).1)
  let β2 := normalizedTubePath g .verticalInv (pathNormalizedCoords g) (continuous_pathNormalizedCoords P) (fun s => continuousAt_normalizedTubeChart S .verticalInv (m2 s).1)
  let β3 := normalizedTubePath g .verticalInv (facePath g) (continuous_facePath P) (fun s => continuousAt_normalizedTubeChart S .verticalInv (m3 s).1)
  have z1 : (0 : ℝ) ≤ 1 := zero_le_one
  have o1 : (1 : ℝ) ≤ 1 := le_rfl
  have z0 : (0 : ℝ) ≤ 0 := le_rfl
  have h10 : β1 0 = g.normalizedTubeChart .vertical (BubbleGluing.verticalGluingMap (upperLevelLeftPoint g)) := by
    rw [verticalGluingMap_upperLevelLeftPoint P]; show g.normalizedTubeChart .vertical (pathInFaceCoords g ((0 : I) : ℝ)) = _; rw [Set.Icc.coe_zero]
  have h11 : β1 1 = g.normalizedTubeChart .horizontalNegDeck (BubbleGluing.horizontalGluingMap (lowerLevelLeftPoint g)) := by
    rw [horizontalGluingMap_lowerLevelLeftPoint]; show g.normalizedTubeChart .vertical (pathInFaceCoords g ((1 : I) : ℝ)) = _; rw [Set.Icc.coe_one]
    exact verticalChart_pathInFaceCoords_one_eq hg P N (mem_cellSliceSet_normalizedTubeChart_pathInFaceCoords hg M IM IMem IO N S P z1 o1).1
  have h20 : β2 0 = g.normalizedTubeChart .horizontal (lowerLevelLeftPoint g) := by
    show g.normalizedTubeChart .verticalInv (pathNormalizedCoords g ((0 : I) : ℝ)) = _; rw [Set.Icc.coe_zero]
    exact verticalInvChart_pathNormalizedCoords_zero_eq hg P N (mem_cellSliceSet_normalizedTubeChart_pathNormalizedCoords hg M IM IMem IO N S P z0 z1).1
  have h21 : β2 1 = g.normalizedTubeChart .verticalInv (pathNormalizedCoords g 1) := by
    show g.normalizedTubeChart .verticalInv (pathNormalizedCoords g ((1 : I) : ℝ)) = _; rw [Set.Icc.coe_one]
  have h30 : β3 0 = g.normalizedTubeChart .verticalInv (BubbleGluing.verticalFoldingMap (pathNormalizedCoords g 1)) := by
    rw [verticalFoldingMap_pathNormalizedCoords_one P]; show g.normalizedTubeChart .verticalInv (facePath g ((0 : I) : ℝ)) = _; rw [Set.Icc.coe_zero]
  have h31 : β3 1 = g.normalizedTubeChart .verticalInvDeck (upperLevelLeftPoint g) := by
    show g.normalizedTubeChart .verticalInv (facePath g ((1 : I) : ℝ)) = _; rw [Set.Icc.coe_one]
    exact verticalInvChart_facePath_one_eq hg P N (mem_cellSliceSet_normalizedTubeChart_facePath hg M IM IMem IO N S P z1 o1).1
  refine ⟨cellPhase, β3 1, β1 0, β1 1, β2 0, β2 1, β3 0, 0, π + arg (-(β1 1).1 / (β2 0).1), π, 0, 0, 0,
    β1, β2, β3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨upperLevelLeftPoint g, upperLevelLeftPoint_mem_normalizedTubeDomain P N, by simp [upperLevelLeftPoint], ⟨?_, (m3 1).2.1.2⟩, h31, h10⟩, rfl⟩
    rw [h31]; exact verticalInvDeckChart_upperLevelLeftPoint_mem_middlePiece P hg IMem
  · refine ⟨⟨lowerLevelLeftPoint g, lowerLevelLeftPoint_mem_normalizedTubeDomain P N, by simp [lowerLevelLeftPoint], ⟨?_, (m2 0).2.1.2⟩, h20, h11⟩, rfl⟩
    rw [h20]; exact horizontalChart_lowerLevelLeftPoint_mem_middlePiece P hg IMem
  · refine ⟨⟨pathNormalizedCoords g 1, (mem_cellSliceSet_normalizedTubeChart_pathNormalizedCoords hg M IM IMem IO N S P z1 o1).1, by simp [pathNormalizedCoords, expHeightScaled], ⟨?_, (m2 1).2.1.2⟩,
      h21, h30⟩, rfl⟩
    rw [h21]; exact verticalInvChart_pathNormalizedCoords_one_mem_middlePiece P hg IMem
  · exact isArgChangePath_zero_of_arg_const β1 M.offFixedPiece 0 (fun s => (m1 s).2.1) (fun s => arg_normalizedTubeChart_pathInFaceCoords g s)
  · exact isArgChangePath_zero_of_arg_const β2 M.offFixedPiece π (fun s => (m2 s).2.1) (fun s => arg_normalizedTubeChart_pathNormalizedCoords s)
  · exact isArgChangePath_zero_of_arg_const β3 M.offFixedPiece 0 (fun s => (m3 s).2.1) (fun s => arg_normalizedTubeChart_facePath s)
  · exact fun s => ⟨(m1 s).2.2, (m2 s).2.2, (m3 s).2.2⟩

instance instFactFixedPieceInclusion [Fact ClosedPieceMapCompatible] [Fact TubeCoordMembership]
    [Fact OffFixedPieceCharacterization] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact ParameterBoundsHold] :
    Fact FirstEndCellArgLoop := ⟨firstEndCellArgLoop⟩

end MonopoleEquations.BubbleGluing
