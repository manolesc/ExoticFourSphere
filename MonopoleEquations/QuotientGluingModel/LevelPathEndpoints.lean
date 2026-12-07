import MonopoleEquations.QuotientGluingModel.InvertedVerticalFacePath
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.LevelConnectingPaths
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

def upperLevelExpHeight (g : GluingData) : ℝ := expHeightScaled g (72 - 2000 / 3)
def upperLevelLeftPoint (g : GluingData) : ComplexTwoSpace := ((-1 : ℂ), ((basePointTwoAddDivTwoSub (upperLevelExpHeight g) : ℝ) : ℂ))
def lowerLevelBaseCoord (g : GluingData) : ℝ := -expHeightScaled g (1000 / 3 - 36)
def lowerLevelLeftPoint (g : GluingData) : ComplexTwoSpace := ((-1 : ℂ), ((lowerLevelBaseCoord g : ℝ) : ℂ))
def lowerLevelRightPoint (g : GluingData) : ComplexTwoSpace := ((1 : ℂ), ((lowerLevelBaseCoord g : ℝ) : ℂ))

section
variable (P : g.CutoffProfileProperties)
include P

theorem upperLevelExpHeight_pos_and_le : 0 < upperLevelExpHeight g ∧ upperLevelExpHeight g ≤ 1 / 100 := ⟨expHeightScaled_pos _, expHeightScaled_le_of_le_neg_one P (by norm_num)⟩

theorem lowerLevelBaseCoord_le : lowerLevelBaseCoord g ≤ -100 := by
  have := hundred_le_expHeightScaled_of_one_le P (g := g) (a := 1000 / 3 - 36) (by norm_num); unfold lowerLevelBaseCoord; linarith

theorem scaledLogNorm_lowerLevelBaseCoord : g.scaledLogNorm ((lowerLevelBaseCoord g : ℝ) : ℂ) = 1000 / 3 - 36 := scaledLogNorm_neg_expHeightScaled P _

theorem neighborOffset_horizontal_lowerLevelBaseCoord : g.neighborOffset .horizontal 0 ((lowerLevelBaseCoord g : ℝ) : ℂ) = 1000 / 3 - 36 + 500 ∧
    g.neighborOffset .horizontal 1 ((lowerLevelBaseCoord g : ℝ) : ℂ) = 36 ∧ 2000 ≤ g.neighborOffset .horizontal 2 ((lowerLevelBaseCoord g : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · show g.scaledLogNorm ((lowerLevelBaseCoord g : ℝ) : ℂ) + 500 = _; rw [scaledLogNorm_lowerLevelBaseCoord P]
  · show 1000 / 3 - g.scaledLogNorm ((lowerLevelBaseCoord g : ℝ) : ℂ) = _; rw [scaledLogNorm_lowerLevelBaseCoord P]; ring
  · show 2000 ≤ g.scaledLogNorm (localCoordAtOne ((lowerLevelBaseCoord g : ℝ) : ℂ)) + 2000
    rw [localCoordAtOne_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P (one_le_abs_two_mul_sub_one_div_add_one_of_le (lowerLevelBaseCoord_le P)); linarith

theorem neighborOffset_horizontalNegDeck_lowerLevelBaseCoord : g.neighborOffset .horizontalNegDeck 0 ((lowerLevelBaseCoord g : ℝ) : ℂ) = 1000 / 3 - 36 + 500 ∧
    g.neighborOffset .horizontalNegDeck 1 ((lowerLevelBaseCoord g : ℝ) : ℂ) = 36 ∧ 2000 ≤ g.neighborOffset .horizontalNegDeck 2 ((lowerLevelBaseCoord g : ℝ) : ℂ) := neighborOffset_horizontal_lowerLevelBaseCoord P

theorem neighborOffset_verticalInvDeck_upperLevelLeftPoint : 3000 ≤ g.neighborOffset .verticalInvDeck 0 (upperLevelLeftPoint g).2 ∧ 2000 / 3 ≤ g.neighborOffset .verticalInvDeck 1 (upperLevelLeftPoint g).2 ∧
    g.neighborOffset .verticalInvDeck 2 (upperLevelLeftPoint g).2 = 72 := by
  have h := upperLevelExpHeight_pos_and_le P
  have hb := basePointTwoAddDivTwoSub_bounds h.1 h.2
  refine ⟨?_, ?_, ?_⟩
  · show 3000 ≤ g.scaledLogNorm (transitionAtZero ((basePointTwoAddDivTwoSub (upperLevelExpHeight g) : ℝ) : ℂ)) + 3000
    rw [transitionAtZero_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P hb.2.2.2.1; linarith
  · show 2000 / 3 ≤ g.scaledLogNorm (transitionAtInfinity ((basePointTwoAddDivTwoSub (upperLevelExpHeight g) : ℝ) : ℂ)) + 2000 / 3
    rw [transitionAtInfinity_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P hb.2.2.2.2; linarith
  · show g.scaledLogNorm (localCoordAtOne ((basePointTwoAddDivTwoSub (upperLevelExpHeight g) : ℝ) : ℂ)) + 2000 / 3 = 72
    rw [localCoordAtOne_basePointTwoAddDivTwoSub (by rw [abs_of_pos h.1]; exact h.2), upperLevelExpHeight, scaledLogNorm_expHeightScaled P]; ring

theorem lowerLevelBaseCoord_ne_zero_and_ne_one : ((lowerLevelBaseCoord g : ℝ) : ℂ) ≠ 0 ∧ ((lowerLevelBaseCoord g : ℝ) : ℂ) ≠ 1 := by
  have := lowerLevelBaseCoord_le P (g := g)
  constructor <;> norm_cast <;> intro h <;> linarith

theorem upperLevelLeftPoint_snd_ne_zero_and_ne_one : (upperLevelLeftPoint g).2 ≠ 0 ∧ (upperLevelLeftPoint g).2 ≠ 1 := by
  have h := upperLevelExpHeight_pos_and_le P
  have hb := basePointTwoAddDivTwoSub_bounds h.1 h.2
  constructor <;> simp only [upperLevelLeftPoint] <;> norm_cast
  exacts [hb.1, hb.2.1]

theorem lowerLevelLeftPoint_mem_normalizedTubeDomain (N : g.TubeNeighborProperties) : lowerLevelLeftPoint g ∈ g.normalizedTubeDomain .horizontal := by
  have e := neighborOffset_horizontal_lowerLevelBaseCoord P
  refine N.mem_normalizedTubeDomain_of_bounds .horizontal (lowerLevelLeftPoint g) (by simp [lowerLevelLeftPoint]) (lowerLevelBaseCoord_ne_zero_and_ne_one P).1 (lowerLevelBaseCoord_ne_zero_and_ne_one P).2 ?_ ?_
  · show |g.scaledLogNorm (-1 : ℂ)| < 50; simp [GluingData.scaledLogNorm, logNorm]
  · intro j; fin_cases j
    · show -100 < g.neighborOffset .horizontal 0 ((lowerLevelBaseCoord g : ℝ) : ℂ); rw [e.1]; norm_num
    · show -100 < g.neighborOffset .horizontal 1 ((lowerLevelBaseCoord g : ℝ) : ℂ); rw [e.2.1]; norm_num
    · show -100 < g.neighborOffset .horizontal 2 ((lowerLevelBaseCoord g : ℝ) : ℂ); linarith [e.2.2]

theorem lowerLevelRightPoint_mem_normalizedTubeDomain (N : g.TubeNeighborProperties) : lowerLevelRightPoint g ∈ g.normalizedTubeDomain .horizontalNegDeck := by
  have e := neighborOffset_horizontalNegDeck_lowerLevelBaseCoord P
  refine N.mem_normalizedTubeDomain_of_bounds .horizontalNegDeck (lowerLevelRightPoint g) (by simp [lowerLevelRightPoint]) (lowerLevelBaseCoord_ne_zero_and_ne_one P).1 (lowerLevelBaseCoord_ne_zero_and_ne_one P).2 ?_ ?_
  · show |g.scaledLogNorm (1 : ℂ)| < 50; simp [GluingData.scaledLogNorm, logNorm]
  · intro j; fin_cases j
    · show -100 < g.neighborOffset .horizontalNegDeck 0 ((lowerLevelBaseCoord g : ℝ) : ℂ); rw [e.1]; norm_num
    · show -100 < g.neighborOffset .horizontalNegDeck 1 ((lowerLevelBaseCoord g : ℝ) : ℂ); rw [e.2.1]; norm_num
    · show -100 < g.neighborOffset .horizontalNegDeck 2 ((lowerLevelBaseCoord g : ℝ) : ℂ); linarith [e.2.2]

theorem upperLevelLeftPoint_mem_normalizedTubeDomain (N : g.TubeNeighborProperties) : upperLevelLeftPoint g ∈ g.normalizedTubeDomain .verticalInvDeck := by
  have e := neighborOffset_verticalInvDeck_upperLevelLeftPoint P
  refine N.mem_normalizedTubeDomain_of_bounds .verticalInvDeck (upperLevelLeftPoint g) (by simp [upperLevelLeftPoint]) (upperLevelLeftPoint_snd_ne_zero_and_ne_one P).1 (upperLevelLeftPoint_snd_ne_zero_and_ne_one P).2 ?_ ?_
  · show |g.scaledLogNorm (-1 : ℂ)| < 50; simp [GluingData.scaledLogNorm, logNorm]
  · intro j; fin_cases j
    · show -100 < g.neighborOffset .verticalInvDeck 0 (upperLevelLeftPoint g).2; linarith [e.1]
    · show -100 < g.neighborOffset .verticalInvDeck 1 (upperLevelLeftPoint g).2; linarith [e.2.1]
    · show -100 < g.neighborOffset .verticalInvDeck 2 (upperLevelLeftPoint g).2; rw [e.2.2]; norm_num

theorem horizontalChart_lowerLevelLeftPoint_mem_middlePiece (hg : g.IsAdmissible) (IMem : TubeCoordMembership) : g.normalizedTubeChart .horizontal (lowerLevelLeftPoint g) ∈ g.middlePieceAwayFromCorners := by
  have e := neighborOffset_horizontal_lowerLevelBaseCoord P
  refine ((IMem g hg .horizontal (lowerLevelLeftPoint g) (by simp [lowerLevelLeftPoint]) (lowerLevelBaseCoord_ne_zero_and_ne_one P).1 (lowerLevelBaseCoord_ne_zero_and_ne_one P).2).2.1 (by simp [lowerLevelLeftPoint])).2 ?_ |>.2
  intro j; fin_cases j
  · show (0 : ℝ) ≤ g.neighborOffset .horizontal 0 ((lowerLevelBaseCoord g : ℝ) : ℂ); rw [e.1]; norm_num
  · show (35 : ℝ) ≤ g.neighborOffset .horizontal 1 ((lowerLevelBaseCoord g : ℝ) : ℂ); rw [e.2.1]; norm_num
  · show (0 : ℝ) ≤ g.neighborOffset .horizontal 2 ((lowerLevelBaseCoord g : ℝ) : ℂ); linarith [e.2.2]

theorem verticalInvDeckChart_upperLevelLeftPoint_mem_middlePiece (hg : g.IsAdmissible) (IMem : TubeCoordMembership) : g.normalizedTubeChart .verticalInvDeck (upperLevelLeftPoint g) ∈ g.middlePieceAwayFromCorners := by
  have e := neighborOffset_verticalInvDeck_upperLevelLeftPoint P
  refine ((IMem g hg .verticalInvDeck (upperLevelLeftPoint g) (by simp [upperLevelLeftPoint]) (upperLevelLeftPoint_snd_ne_zero_and_ne_one P).1 (upperLevelLeftPoint_snd_ne_zero_and_ne_one P).2).2.1 (by simp [upperLevelLeftPoint])).2 ?_ |>.2
  intro j; fin_cases j
  · show (0 : ℝ) ≤ g.neighborOffset .verticalInvDeck 0 (upperLevelLeftPoint g).2; linarith [e.1]
  · show (35 : ℝ) ≤ g.neighborOffset .verticalInvDeck 1 (upperLevelLeftPoint g).2; linarith [e.2.1]
  · show (70 : ℝ) ≤ g.neighborOffset .verticalInvDeck 2 (upperLevelLeftPoint g).2; rw [e.2.2]; norm_num

theorem verticalInvChart_pathNormalizedCoords_one_mem_middlePiece (hg : g.IsAdmissible) (IMem : TubeCoordMembership) : g.normalizedTubeChart .verticalInv (pathNormalizedCoords g 1) ∈ g.middlePieceAwayFromCorners := by
  have z0 : (0 : ℝ) ≤ 1 := zero_le_one
  have o1 : (1 : ℝ) ≤ 1 := le_rfl
  have hb := basePointTwoMulDivTwoAdd_neg_negBaseValueAlongPath_bounds P z0 o1
  have e0 := neighborOffset_verticalInv_zero_pathNormalizedCoords P z0 o1
  have e1 := le_neighborOffset_verticalInv_one_pathNormalizedCoords P z0 o1
  have e2 := le_neighborOffset_verticalInv_two_pathNormalizedCoords P z0 o1
  refine ((IMem g hg .verticalInv (pathNormalizedCoords g 1) (by simp [pathNormalizedCoords, (expHeightScaled_pos (g := g) _).ne'])
    (by simpa [pathNormalizedCoords] using hb.1) (by simpa [pathNormalizedCoords] using hb.2.1)).2.1 ?_).2 ?_ |>.2
  · simp [pathNormalizedCoords, expHeightScaled]
  · intro j; fin_cases j
    · show (35 : ℝ) ≤ g.neighborOffset .verticalInv 0 (pathNormalizedCoords g 1).2; rw [e0]; norm_num
    · show (0 : ℝ) ≤ g.neighborOffset .verticalInv 1 (pathNormalizedCoords g 1).2; linarith
    · show (35 : ℝ) ≤ g.neighborOffset .verticalInv 2 (pathNormalizedCoords g 1).2; linarith

end

theorem verticalGluingMap_upperLevelLeftPoint (P : g.CutoffProfileProperties) : BubbleGluing.verticalGluingMap (upperLevelLeftPoint g) = pathInFaceCoords g 0 := by
  have hA : upperLevelExpHeight g = pathUpperOffsetValue g 0 := by unfold upperLevelExpHeight pathUpperOffsetValue; congr 1; ring
  have h0 := upperLevelExpHeight_pos_and_le P (g := g)
  have h1 : (2 : ℝ) + upperLevelExpHeight g ≠ 0 := by linarith
  have h2 : (2 : ℝ) - upperLevelExpHeight g ≠ 0 := by linarith
  have key : 1 - (basePointTwoAddDivTwoSub (upperLevelExpHeight g))⁻¹ = basePointTwoMulDivTwoAdd (pathUpperOffsetValue g 0) := by
    rw [← hA]; unfold basePointTwoAddDivTwoSub basePointTwoMulDivTwoAdd
    rw [inv_div]
    field_simp; ring
  refine Prod.ext ?_ ?_
  · simp [BubbleGluing.verticalGluingMap, upperLevelLeftPoint, pathInFaceCoords, expHeightScaled]
  · show 1 - ((basePointTwoAddDivTwoSub (upperLevelExpHeight g) : ℝ) : ℂ)⁻¹ = ((basePointTwoMulDivTwoAdd (pathUpperOffsetValue g 0) : ℝ) : ℂ)
    rw [← key]; push_cast; ring

theorem verticalFoldingMap_pathNormalizedCoords_one (P : g.CutoffProfileProperties) : BubbleGluing.verticalFoldingMap (pathNormalizedCoords g 1) = facePath g 0 := by
  have hA : negBaseValueAlongPath g 1 = pathLowerOffsetValue g 0 := by unfold negBaseValueAlongPath pathLowerOffsetValue; congr 1; ring
  have h0 := pathBaseValue_mem_Ioc P (g := g) (s := 0) le_rfl zero_le_one
  have h1 : (2 : ℝ) + pathLowerOffsetValue g 0 ≠ 0 := by linarith
  have h2 : (2 : ℝ) - pathLowerOffsetValue g 0 ≠ 0 := by linarith
  have key : 1 - basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g 1) = basePointTwoAddDivTwoSub (pathLowerOffsetValue g 0) := by
    rw [hA]; unfold basePointTwoAddDivTwoSub basePointTwoMulDivTwoAdd
    have h3 : (2 : ℝ) + -pathLowerOffsetValue g 0 ≠ 0 := by linarith
    field_simp; ring
  refine Prod.ext ?_ ?_
  · simp [BubbleGluing.verticalFoldingMap, pathNormalizedCoords, facePath, expHeightScaled]
  · show 1 - conj ((basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g 1) : ℝ) : ℂ) = ((basePointTwoAddDivTwoSub (pathLowerOffsetValue g 0) : ℝ) : ℂ)
    rw [Complex.conj_ofReal, ← key]; push_cast; ring

theorem horizontalGluingMap_lowerLevelLeftPoint : BubbleGluing.horizontalGluingMap (lowerLevelLeftPoint g) = lowerLevelRightPoint g := by
  refine Prod.ext ?_ ?_
  · simp [BubbleGluing.horizontalGluingMap, lowerLevelLeftPoint, lowerLevelRightPoint]
  · simp [BubbleGluing.horizontalGluingMap, lowerLevelLeftPoint, lowerLevelRightPoint, Complex.conj_ofReal]

end MonopoleEquations.LevelConnectingPaths
