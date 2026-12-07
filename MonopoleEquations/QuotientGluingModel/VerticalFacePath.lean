import MonopoleEquations.QuotientGluingModel.NormalizedTubePath
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.LevelConnectingPaths
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def pathUpperOffsetValue (g : GluingData) (s : ℝ) : ℝ := expHeightScaled g (72 - 108 * s - 2000 / 3)
def pathInFaceCoords (g : GluingData) (s : ℝ) : ComplexTwoSpace := (((expHeightScaled g (27 * s) : ℝ) : ℂ), ((basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) : ℝ) : ℂ))

theorem continuous_pathInFaceCoords (g : GluingData) : Continuous (pathInFaceCoords g) := by
  unfold pathInFaceCoords basePointTwoMulDivTwoAdd pathUpperOffsetValue expHeightScaled
  refine Continuous.prodMk (Complex.continuous_ofReal.comp (by fun_prop))
    (Complex.continuous_ofReal.comp ?_)
  exact Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)

section
variable (P : g.CutoffProfileProperties) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
include P hs0 hs1

theorem pathBaseValue_pos_and_abs_le : 0 < pathUpperOffsetValue g s ∧ |pathUpperOffsetValue g s| ≤ 1 / 100 := by
  have h := expHeightScaled_le_of_le_neg_one P (a := 72 - 108 * s - 2000 / 3) (by linarith)
  refine ⟨expHeightScaled_pos _, ?_⟩
  unfold pathUpperOffsetValue; rw [abs_of_pos (expHeightScaled_pos _)]; exact h

theorem basePointTwoMulDivTwoAdd_pathBaseValue_bounds : basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) ≠ 0 ∧ basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) ≠ 1 ∧ |basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s)| ≤ 1 / 50 ∧
    1 ≤ |2 / (2 * basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) - 1)| ∧ 1 ≤ |2 * (basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) - 1) / (basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) + 1)| :=
  basePointTwoMulDivTwoAdd_bounds (pathBaseValue_pos_and_abs_le P hs0 hs1).1.ne' (pathBaseValue_pos_and_abs_le P hs0 hs1).2

theorem scaledLogNorm_pathInFaceCoords_fst : g.scaledLogNorm (pathInFaceCoords g s).1 = 27 * s := scaledLogNorm_expHeightScaled P _

theorem neighborOffset_vertical_zero_pathInFaceCoords : g.neighborOffset .vertical 0 (pathInFaceCoords g s).2 = 72 - 108 * s := by
  show g.scaledLogNorm (transitionAtZero ((basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) : ℝ) : ℂ)) + 2000 / 3 = _
  rw [transitionAtZero_basePointTwoMulDivTwoAdd (pathBaseValue_pos_and_abs_le P hs0 hs1).2, pathUpperOffsetValue, scaledLogNorm_expHeightScaled P]; ring

theorem le_neighborOffset_vertical_one_pathInFaceCoords : 3000 ≤ g.neighborOffset .vertical 1 (pathInFaceCoords g s).2 := by
  show 3000 ≤ g.scaledLogNorm (transitionAtInfinity ((basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) : ℝ) : ℂ)) + 3000
  rw [transitionAtInfinity_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P (basePointTwoMulDivTwoAdd_pathBaseValue_bounds P hs0 hs1).2.2.2.1; linarith

theorem le_neighborOffset_vertical_two_pathInFaceCoords : 2000 / 3 ≤ g.neighborOffset .vertical 2 (pathInFaceCoords g s).2 := by
  show 2000 / 3 ≤ g.scaledLogNorm (localCoordAtOne ((basePointTwoMulDivTwoAdd (pathUpperOffsetValue g s) : ℝ) : ℂ)) + 2000 / 3
  rw [localCoordAtOne_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P (basePointTwoMulDivTwoAdd_pathBaseValue_bounds P hs0 hs1).2.2.2.2; linarith

theorem exists_sectors_chart_fromNormalized_pathInFaceCoords : ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
    (g.sectors 1).chart (g.fromNormalized .vertical (pathInFaceCoords g s)) = ((a : ℂ), (b : ℂ)) := by
  have hV := (pathBaseValue_pos_and_abs_le P hs0 hs1)
  set c := Real.exp (-g.depth / 2 - neckProfileAtZero (pathInFaceCoords g s).2) with hc
  have c0 : 0 < c := Real.exp_pos _
  have hq : 0 < g.expNegDepth := Real.exp_pos _
  have hQ : 0 < g.expNegTwoThirdsDepth := Real.exp_pos _
  have hE : 0 < expHeightScaled g (27 * s) := expHeightScaled_pos _
  refine ⟨-g.expNegDepth / (g.expNegTwoThirdsDepth * (expHeightScaled g (27 * s) * c)), g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * (expHeightScaled g (27 * s) * c) ^ 2 * pathUpperOffsetValue g s),
    by apply div_neg_of_neg_of_pos (by linarith) (by positivity),
    div_pos (by positivity) (mul_pos (by positivity) hV.1), ?_⟩
  have hv : transitionAtZero (pathInFaceCoords g s).2 = ((pathUpperOffsetValue g s : ℝ) : ℂ) := transitionAtZero_basePointTwoMulDivTwoAdd hV.2
  show ((-g.expNegDepth / (g.expNegTwoThirdsDepth * (g.fromNormalized .vertical (pathInFaceCoords g s)).1) : ℂ),
    (g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * (g.fromNormalized .vertical (pathInFaceCoords g s)).1 ^ 2 * transitionAtZero (g.fromNormalized .vertical (pathInFaceCoords g s)).2) : ℂ)) = _
  have e1 : (g.fromNormalized .vertical (pathInFaceCoords g s)).1 = ((expHeightScaled g (27 * s) * c : ℝ) : ℂ) := by
    show (pathInFaceCoords g s).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (pathInFaceCoords g s).2) : ℝ) : ℂ) = _
    rw [← hc]; simp [pathInFaceCoords]
  have e2 : (g.fromNormalized .vertical (pathInFaceCoords g s)).2 = (pathInFaceCoords g s).2 := rfl
  rw [e1, e2, hv]
  push_cast; rfl

end

theorem arg_normalizedTubeChart_pathInFaceCoords (g : GluingData) (s : ℝ) : arg (g.normalizedTubeChart .vertical (pathInFaceCoords g s)).1 = 0 := by
  rw [normalizedTubeChart_vertical_fst]
  show arg ((pathInFaceCoords g s).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (pathInFaceCoords g s).2) : ℝ) : ℂ)) = 0
  simp only [pathInFaceCoords]
  rw [← Complex.ofReal_mul, Complex.arg_ofReal_of_nonneg (by have := expHeightScaled_pos (g := g) (27 * s); positivity)]

theorem mem_cellSliceSet_normalizedTubeChart_pathInFaceCoords [ClosedFourManifold X] (hg : g.IsAdmissible) (M : QuotientModel g C X) (IM : ClosedPieceMapCompatible) (IMem : TubeCoordMembership)
    (IO : OffFixedPieceCharacterization) (N : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (P : g.CutoffProfileProperties) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pathInFaceCoords g s ∈ g.normalizedTubeDomain .vertical ∧ g.normalizedTubeChart .vertical (pathInFaceCoords g s) ∈ M.offFixedPiece ∧
      g.normalizedTubeChart .vertical (pathInFaceCoords g s) ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 0) cellPhase := by
  have hb := basePointTwoMulDivTwoAdd_pathBaseValue_bounds P hs0 hs1
  have l := scaledLogNorm_pathInFaceCoords_fst P hs0 hs1 (g := g)
  have e0 := neighborOffset_vertical_zero_pathInFaceCoords P hs0 hs1
  have e1 := le_neighborOffset_vertical_one_pathInFaceCoords P hs0 hs1
  have e2 := le_neighborOffset_vertical_two_pathInFaceCoords P hs0 hs1
  refine normalizedTubeChart_mem_cellSliceSet hg M IM IMem IO N S P 1 0 rfl rfl ⟨(show TubeFace.vertical ≠ .horizontalNeg by decide), (show TubeFace.vertical ≠ .horizontalDeck by decide)⟩
    (x := pathInFaceCoords g s) (by simp [pathInFaceCoords, (expHeightScaled_pos (g := g) _).ne']) (by simpa [pathInFaceCoords] using hb.1)
    (by simpa [pathInFaceCoords] using hb.2.1) (by rw [l]; linarith) (by rw [l]; linarith) ?_ ?_ ?_ ?_ (exists_sectors_chart_fromNormalized_pathInFaceCoords P hs0 hs1)
  · intro j'
    change 0 ≤ neighborLogRadius .vertical j' (g.scaledLogNorm (pathInFaceCoords g s).1) (g.neighborOffset .vertical j' (pathInFaceCoords g s).2)
    fin_cases j'
    · show 0 ≤ 3 * g.neighborOffset .vertical 0 (pathInFaceCoords g s).2 / 4 + g.scaledLogNorm (pathInFaceCoords g s).1
      rw [e0, l]; linarith
    · show 0 ≤ g.neighborOffset .vertical 1 (pathInFaceCoords g s).2
      linarith
    · show 0 ≤ g.scaledLogNorm (pathInFaceCoords g s).1 / 2 + 3 * g.neighborOffset .vertical 2 (pathInFaceCoords g s).2 / 8
      rw [l]; linarith
  · intro j' hj'
    change neighbor .vertical j' = .horizontalNeg ∨ neighbor .vertical j' = .horizontalDeck at hj'
    change 0 < neighborLogRadius .vertical j' (g.scaledLogNorm (pathInFaceCoords g s).1) (g.neighborOffset .vertical j' (pathInFaceCoords g s).2)
    fin_cases j'
    · simp [neighbor] at hj'
    · show 0 < g.neighborOffset .vertical 1 (pathInFaceCoords g s).2
      linarith
    · simp [neighbor] at hj'
  · show g.neighborOffset .vertical 0 (pathInFaceCoords g s).2 < 100
    rw [e0]; linarith
  · show ‖((g.neighborOffset .vertical 0 (pathInFaceCoords g s).2 / 4 - g.scaledLogNorm (pathInFaceCoords g s).1,
      -g.neighborOffset .vertical 0 (pathInFaceCoords g s).2 / 2 - 2 * g.scaledLogNorm (pathInFaceCoords g s).1) : ℝ × ℝ)‖ < 40
    rw [e0, l, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    refine max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

end MonopoleEquations.LevelConnectingPaths
