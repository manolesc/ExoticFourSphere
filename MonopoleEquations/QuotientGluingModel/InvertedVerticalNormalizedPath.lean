import MonopoleEquations.QuotientGluingModel.VerticalFacePath
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.LevelConnectingPaths
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def negBaseValueAlongPath (g : GluingData) (s : ℝ) : ℝ := expHeightScaled g (-36 + 72 * s - 2000 / 3)

def pathNormalizedCoords (g : GluingData) (s : ℝ) : ComplexTwoSpace := (((expHeightScaled g (27 - 27 * s) : ℝ) : ℂ), ((basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) : ℝ) : ℂ))

theorem continuous_pathNormalizedCoords (P : g.CutoffProfileProperties) : Continuous fun s : I => pathNormalizedCoords g s := by
  unfold pathNormalizedCoords basePointTwoMulDivTwoAdd negBaseValueAlongPath
  refine Continuous.prodMk (Complex.continuous_ofReal.comp (by unfold expHeightScaled; fun_prop))
    (Complex.continuous_ofReal.comp ?_)
  refine Continuous.div (by unfold expHeightScaled; fun_prop) (by unfold expHeightScaled; fun_prop) (fun s => ?_)
  have := expHeightScaled_le_of_le_neg_one P (g := g) (a := -36 + 72 * (s : ℝ) - 2000 / 3) (by linarith [s.2.2])
  linarith

section
variable (P : g.CutoffProfileProperties) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
include P hs0 hs1

theorem negBaseValueAlongPath_pos_and_abs_neg_le : 0 < negBaseValueAlongPath g s ∧ |-negBaseValueAlongPath g s| ≤ 1 / 100 := by
  have h := expHeightScaled_le_of_le_neg_one P (a := -36 + 72 * s - 2000 / 3) (by linarith)
  refine ⟨expHeightScaled_pos _, ?_⟩
  unfold negBaseValueAlongPath; rw [abs_neg, abs_of_pos (expHeightScaled_pos _)]; exact h

theorem basePointTwoMulDivTwoAdd_neg_negBaseValueAlongPath_bounds : basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) ≠ 0 ∧ basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) ≠ 1 ∧ |basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s)| ≤ 1 / 50 ∧
    1 ≤ |2 / (2 * basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) - 1)| ∧ 1 ≤ |2 * (basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) - 1) / (basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) + 1)| :=
  basePointTwoMulDivTwoAdd_bounds (by linarith [(negBaseValueAlongPath_pos_and_abs_neg_le P hs0 hs1).1]) (negBaseValueAlongPath_pos_and_abs_neg_le P hs0 hs1).2

theorem scaledLogNorm_pathNormalizedCoords_fst : g.scaledLogNorm (pathNormalizedCoords g s).1 = 27 - 27 * s := scaledLogNorm_expHeightScaled P _

theorem neighborOffset_verticalInv_zero_pathNormalizedCoords : g.neighborOffset .verticalInv 0 (pathNormalizedCoords g s).2 = -36 + 72 * s := by
  show g.scaledLogNorm (transitionAtZero ((basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) : ℝ) : ℂ)) + 2000 / 3 = _
  rw [transitionAtZero_basePointTwoMulDivTwoAdd (negBaseValueAlongPath_pos_and_abs_neg_le P hs0 hs1).2, negBaseValueAlongPath, scaledLogNorm_neg_expHeightScaled P]; ring

theorem le_neighborOffset_verticalInv_one_pathNormalizedCoords : 1000 ≤ g.neighborOffset .verticalInv 1 (pathNormalizedCoords g s).2 := by
  show 1000 ≤ g.scaledLogNorm (transitionAtInfinity ((basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) : ℝ) : ℂ)) + 1000
  rw [transitionAtInfinity_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P (basePointTwoMulDivTwoAdd_neg_negBaseValueAlongPath_bounds P hs0 hs1).2.2.2.1; linarith

theorem le_neighborOffset_verticalInv_two_pathNormalizedCoords : 2000 / 3 ≤ g.neighborOffset .verticalInv 2 (pathNormalizedCoords g s).2 := by
  show 2000 / 3 ≤ g.scaledLogNorm (localCoordAtOne ((basePointTwoMulDivTwoAdd (-negBaseValueAlongPath g s) : ℝ) : ℂ)) + 2000 / 3
  rw [localCoordAtOne_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P (basePointTwoMulDivTwoAdd_neg_negBaseValueAlongPath_bounds P hs0 hs1).2.2.2.2; linarith

theorem exists_sectors_chart_fromNormalized_pathNormalizedCoords : ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
    (g.sectors 2).chart (g.fromNormalized .verticalInv (pathNormalizedCoords g s)) = ((a : ℂ), (b : ℂ)) := by
  have hV := (negBaseValueAlongPath_pos_and_abs_neg_le P hs0 hs1)
  set c := Real.exp (-g.depth / 2 - neckProfileAtZero (pathNormalizedCoords g s).2) with hc
  have c0 : 0 < c := Real.exp_pos _
  have hq : 0 < g.expNegDepth := Real.exp_pos _
  have hQ : 0 < g.expNegTwoThirdsDepth := Real.exp_pos _
  have hE : 0 < expHeightScaled g (27 - 27 * s) := expHeightScaled_pos _
  refine ⟨-g.expNegDepth / (g.expNegTwoThirdsDepth * (expHeightScaled g (27 - 27 * s) * c)), negBaseValueAlongPath g s / g.expNegTwoThirdsDepth,
    by apply div_neg_of_neg_of_pos (by linarith) (by positivity), div_pos hV.1 hQ, ?_⟩
  have hv : transitionAtZero (pathNormalizedCoords g s).2 = ((-negBaseValueAlongPath g s : ℝ) : ℂ) := transitionAtZero_basePointTwoMulDivTwoAdd hV.2
  show ((-g.expNegDepth / (g.expNegTwoThirdsDepth * conj (g.fromNormalized .verticalInv (pathNormalizedCoords g s)).1) : ℂ),
    (-conj (transitionAtZero (g.fromNormalized .verticalInv (pathNormalizedCoords g s)).2) / g.expNegTwoThirdsDepth : ℂ)) = _
  have e1 : (g.fromNormalized .verticalInv (pathNormalizedCoords g s)).1 = ((expHeightScaled g (27 - 27 * s) * c : ℝ) : ℂ) := by
    show (pathNormalizedCoords g s).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (pathNormalizedCoords g s).2) : ℝ) : ℂ) = _
    rw [← hc]; simp [pathNormalizedCoords]
  have e2 : (g.fromNormalized .verticalInv (pathNormalizedCoords g s)).2 = (pathNormalizedCoords g s).2 := rfl
  rw [e1, e2, hv, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast; ring_nf

end

theorem arg_normalizedTubeChart_pathNormalizedCoords (s : ℝ) : arg (g.normalizedTubeChart .verticalInv (pathNormalizedCoords g s)).1 = π := by
  rw [normalizedTubeChart_verticalInv_fst]
  have e1 : (g.fromNormalized .verticalInv (pathNormalizedCoords g s)).1 = ((expHeightScaled g (27 - 27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (pathNormalizedCoords g s).2) : ℝ) : ℂ) := by
    show (pathNormalizedCoords g s).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (pathNormalizedCoords g s).2) : ℝ) : ℂ) = _
    simp [pathNormalizedCoords]
  rw [e1, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
  apply Complex.arg_ofReal_of_neg
  have := expHeightScaled_pos (g := g) (27 - 27 * s)
  have := Real.exp_pos (-g.depth / 2 - neckProfileAtZero (pathNormalizedCoords g s).2)
  have : 0 < (expHeightScaled g (27 - 27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (pathNormalizedCoords g s).2))⁻¹ := by positivity
  linarith

theorem mem_cellSliceSet_normalizedTubeChart_pathNormalizedCoords [ClosedFourManifold X] (hg : g.IsAdmissible) (M : QuotientModel g C X) (IM : ClosedPieceMapCompatible) (IMem : TubeCoordMembership)
    (IO : OffFixedPieceCharacterization) (N : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (P : g.CutoffProfileProperties) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pathNormalizedCoords g s ∈ g.normalizedTubeDomain .verticalInv ∧ g.normalizedTubeChart .verticalInv (pathNormalizedCoords g s) ∈ M.offFixedPiece ∧
      g.normalizedTubeChart .verticalInv (pathNormalizedCoords g s) ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 0) cellPhase := by
  have hb := basePointTwoMulDivTwoAdd_neg_negBaseValueAlongPath_bounds P hs0 hs1
  have l := scaledLogNorm_pathNormalizedCoords_fst P hs0 hs1 (g := g)
  have e0 := neighborOffset_verticalInv_zero_pathNormalizedCoords P hs0 hs1
  have e1 := le_neighborOffset_verticalInv_one_pathNormalizedCoords P hs0 hs1
  have e2 := le_neighborOffset_verticalInv_two_pathNormalizedCoords P hs0 hs1
  refine normalizedTubeChart_mem_cellSliceSet hg M IM IMem IO N S P 2 0 rfl rfl
    ⟨(show TubeFace.verticalInv ≠ .horizontalNeg by decide), (show TubeFace.verticalInv ≠ .horizontalDeck by decide)⟩
    (x := pathNormalizedCoords g s) (by simp [pathNormalizedCoords, (expHeightScaled_pos (g := g) _).ne']) (by simpa [pathNormalizedCoords] using hb.1)
    (by simpa [pathNormalizedCoords] using hb.2.1) (by rw [l]; linarith) (by rw [l]; linarith) ?_ ?_ ?_ ?_ (exists_sectors_chart_fromNormalized_pathNormalizedCoords P hs0 hs1)
  · intro j'
    change 0 ≤ neighborLogRadius .verticalInv j' (g.scaledLogNorm (pathNormalizedCoords g s).1) (g.neighborOffset .verticalInv j' (pathNormalizedCoords g s).2)
    fin_cases j'
    · show 0 ≤ 3 * g.neighborOffset .verticalInv 0 (pathNormalizedCoords g s).2 / 4 + g.scaledLogNorm (pathNormalizedCoords g s).1
      rw [e0, l]; linarith
    · show 0 ≤ g.neighborOffset .verticalInv 1 (pathNormalizedCoords g s).2
      linarith
    · show 0 ≤ g.scaledLogNorm (pathNormalizedCoords g s).1 / 2 + 3 * g.neighborOffset .verticalInv 2 (pathNormalizedCoords g s).2 / 8
      rw [l]; linarith
  · intro j' hj'
    change neighbor .verticalInv j' = .horizontalNeg ∨ neighbor .verticalInv j' = .horizontalDeck at hj'
    fin_cases j' <;> simp [neighbor] at hj'
  · show g.neighborOffset .verticalInv 0 (pathNormalizedCoords g s).2 < 100
    rw [e0]; linarith
  · show ‖((g.neighborOffset .verticalInv 0 (pathNormalizedCoords g s).2 / 4 - g.scaledLogNorm (pathNormalizedCoords g s).1, g.neighborOffset .verticalInv 0 (pathNormalizedCoords g s).2) : ℝ × ℝ)‖ < 40
    rw [e0, l, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    refine max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

end MonopoleEquations.LevelConnectingPaths
