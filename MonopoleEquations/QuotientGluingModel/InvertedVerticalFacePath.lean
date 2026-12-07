import MonopoleEquations.QuotientGluingModel.InvertedVerticalNormalizedPath
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.LevelConnectingPaths
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def pathLowerOffsetValue (g : GluingData) (s : ℝ) : ℝ := expHeightScaled g (36 - 72 * s - 2000 / 3)

def facePath (g : GluingData) (s : ℝ) : ComplexTwoSpace := (((-expHeightScaled g (27 * s) : ℝ) : ℂ), ((basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) : ℝ) : ℂ))

theorem continuous_facePath (P : g.CutoffProfileProperties) : Continuous fun s : I => facePath g s := by
  unfold facePath basePointTwoAddDivTwoSub pathLowerOffsetValue
  refine Continuous.prodMk (Complex.continuous_ofReal.comp (by unfold expHeightScaled; fun_prop))
    (Complex.continuous_ofReal.comp ?_)
  refine Continuous.div (by unfold expHeightScaled; fun_prop) (by unfold expHeightScaled; fun_prop) (fun s => ?_)
  have := expHeightScaled_le_of_le_neg_one P (g := g) (a := 36 - 72 * (s : ℝ) - 2000 / 3) (by linarith [s.2.1])
  linarith

section
variable (P : g.CutoffProfileProperties) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
include P hs0 hs1

theorem pathBaseValue_mem_Ioc : 0 < pathLowerOffsetValue g s ∧ pathLowerOffsetValue g s ≤ 1 / 100 :=
  ⟨expHeightScaled_pos _, expHeightScaled_le_of_le_neg_one P (a := 36 - 72 * s - 2000 / 3) (by linarith)⟩

theorem basePointTwoAddDivTwoSub_pathBaseValue_bounds : basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) ≠ 0 ∧ basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) ≠ 1 ∧ |basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) - 1| ≤ 2 * pathLowerOffsetValue g s ∧
    1 ≤ |2 * basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) / (2 - basePointTwoAddDivTwoSub (pathLowerOffsetValue g s))| ∧ 1 ≤ |2 / (2 * basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) - 1)| :=
  basePointTwoAddDivTwoSub_bounds (pathBaseValue_mem_Ioc P hs0 hs1).1 (pathBaseValue_mem_Ioc P hs0 hs1).2

theorem scaledLogNorm_facePath_fst : g.scaledLogNorm (facePath g s).1 = 27 * s := scaledLogNorm_neg_expHeightScaled P _

theorem le_neighborOffset_verticalInv_zero_facePath : 2000 / 3 ≤ g.neighborOffset .verticalInv 0 (facePath g s).2 := by
  show 2000 / 3 ≤ g.scaledLogNorm (transitionAtZero ((basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) : ℝ) : ℂ)) + 2000 / 3
  rw [transitionAtZero_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P (basePointTwoAddDivTwoSub_pathBaseValue_bounds P hs0 hs1).2.2.2.1; linarith

theorem le_neighborOffset_verticalInv_one_facePath : 1000 ≤ g.neighborOffset .verticalInv 1 (facePath g s).2 := by
  show 1000 ≤ g.scaledLogNorm (transitionAtInfinity ((basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) : ℝ) : ℂ)) + 1000
  rw [transitionAtInfinity_ofReal]; have := scaledLogNorm_nonneg_of_one_le_abs P (basePointTwoAddDivTwoSub_pathBaseValue_bounds P hs0 hs1).2.2.2.2; linarith

theorem neighborOffset_verticalInv_two_facePath : g.neighborOffset .verticalInv 2 (facePath g s).2 = 36 - 72 * s := by
  show g.scaledLogNorm (localCoordAtOne ((basePointTwoAddDivTwoSub (pathLowerOffsetValue g s) : ℝ) : ℂ)) + 2000 / 3 = _
  have h := pathBaseValue_mem_Ioc P hs0 hs1
  rw [localCoordAtOne_basePointTwoAddDivTwoSub (by rw [abs_of_pos h.1]; exact h.2), pathLowerOffsetValue, scaledLogNorm_expHeightScaled P]; ring

theorem exists_sectors_chart_fromNormalized_facePath : ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
    (g.sectors 0).chart (g.fromNormalized .verticalInv (facePath g s)) = ((a : ℂ), (b : ℂ)) := by
  have hA := (pathBaseValue_mem_Ioc P hs0 hs1)
  set c := Real.exp (-g.depth / 2 - neckProfileAtZero (facePath g s).2) with hc
  have c0 : 0 < c := Real.exp_pos _
  have hQ : 0 < g.expNegTwoThirdsDepth := Real.exp_pos _
  have hE : 0 < expHeightScaled g (27 * s) := expHeightScaled_pos _
  refine ⟨-expHeightScaled g (27 * s) * c / g.expNegTwoThirdsDepth, pathLowerOffsetValue g s / g.expNegTwoThirdsDepth,
    div_neg_of_neg_of_pos (by nlinarith) hQ, div_pos hA.1 hQ, ?_⟩
  have hv : localCoordAtOne (facePath g s).2 = ((pathLowerOffsetValue g s : ℝ) : ℂ) := localCoordAtOne_basePointTwoAddDivTwoSub (by rw [abs_of_pos hA.1]; exact hA.2)
  show (((g.fromNormalized .verticalInv (facePath g s)).1 / g.expNegTwoThirdsDepth : ℂ), (localCoordAtOne (g.fromNormalized .verticalInv (facePath g s)).2 / g.expNegTwoThirdsDepth : ℂ)) = _
  have e1 : (g.fromNormalized .verticalInv (facePath g s)).1 = ((-expHeightScaled g (27 * s) * c : ℝ) : ℂ) := by
    show (facePath g s).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (facePath g s).2) : ℝ) : ℂ) = _
    rw [← hc]; simp [facePath]
  have e2 : (g.fromNormalized .verticalInv (facePath g s)).2 = (facePath g s).2 := rfl
  rw [e1, e2, hv]
  push_cast; ring_nf

end

theorem arg_normalizedTubeChart_facePath (s : ℝ) : arg (g.normalizedTubeChart .verticalInv (facePath g s)).1 = 0 := by
  rw [normalizedTubeChart_verticalInv_fst]
  have e1 : (g.fromNormalized .verticalInv (facePath g s)).1 = ((-expHeightScaled g (27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (facePath g s).2) : ℝ) : ℂ) := by
    show (facePath g s).1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero (facePath g s).2) : ℝ) : ℂ) = _
    simp [facePath]
  rw [e1, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
  apply Complex.arg_ofReal_of_nonneg
  have := expHeightScaled_pos (g := g) (27 * s)
  have := Real.exp_pos (-g.depth / 2 - neckProfileAtZero (facePath g s).2)
  have : 0 < (expHeightScaled g (27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (facePath g s).2))⁻¹ := by positivity
  rw [neg_mul, inv_neg, neg_neg]; linarith

theorem mem_cellSliceSet_normalizedTubeChart_facePath [ClosedFourManifold X] (hg : g.IsAdmissible) (M : QuotientModel g C X) (IM : ClosedPieceMapCompatible) (IMem : TubeCoordMembership)
    (IO : OffFixedPieceCharacterization) (N : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (P : g.CutoffProfileProperties) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    facePath g s ∈ g.normalizedTubeDomain .verticalInv ∧ g.normalizedTubeChart .verticalInv (facePath g s) ∈ M.offFixedPiece ∧
      g.normalizedTubeChart .verticalInv (facePath g s) ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 0) cellPhase := by
  have hb := basePointTwoAddDivTwoSub_pathBaseValue_bounds P hs0 hs1
  have l := scaledLogNorm_facePath_fst P hs0 hs1 (g := g)
  have e0 := le_neighborOffset_verticalInv_zero_facePath P hs0 hs1
  have e1 := le_neighborOffset_verticalInv_one_facePath P hs0 hs1
  have e2 := neighborOffset_verticalInv_two_facePath P hs0 hs1
  refine normalizedTubeChart_mem_cellSliceSet hg M IM IMem IO N S P 0 2 rfl rfl
    ⟨(show TubeFace.verticalInv ≠ .horizontalNeg by decide), (show TubeFace.verticalInv ≠ .horizontalDeck by decide)⟩
    (x := facePath g s) (by simp [facePath, (expHeightScaled_pos (g := g) _).ne']) (by simpa [facePath] using hb.1)
    (by simpa [facePath] using hb.2.1) (by rw [l]; linarith) (by rw [l]; linarith) ?_ ?_ ?_ ?_ (exists_sectors_chart_fromNormalized_facePath P hs0 hs1)
  · intro j'
    change 0 ≤ neighborLogRadius .verticalInv j' (g.scaledLogNorm (facePath g s).1) (g.neighborOffset .verticalInv j' (facePath g s).2)
    fin_cases j'
    · show 0 ≤ 3 * g.neighborOffset .verticalInv 0 (facePath g s).2 / 4 + g.scaledLogNorm (facePath g s).1
      rw [l]; linarith
    · show 0 ≤ g.neighborOffset .verticalInv 1 (facePath g s).2
      linarith
    · show 0 ≤ g.scaledLogNorm (facePath g s).1 / 2 + 3 * g.neighborOffset .verticalInv 2 (facePath g s).2 / 8
      rw [l, e2]; linarith
  · intro j' hj'
    change neighbor .verticalInv j' = .horizontalNeg ∨ neighbor .verticalInv j' = .horizontalDeck at hj'
    fin_cases j' <;> simp [neighbor] at hj'
  · show g.neighborOffset .verticalInv 2 (facePath g s).2 < 100
    rw [e2]; linarith
  · show ‖((g.scaledLogNorm (facePath g s).1 + g.neighborOffset .verticalInv 2 (facePath g s).2 / 4, g.neighborOffset .verticalInv 2 (facePath g s).2) : ℝ × ℝ)‖ < 40
    rw [e2, l, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    refine max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

end MonopoleEquations.LevelConnectingPaths
