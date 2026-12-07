import MonopoleEquations.QuotientGluingModel.SectorPathInvertedDeckPreimage
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData}

theorem continuous_sectorInFaceCoords : Continuous (sectorInFaceCoords g) := by
  unfold sectorInFaceCoords
  refine Continuous.prodMk (continuous_ofReal.comp (by unfold expMulHeightUnit; fun_prop))
    (continuous_ofReal.comp ?_)
  unfold twoSubDivTwoAdd expMulHeightUnit
  exact Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)

theorem continuous_sectorNormalizedCoords : Continuous (sectorNormalizedCoords g) := by
  unfold sectorNormalizedCoords
  refine Continuous.prodMk (continuous_ofReal.comp (by unfold expMulHeightUnit; fun_prop)).neg
    (continuous_ofReal.comp ?_)
  unfold twoMulDivTwoAdd expMulHeightUnit
  exact Continuous.div (by fun_prop) (by fun_prop) (fun s => by positivity)

theorem continuous_sectorPath : Continuous (sectorPath g) := by
  unfold sectorPath
  refine Continuous.prodMk (continuous_ofReal.comp (by unfold expMulHeightUnit; fun_prop)).neg
    (continuous_ofReal.comp ?_)
  unfold halfAddInv expMulHeightUnit
  exact continuous_const.add (Continuous.div continuous_const (by fun_prop) (fun s => by positivity))

def sectorEndBoundaryPoint (g : GluingData) : ComplexTwoSpace := (1, (twoSubDivTwoAdd (expMulHeightUnit g (72 - 2000 / 3)) : ℂ))

theorem verticalFoldingMap_sectorEndBoundaryPoint : verticalFoldingMap (sectorEndBoundaryPoint g) = sectorNormalizedCoords g 0 := by
  have ha := expMulHeightUnit_pos (g := g) (72 - 2000 / 3)
  refine Prod.ext ?_ ?_
  · show -(conj (1 : ℂ))⁻¹ = -(expMulHeightUnit g (27 * 0) : ℂ)
    simp [expMulHeightUnit]
  · show 1 - conj ((twoSubDivTwoAdd (expMulHeightUnit g (72 - 2000 / 3)) : ℝ) : ℂ) = (twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * 0 - 2000 / 3)) : ℂ)
    rw [Complex.conj_ofReal, show (72 : ℝ) - 108 * 0 - 2000 / 3 = 72 - 2000 / 3 by ring,
      ← one_sub_twoSubDivTwoAdd ha]
    push_cast; ring

theorem verticalGluingMap_sectorPath_one : verticalGluingMap (sectorPath g 1) = sectorInFaceCoords g 0 := by
  have hc := expMulHeightUnit_pos (g := g) (72 * 1 - 36 - 2000 / 3)
  refine Prod.ext ?_ ?_
  · show -(-(expMulHeightUnit g (27 - 27 * 1) : ℂ))⁻¹ = (expMulHeightUnit g (27 * 0) : ℂ)
    simp [expMulHeightUnit]
  · show 1 - ((halfAddInv (expMulHeightUnit g (72 * 1 - 36 - 2000 / 3)) : ℝ) : ℂ)⁻¹ = (twoSubDivTwoAdd (expMulHeightUnit g (36 - 72 * 0 - 2000 / 3)) : ℂ)
    rw [show (36 : ℝ) - 72 * 0 - 2000 / 3 = 72 * 1 - 36 - 2000 / 3 by ring, ← one_sub_inv_halfAddInv hc]
    push_cast; ring

theorem exists_pos_normalizedTubeChart_verticalDeck_fst_eq_neg (s : ℝ) : ∃ a : ℝ, 0 < a ∧ (g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g s)).1 = -(a : ℂ) :=
  ⟨expMulHeightUnit g (27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (sectorNormalizedCoords g s).2), mul_pos (expMulHeightUnit_pos _) (Real.exp_pos _), by
    show (g.fromNormalized .verticalDeck (sectorNormalizedCoords g s)).1 = _
    simp only [GluingData.fromNormalized, sectorNormalizedCoords]; push_cast; ring⟩

theorem exists_pos_normalizedTubeChart_verticalInvDeck_fst_eq (s : ℝ) : ∃ a : ℝ, 0 < a ∧ (g.normalizedTubeChart .verticalInvDeck (sectorPath g s)).1 = (a : ℂ) :=
  ⟨(expMulHeightUnit g (27 - 27 * s) * Real.exp (-g.depth / 2 - neckProfileAtInfinity (sectorPath g s).2))⁻¹,
    inv_pos.mpr (mul_pos (expMulHeightUnit_pos _) (Real.exp_pos _)), by
    show (-(g.fromNormalized .verticalInvDeck (sectorPath g s)).1)⁻¹ = _
    simp only [GluingData.fromNormalized, sectorPath]; push_cast; ring⟩
end

section
variable {g : GluingData} (hg : g.IsAdmissible) [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.ParameterBoundsHold]
include hg

theorem sectorEndBoundaryPoint_chart_mem_middlePieceAwayFromCorners : sectorEndBoundaryPoint g ∈ g.normalizedTubeDomain .verticalDeck ∧ g.normalizedTubeChart .verticalDeck (sectorEndBoundaryPoint g) ∈ g.middlePieceAwayFromCorners := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have ha := expMulHeightUnit_pos (g := g) (72 - 2000 / 3)
  have hs : expMulHeightUnit g (72 - 2000 / 3) ≤ 1 / 100 := expMulHeightUnit_le_of_le_neg hP (by norm_num)
  obtain ⟨b1, b2⟩ := twoSubDivTwoAdd_mem_Ico ha hs
  have hr := hundred_le_heightUnit hP
  apply normalizedTubeChart_mem_middlePieceAwayFromCorners hg .verticalDeck
  · show (1 : ℂ) ≠ 0; exact one_ne_zero
  · show ((twoSubDivTwoAdd (expMulHeightUnit g (72 - 2000 / 3)) : ℝ) : ℂ) ≠ 0; exact_mod_cast (show twoSubDivTwoAdd _ ≠ 0 by linarith)
  · show ((twoSubDivTwoAdd (expMulHeightUnit g (72 - 2000 / 3)) : ℝ) : ℂ) ≠ 1; exact_mod_cast (show twoSubDivTwoAdd _ ≠ 1 by linarith)
  · show ‖(1 : ℂ)‖ = 1; simp
  · intro j; fin_cases j
    · simp [cutLevel, GluingData.neighborOffset, sectorEndBoundaryPoint]
      have := logNorm_transitionAtZero_nonneg_of_near_one b1 b2; unfold GluingData.scaledLogNorm
      have : 0 ≤ logNorm (transitionAtZero ↑(twoSubDivTwoAdd (expMulHeightUnit g (72 - 2000 / 3)))) / g.heightUnit := by positivity
      linarith
    · simp [cutLevel, GluingData.neighborOffset, sectorEndBoundaryPoint]
      have := logNorm_transitionAtInfinity_nonneg_of_near_one b1 b2; unfold GluingData.scaledLogNorm; positivity
    · simp [cutLevel, GluingData.neighborOffset, sectorEndBoundaryPoint]
      rw [localCoordAtOne_twoSubDivTwoAdd ha, scaledLogNorm_neg_expMulHeightUnit hP]; norm_num

theorem sectorPath_one_chart_mem_middlePieceAwayFromCorners : sectorPath g 1 ∈ g.normalizedTubeDomain .verticalInvDeck ∧ g.normalizedTubeChart .verticalInvDeck (sectorPath g 1) ∈ g.middlePieceAwayFromCorners := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  obtain ⟨n1, n2, n3⟩ := sectorPath_ne_zero_and_ne_one hP (s := 1) le_rfl
  obtain ⟨e0, e1, e2⟩ := neighborOffset_sectorPath_snd hP (s := 1) le_rfl
  apply normalizedTubeChart_mem_middlePieceAwayFromCorners hg .verticalInvDeck n1 n2 n3
  · show ‖-(expMulHeightUnit g (27 - 27 * 1) : ℂ)‖ = 1; simp [expMulHeightUnit]
  · intro j; fin_cases j
    · simp [cutLevel]; linarith
    · simp [cutLevel]; rw [e1]; norm_num
    · simp [cutLevel]; linarith
end
end MonopoleEquations.SectorPaths
