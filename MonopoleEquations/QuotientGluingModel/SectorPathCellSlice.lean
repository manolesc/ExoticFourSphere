import MonopoleEquations.QuotientGluingModel.SectorPathNormalizedCoords
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData}

def sectorPath (g : GluingData) (s : ℝ) : ComplexTwoSpace := (-(expMulHeightUnit g (27 - 27 * s) : ℂ), (halfAddInv (expMulHeightUnit g (72 * s - 36 - 2000 / 3)) : ℂ))

variable (hP : g.CutoffProfileProperties)
include hP

theorem expMulHeightUnit_sectorPath_bounds {s : ℝ} (h1 : s ≤ 1) :
    0 < expMulHeightUnit g (72 * s - 36 - 2000 / 3) ∧ expMulHeightUnit g (72 * s - 36 - 2000 / 3) ≤ 1 / 100 :=
  ⟨expMulHeightUnit_pos _, expMulHeightUnit_le_of_le_neg hP (by linarith)⟩

theorem le_halfAddInv_expMulHeightUnit {s : ℝ} (h1 : s ≤ 1) : 10 ≤ halfAddInv (expMulHeightUnit g (72 * s - 36 - 2000 / 3)) :=
  ten_le_halfAddInv (expMulHeightUnit_sectorPath_bounds hP h1).1 (expMulHeightUnit_sectorPath_bounds hP h1).2

theorem sectorPath_ne_zero_and_ne_one {s : ℝ} (h1 : s ≤ 1) :
    (sectorPath g s).1 ≠ 0 ∧ (sectorPath g s).2 ≠ 0 ∧ (sectorPath g s).2 ≠ 1 := by
  have b1 := le_halfAddInv_expMulHeightUnit hP h1
  refine ⟨by simp only [sectorPath, neg_ne_zero]; exact_mod_cast (expMulHeightUnit_pos _).ne', ?_, ?_⟩
  · simp only [sectorPath]; exact_mod_cast (show halfAddInv _ ≠ 0 by linarith)
  · simp only [sectorPath]; exact_mod_cast (show halfAddInv _ ≠ 1 by linarith)

theorem scaledLogNorm_sectorPath_fst (s : ℝ) : g.scaledLogNorm (sectorPath g s).1 = 27 - 27 * s := scaledLogNorm_neg_expMulHeightUnit hP _

theorem neighborOffset_sectorPath_snd {s : ℝ} (h1 : s ≤ 1) : 3000 ≤ g.neighborOffset .verticalInvDeck 0 (sectorPath g s).2 ∧
    g.neighborOffset .verticalInvDeck 1 (sectorPath g s).2 = 72 * s - 36 ∧ 2000 / 3 ≤ g.neighborOffset .verticalInvDeck 2 (sectorPath g s).2 := by
  have b1 := le_halfAddInv_expMulHeightUnit hP h1
  refine ⟨?_, ?_, ?_⟩
  · simp only [GluingData.neighborOffset, sectorPath]
    simp
    have := logNorm_transitionAtZero_nonneg_of_ten_le b1; unfold GluingData.scaledLogNorm; have := hundred_le_heightUnit hP; positivity
  · simp only [GluingData.neighborOffset, sectorPath]
    simp
    rw [transitionAtInfinity_halfAddInv (expMulHeightUnit_sectorPath_bounds hP h1).1, scaledLogNorm_expMulHeightUnit hP]; ring
  · simp only [GluingData.neighborOffset, sectorPath]
    simp
    have := logNorm_localCoordAtOne_nonneg_of_ten_le b1; unfold GluingData.scaledLogNorm; have := hundred_le_heightUnit hP; positivity
end

section
variable {g : GluingData} (hg : g.IsAdmissible) {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X) [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.ClosedPieceMapCompatible]
  [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold]
include hg

theorem sectorPath_mem_cellSliceSet {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    sectorPath g s ∈ g.normalizedTubeDomain .verticalInvDeck ∧ g.normalizedTubeChart .verticalInvDeck (sectorPath g s) ∈ g.setOfLogRadiusGe 0 ∧ (0 < s → g.normalizedTubeChart .verticalInvDeck (sectorPath g s) ∈ M.offFixedPiece) ∧
    g.normalizedTubeChart .verticalInvDeck (sectorPath g s) ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 1) sliceTorusPoint ∧
    phase (g.normalizedTubeChart .verticalInvDeck (sectorPath g s)).1 = Circle.exp 0 := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  obtain ⟨n1, n2, n3⟩ := sectorPath_ne_zero_and_ne_one hP h1
  obtain ⟨e0, e1, e2⟩ := neighborOffset_sectorPath_snd hP h1
  have hl := scaledLogNorm_sectorPath_fst hP (g := g) s
  obtain ⟨hd, hPP⟩ := normalizedTubeChart_mem_setOfLogRadiusGe hg .verticalInvDeck n1 n2 n3 (by rw [hl]; linarith) (by rw [hl]; linarith)
    (by intro j; fin_cases j <;> simp [neighborLogRadius, hl, e1] <;> linarith)
  have hY : 0 < s → g.normalizedTubeChart .verticalInvDeck (sectorPath g s) ∈ M.offFixedPiece := by
    intro hs0
    apply mem_offFixedPiece_of_truncLogRadius_pos hg M hPP
    · apply truncLogRadius_normalizedTubeChart_pos hg .verticalInvDeck .horizontalNeg (by decide) hd
      intro j hj; fin_cases j <;> simp [neighbor] at hj <;> simp [neighborLogRadius, hl, e1] <;> linarith
    · apply truncLogRadius_normalizedTubeChart_pos hg .verticalInvDeck .horizontalDeck (by decide) hd
      intro j hj; fin_cases j <;> simp [neighbor] at hj <;> simp [neighborLogRadius] <;> linarith
  refine ⟨hd, hPP, hY, ?_, ?_⟩
  · obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq .verticalInvDeck 1 (sectorPath g s) hd (by rw [e1]; linarith)
    change p' ∈ g.normalizedTubeDomain .horizontalNeg at hp'
    change g.normalizedTubeChart .horizontalNeg p' = _ at he
    have hT : g.normalizedTubeChart .verticalInvDeck (sectorPath g s) ∈ tube g.params .horizontalNeg := he ▸ normalizedTubeChart_mem_tube hg hp'
    have hs := inSector_normalizedTubeChart hg 5 hd hT
    obtain ⟨j, hj, -, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq .verticalInvDeck .horizontalNeg (by decide) (sectorPath g s) hd p' hp' he.symm
    obtain rfl : j = 1 := by revert hj; fin_cases j <;> simp [neighbor]
    obtain ⟨-, -, hkm⟩ := hk 5 _ hs
    rw [hl, e1] at hkm
    simp [logCellCoords] at hkm
    have hc := Real.exp_pos (-g.depth / 2 - neckProfileAtInfinity (sectorPath g s).2)
    have hE := expMulHeightUnit_pos (g := g) (27 - 27 * s)
    have hB := (expMulHeightUnit_sectorPath_bounds hP h1).1
    have hq : 0 < g.expNegDepth := Real.exp_pos _
    have hQ : 0 < g.expNegTwoThirdsDepth := Real.exp_pos _
    refine mem_cellSliceSet_of_inSector hg M (i := 5) rfl hPP hs ?_
      (α := g.expNegDepth / (g.expNegTwoThirdsDepth * (expMulHeightUnit g (27 - 27 * s) * Real.exp (-g.depth / 2 - neckProfileAtInfinity (sectorPath g s).2))))
      (β := expMulHeightUnit g (72 * s - 36 - 2000 / 3) / g.expNegTwoThirdsDepth) (by positivity) (by positivity) ?_
    · unfold GluingData.scaledLogNormRadius; rw [hkm.1, hkm.2]
      apply norm_lt_forty_of_abs_lt <;> rw [abs_lt] <;> constructor <;> linarith
    · show (-(g.expNegDepth : ℂ) / (g.expNegTwoThirdsDepth * (g.fromNormalized .verticalInvDeck (sectorPath g s)).1), -transitionAtInfinity (g.fromNormalized .verticalInvDeck (sectorPath g s)).2 / g.expNegTwoThirdsDepth) = _
      simp only [GluingData.fromNormalized]
      rw [show (sectorPath g s).2 = (halfAddInv (expMulHeightUnit g (72 * s - 36 - 2000 / 3)) : ℂ) from rfl, transitionAtInfinity_halfAddInv hB]
      have h1' : (expMulHeightUnit g (27 - 27 * s) : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
      have h2' : ((Real.exp (-g.depth / 2 - neckProfileAtInfinity (halfAddInv (expMulHeightUnit g (72 * s - 36 - 2000 / 3)) : ℂ)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hc.ne'
      have h4' : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      ext <;> simp only [sectorPath] <;> push_cast <;> field_simp <;> ring
  · show phase (-(g.fromNormalized .verticalInvDeck (sectorPath g s)).1)⁻¹ = _
    simp only [GluingData.fromNormalized, sectorPath]
    rw [show (-(-(expMulHeightUnit g (27 - 27 * s) : ℂ) * ((Real.exp (-g.depth / 2 - neckProfileAtInfinity (halfAddInv (expMulHeightUnit g (72 * s - 36 - 2000 / 3)) : ℂ)) : ℝ) : ℂ)))⁻¹
      = (((expMulHeightUnit g (27 - 27 * s) * Real.exp (-g.depth / 2 - neckProfileAtInfinity (halfAddInv (expMulHeightUnit g (72 * s - 36 - 2000 / 3)) : ℂ)))⁻¹ : ℝ) : ℂ)
      by push_cast; ring]
    exact phase_ofReal_of_pos (inv_pos.mpr (mul_pos (expMulHeightUnit_pos _) (Real.exp_pos _)))
end
end MonopoleEquations.SectorPaths
