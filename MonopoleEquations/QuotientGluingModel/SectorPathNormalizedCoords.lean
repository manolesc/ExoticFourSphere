import MonopoleEquations.QuotientGluingModel.SectorPathFaceCoords
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData}

def sectorNormalizedCoords (g : GluingData) (s : ℝ) : ComplexTwoSpace := (-(expMulHeightUnit g (27 * s) : ℂ), (twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * s - 2000 / 3)) : ℂ))

variable (hP : g.CutoffProfileProperties)
include hP

theorem expMulHeightUnit_sectorNormalizedCoords_bounds {s : ℝ} (h0 : 0 ≤ s) :
    0 < expMulHeightUnit g (72 - 108 * s - 2000 / 3) ∧ expMulHeightUnit g (72 - 108 * s - 2000 / 3) ≤ 1 / 100 :=
  ⟨expMulHeightUnit_pos _, expMulHeightUnit_le_of_le_neg hP (by linarith)⟩

theorem twoMulDivTwoAdd_expMulHeightUnit_mem_Ioc {s : ℝ} (h0 : 0 ≤ s) : 0 < twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * s - 2000 / 3)) ∧
    twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * s - 2000 / 3)) ≤ 1 / 10 := twoMulDivTwoAdd_mem_Ioc (expMulHeightUnit_sectorNormalizedCoords_bounds hP h0).1 (expMulHeightUnit_sectorNormalizedCoords_bounds hP h0).2

theorem sectorNormalizedCoords_ne_zero_and_ne_one {s : ℝ} (h0 : 0 ≤ s) :
    (sectorNormalizedCoords g s).1 ≠ 0 ∧ (sectorNormalizedCoords g s).2 ≠ 0 ∧ (sectorNormalizedCoords g s).2 ≠ 1 := by
  obtain ⟨b1, b2⟩ := twoMulDivTwoAdd_expMulHeightUnit_mem_Ioc hP h0
  refine ⟨by simp only [sectorNormalizedCoords, neg_ne_zero]; exact_mod_cast (expMulHeightUnit_pos _).ne', ?_, ?_⟩
  · simp only [sectorNormalizedCoords]; exact_mod_cast (show twoMulDivTwoAdd _ ≠ 0 by linarith)
  · simp only [sectorNormalizedCoords]; exact_mod_cast (show twoMulDivTwoAdd _ ≠ 1 by linarith)

theorem scaledLogNorm_sectorNormalizedCoords_fst (s : ℝ) : g.scaledLogNorm (sectorNormalizedCoords g s).1 = 27 * s := scaledLogNorm_neg_expMulHeightUnit hP _

theorem neighborOffset_sectorNormalizedCoords_snd {s : ℝ} (h0 : 0 ≤ s) : g.neighborOffset .verticalDeck 0 (sectorNormalizedCoords g s).2 = 72 - 108 * s ∧
    1000 ≤ g.neighborOffset .verticalDeck 1 (sectorNormalizedCoords g s).2 ∧ 2000 / 3 ≤ g.neighborOffset .verticalDeck 2 (sectorNormalizedCoords g s).2 := by
  obtain ⟨b1, b2⟩ := twoMulDivTwoAdd_expMulHeightUnit_mem_Ioc hP h0
  refine ⟨?_, ?_, ?_⟩
  · simp only [GluingData.neighborOffset, sectorNormalizedCoords]
    simp
    rw [transitionAtZero_twoMulDivTwoAdd (expMulHeightUnit_sectorNormalizedCoords_bounds hP h0).1, scaledLogNorm_expMulHeightUnit hP]; ring
  · simp only [GluingData.neighborOffset, sectorNormalizedCoords]
    simp
    have := logNorm_transitionAtInfinity_nonneg_of_small b1 b2; unfold GluingData.scaledLogNorm; have := hundred_le_heightUnit hP; positivity
  · simp only [GluingData.neighborOffset, sectorNormalizedCoords]
    simp
    have := logNorm_localCoordAtOne_nonneg_of_small b1 b2; unfold GluingData.scaledLogNorm; have := hundred_le_heightUnit hP; positivity
end

section
variable {g : GluingData} (hg : g.IsAdmissible) {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X) [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.ClosedPieceMapCompatible]
  [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold]
include hg

theorem sectorNormalizedCoords_mem_cellSliceSet {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    sectorNormalizedCoords g s ∈ g.normalizedTubeDomain .verticalDeck ∧ g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g s) ∈ g.setOfLogRadiusGe 0 ∧ (s < 1 → g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g s) ∈ M.offFixedPiece) ∧
    g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g s) ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 1) sliceTorusPoint ∧
    phase (g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g s)).1 = Circle.exp π := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  obtain ⟨n1, n2, n3⟩ := sectorNormalizedCoords_ne_zero_and_ne_one hP h0
  obtain ⟨e0, e1, e2⟩ := neighborOffset_sectorNormalizedCoords_snd hP h0
  have hl := scaledLogNorm_sectorNormalizedCoords_fst hP (g := g) s
  obtain ⟨hd, hPP⟩ := normalizedTubeChart_mem_setOfLogRadiusGe hg .verticalDeck n1 n2 n3 (by rw [hl]; linarith) (by rw [hl]; linarith)
    (by intro j; fin_cases j <;> simp [neighborLogRadius, hl, e0] <;> linarith)
  have hY : s < 1 → g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g s) ∈ M.offFixedPiece := by
    intro hs1
    apply mem_offFixedPiece_of_truncLogRadius_pos hg M hPP
    · apply truncLogRadius_normalizedTubeChart_pos hg .verticalDeck .horizontalNeg (by decide) hd
      intro j hj; fin_cases j <;> simp [neighbor] at hj <;> simp [neighborLogRadius, hl, e0] <;> linarith
    · apply truncLogRadius_normalizedTubeChart_pos hg .verticalDeck .horizontalDeck (by decide) hd
      intro j hj; fin_cases j <;> simp [neighbor] at hj
  refine ⟨hd, hPP, hY, ?_, ?_⟩
  · obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq .verticalDeck 0 (sectorNormalizedCoords g s) hd (by rw [e0]; linarith)
    change p' ∈ g.normalizedTubeDomain .horizontalNeg at hp'
    change g.normalizedTubeChart .horizontalNeg p' = _ at he
    have hT : g.normalizedTubeChart .verticalDeck (sectorNormalizedCoords g s) ∈ tube g.params .horizontalNeg := he ▸ normalizedTubeChart_mem_tube hg hp'
    have hs := inSector_normalizedTubeChart hg 4 hd hT
    obtain ⟨j, hj, -, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq .verticalDeck .horizontalNeg (by decide) (sectorNormalizedCoords g s) hd p' hp' he.symm
    obtain rfl : j = 0 := by revert hj; fin_cases j <;> simp [neighbor]
    obtain ⟨-, -, hkm⟩ := hk 4 _ hs
    rw [hl, e0] at hkm
    simp [logCellCoords] at hkm
    have hc := Real.exp_pos (-g.depth / 2 - neckProfileAtZero (sectorNormalizedCoords g s).2)
    have hE := expMulHeightUnit_pos (g := g) (27 * s)
    have hB := (expMulHeightUnit_sectorNormalizedCoords_bounds hP h0).1
    have hq : 0 < g.expNegDepth := Real.exp_pos _
    have hQ : 0 < g.expNegTwoThirdsDepth := Real.exp_pos _
    refine mem_cellSliceSet_of_inSector hg M (i := 4) rfl hPP hs ?_
      (α := g.expNegDepth / (g.expNegTwoThirdsDepth * (expMulHeightUnit g (27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (sectorNormalizedCoords g s).2))))
      (β := g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * (expMulHeightUnit g (27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (sectorNormalizedCoords g s).2)) ^ 2 *
        expMulHeightUnit g (72 - 108 * s - 2000 / 3))) (by positivity) (by positivity) ?_
    · unfold GluingData.scaledLogNormRadius; rw [hkm.1, hkm.2]
      apply norm_lt_forty_of_abs_lt <;> rw [abs_lt] <;> constructor <;> linarith
    · show (-(g.expNegDepth : ℂ) / (g.expNegTwoThirdsDepth * conj (g.fromNormalized .verticalDeck (sectorNormalizedCoords g s)).1),
        -(g.expNegDepth : ℂ) ^ 2 / (g.expNegTwoThirdsDepth * conj (g.fromNormalized .verticalDeck (sectorNormalizedCoords g s)).1 ^ 2 * conj (transitionAtZero (g.fromNormalized .verticalDeck (sectorNormalizedCoords g s)).2))) = _
      simp only [GluingData.fromNormalized]
      rw [show (sectorNormalizedCoords g s).2 = (twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * s - 2000 / 3)) : ℂ) from rfl, transitionAtZero_twoMulDivTwoAdd hB]
      simp only [sectorNormalizedCoords, map_neg, map_mul, Complex.conj_ofReal]
      have h1' : (expMulHeightUnit g (27 * s) : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
      have h2' : ((Real.exp (-g.depth / 2 - neckProfileAtZero (twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * s - 2000 / 3)) : ℂ)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hc.ne'
      have h3' : (expMulHeightUnit g (72 - 108 * s - 2000 / 3) : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
      have h4' : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      ext <;> simp only [sectorNormalizedCoords] <;> push_cast <;> field_simp <;> ring
  · show phase (g.fromNormalized .verticalDeck (sectorNormalizedCoords g s)).1 = _
    simp only [GluingData.fromNormalized, sectorNormalizedCoords]
    rw [show -(expMulHeightUnit g (27 * s) : ℂ) * ((Real.exp (-g.depth / 2 - neckProfileAtZero (twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * s - 2000 / 3)) : ℂ)) : ℝ) : ℂ)
      = ((-(expMulHeightUnit g (27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * s - 2000 / 3)) : ℂ))) : ℝ) : ℂ)
      by push_cast; ring]
    exact phase_ofReal_of_neg (by have := mul_pos (expMulHeightUnit_pos (g := g) (27 * s)) (Real.exp_pos
      (-g.depth / 2 - neckProfileAtZero (twoMulDivTwoAdd (expMulHeightUnit g (72 - 108 * s - 2000 / 3)) : ℂ))); linarith)
end
end MonopoleEquations.SectorPaths
