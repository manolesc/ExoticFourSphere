import MonopoleEquations.QuotientGluingModel.SectorNormalizedTubeChart
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorPaths
open MonopoleEquations.BubbleGluing

theorem norm_lt_forty_of_abs_lt {a b : ℝ} (ha : |a| < 40) (hb : |b| < 40) : ‖((a, b) : ℝ × ℝ)‖ < 40 := by
  rw [Prod.norm_def]; simp only [Real.norm_eq_abs]; exact max_lt ha hb

theorem phase_ofReal_of_pos {x : ℝ} (hx : 0 < x) : phase (x : ℂ) = Circle.exp 0 := by
  unfold phase; rw [arg_ofReal_of_pos hx]
theorem phase_ofReal_of_neg {x : ℝ} (hx : x < 0) : phase (x : ℂ) = Circle.exp π := by
  unfold phase; rw [arg_ofReal_of_neg hx]

section
variable {g : GluingData}

def sectorInFaceCoords (g : GluingData) (s : ℝ) : ComplexTwoSpace := ((expMulHeightUnit g (27 * s) : ℂ), (twoSubDivTwoAdd (expMulHeightUnit g (36 - 72 * s - 2000 / 3)) : ℂ))

variable (hP : g.CutoffProfileProperties)
include hP

theorem expMulHeightUnit_sectorInFaceCoords_bounds {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 < expMulHeightUnit g (36 - 72 * s - 2000 / 3) ∧ expMulHeightUnit g (36 - 72 * s - 2000 / 3) ≤ 1 / 100 :=
  ⟨expMulHeightUnit_pos _, expMulHeightUnit_le_of_le_neg hP (by linarith)⟩

theorem twoSubDivTwoAdd_expMulHeightUnit_mem_Ico {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 9 / 10 ≤ twoSubDivTwoAdd (expMulHeightUnit g (36 - 72 * s - 2000 / 3)) ∧
    twoSubDivTwoAdd (expMulHeightUnit g (36 - 72 * s - 2000 / 3)) < 1 := twoSubDivTwoAdd_mem_Ico (expMulHeightUnit_sectorInFaceCoords_bounds hP h0 h1).1 (expMulHeightUnit_sectorInFaceCoords_bounds hP h0 h1).2

theorem sectorInFaceCoords_ne_zero_and_ne_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (sectorInFaceCoords g s).1 ≠ 0 ∧ (sectorInFaceCoords g s).2 ≠ 0 ∧ (sectorInFaceCoords g s).2 ≠ 1 := by
  obtain ⟨b1, b2⟩ := twoSubDivTwoAdd_expMulHeightUnit_mem_Ico hP h0 h1
  refine ⟨by simp only [sectorInFaceCoords]; exact_mod_cast (expMulHeightUnit_pos _).ne', ?_, ?_⟩
  · simp only [sectorInFaceCoords]; exact_mod_cast (show twoSubDivTwoAdd _ ≠ 0 by linarith)
  · simp only [sectorInFaceCoords]; exact_mod_cast (show twoSubDivTwoAdd _ ≠ 1 by linarith)

theorem scaledLogNorm_sectorInFaceCoords_fst (s : ℝ) : g.scaledLogNorm (sectorInFaceCoords g s).1 = 27 * s := scaledLogNorm_expMulHeightUnit hP _

theorem neighborOffset_sectorInFaceCoords_snd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 2000 / 3 ≤ g.neighborOffset .vertical 0 (sectorInFaceCoords g s).2 ∧
    3000 ≤ g.neighborOffset .vertical 1 (sectorInFaceCoords g s).2 ∧ g.neighborOffset .vertical 2 (sectorInFaceCoords g s).2 = 36 - 72 * s := by
  obtain ⟨b1, b2⟩ := twoSubDivTwoAdd_expMulHeightUnit_mem_Ico hP h0 h1
  have hr := hundred_le_heightUnit hP
  refine ⟨?_, ?_, ?_⟩
  · simp only [GluingData.neighborOffset, sectorInFaceCoords]
    simp
    have := logNorm_transitionAtZero_nonneg_of_near_one b1 b2; unfold GluingData.scaledLogNorm; positivity
  · simp only [GluingData.neighborOffset, sectorInFaceCoords]
    simp
    have := logNorm_transitionAtInfinity_nonneg_of_near_one b1 b2; unfold GluingData.scaledLogNorm; positivity
  · simp only [GluingData.neighborOffset, sectorInFaceCoords]
    simp
    rw [localCoordAtOne_twoSubDivTwoAdd (expMulHeightUnit_sectorInFaceCoords_bounds hP h0 h1).1, scaledLogNorm_neg_expMulHeightUnit hP]; ring
end

section
variable {g : GluingData} (hg : g.IsAdmissible) {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X) [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.ClosedPieceMapCompatible]
  [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold]
include hg

theorem sectorInFaceCoords_mem_cellSliceSet {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    sectorInFaceCoords g s ∈ g.normalizedTubeDomain .vertical ∧ g.normalizedTubeChart .vertical (sectorInFaceCoords g s) ∈ g.setOfLogRadiusGe 0 ∧ g.normalizedTubeChart .vertical (sectorInFaceCoords g s) ∈ M.offFixedPiece ∧
    g.normalizedTubeChart .vertical (sectorInFaceCoords g s) ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 1) sliceTorusPoint ∧
    phase (g.normalizedTubeChart .vertical (sectorInFaceCoords g s)).1 = Circle.exp 0 := by
  have hP : g.CutoffProfileProperties := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  obtain ⟨n1, n2, n3⟩ := sectorInFaceCoords_ne_zero_and_ne_one hP h0 h1
  obtain ⟨e0, e1, e2⟩ := neighborOffset_sectorInFaceCoords_snd hP h0 h1
  have hl := scaledLogNorm_sectorInFaceCoords_fst hP (g := g) s
  obtain ⟨hd, hPP⟩ := normalizedTubeChart_mem_setOfLogRadiusGe hg .vertical n1 n2 n3 (by rw [hl]; linarith) (by rw [hl]; linarith)
    (by intro j; fin_cases j <;> simp [neighborLogRadius, hl, e2] <;> linarith)
  have hY : g.normalizedTubeChart .vertical (sectorInFaceCoords g s) ∈ M.offFixedPiece := by
    apply mem_offFixedPiece_of_truncLogRadius_pos hg M hPP
    · apply truncLogRadius_normalizedTubeChart_pos hg .vertical .horizontalNeg (by decide) hd
      intro j hj; fin_cases j <;> simp [neighbor] at hj
    · apply truncLogRadius_normalizedTubeChart_pos hg .vertical .horizontalDeck (by decide) hd
      intro j hj; fin_cases j <;> simp [neighbor] at hj <;> simp [neighborLogRadius] <;> linarith
  refine ⟨hd, hPP, hY, ?_, ?_⟩
  · obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq .vertical 2 (sectorInFaceCoords g s) hd (by rw [e2]; linarith)
    change p' ∈ g.normalizedTubeDomain .verticalDeck at hp'
    change g.normalizedTubeChart .verticalDeck p' = _ at he
    have hT : g.normalizedTubeChart .vertical (sectorInFaceCoords g s) ∈ tube g.params .verticalDeck := he ▸ normalizedTubeChart_mem_tube hg hp'
    have hs := inSector_normalizedTubeChart hg 3 hd hT
    obtain ⟨j, hj, -, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq .vertical .verticalDeck (by decide) (sectorInFaceCoords g s) hd p' hp' he.symm
    obtain rfl : j = 2 := by revert hj; fin_cases j <;> simp [neighbor]
    obtain ⟨-, -, hkm⟩ := hk 3 _ hs
    rw [hl, e2] at hkm
    simp [logCellCoords] at hkm
    refine mem_cellSliceSet_of_inSector hg M (i := 3) rfl hPP hs ?_
      (α := expMulHeightUnit g (27 * s) * Real.exp (-g.depth / 2 - neckProfileAtZero (sectorInFaceCoords g s).2) / g.expNegTwoThirdsDepth)
      (β := expMulHeightUnit g (36 - 72 * s - 2000 / 3) / g.expNegTwoThirdsDepth)
      (div_pos (mul_pos (expMulHeightUnit_pos _) (Real.exp_pos _)) (Real.exp_pos _))
      (div_pos (expMulHeightUnit_pos _) (Real.exp_pos _)) ?_
    · unfold GluingData.scaledLogNormRadius; rw [hkm.1, hkm.2]
      apply norm_lt_forty_of_abs_lt <;> rw [abs_lt] <;> constructor <;> linarith
    · show ((g.fromNormalized .vertical (sectorInFaceCoords g s)).1 / g.expNegTwoThirdsDepth, localCoordAtOne (g.fromNormalized .vertical (sectorInFaceCoords g s)).2 / g.expNegTwoThirdsDepth) = _
      simp only [GluingData.fromNormalized]
      rw [show (sectorInFaceCoords g s).2 = (twoSubDivTwoAdd (expMulHeightUnit g (36 - 72 * s - 2000 / 3)) : ℂ) from rfl,
        localCoordAtOne_twoSubDivTwoAdd (expMulHeightUnit_sectorInFaceCoords_bounds hP h0 h1).1]
      ext <;> simp [sectorInFaceCoords] <;> push_cast <;> ring
  · show phase (g.fromNormalized .vertical (sectorInFaceCoords g s)).1 = _
    simp only [GluingData.fromNormalized, sectorInFaceCoords]
    rw [← ofReal_mul]; exact phase_ofReal_of_pos (mul_pos (expMulHeightUnit_pos _) (Real.exp_pos _))
end
end MonopoleEquations.SectorPaths
