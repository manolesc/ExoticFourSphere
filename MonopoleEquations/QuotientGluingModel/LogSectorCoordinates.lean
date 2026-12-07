import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace SectorCoordinateCover
variable {g : GluingData}

lemma sectors_chartFace (g : GluingData) (i : Fin 6) :
    (g.sectors i).chartFace = ![TubeFace.verticalInv, .vertical, .verticalInv, .vertical, .verticalDeck, .verticalInvDeck] i := by fin_cases i <;> rfl
lemma sectors_adjacentFace (g : GluingData) (i : Fin 6) :
    (g.sectors i).adjacentFace = ![TubeFace.verticalInvDeck, .horizontalNegDeck, .horizontal, .verticalDeck, .horizontalNeg, .horizontalNeg] i := by fin_cases i <;> rfl
lemma sectors_endPiece (g : GluingData) (i : Fin 6) :
    (g.sectors i).endPiece = ![GluingPiece.firstEnd, .firstEnd, .firstEnd, .secondEnd, .secondEnd, .secondEnd] i := by fin_cases i <;> rfl
lemma sectors_endPiece_ne_middle (g : GluingData) (i : Fin 6) : (g.sectors i).endPiece ≠ .middle := by
  rw [sectors_endPiece]; fin_cases i <;> decide
lemma sectors_chartFace_ne_adjacentFace (g : GluingData) (i : Fin 6) : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace := by
  rw [sectors_chartFace, sectors_adjacentFace]; fin_cases i <;> decide

def logSectorCoords (i : Fin 6) (x y : ℝ) : ℝ × ℝ :=
  ![((2 * x + 2 * y) / 3, (8 * y - 4 * x) / 3), ((y - 4 * x) / 3, (-2 * y - 4 * x) / 3),
    ((y - 4 * x) / 3, 4 * (y - x) / 3), ((2 * x + 2 * y) / 3, (8 * y - 4 * x) / 3),
    ((y - 4 * x) / 3, (-2 * y - 4 * x) / 3), ((y - 4 * x) / 3, 4 * (y - x) / 3)] i

lemma continuous_logSectorCoords_uncurry (i : Fin 6) : Continuous (fun q : ℝ × ℝ => logSectorCoords i q.1 q.2) := by
  fin_cases i <;> simp [logSectorCoords] <;> exact ⟨by fun_prop, by fun_prop⟩

lemma logCellCoords_eq_logSectorCoords (g : GluingData) (i : Fin 6) (j : Fin 3) (h : neighbor (g.sectors i).chartFace j = (g.sectors i).adjacentFace) (ρ e : ℝ) :
    logCellCoords (g.sectors i).chartFace j ρ e = logSectorCoords i ρ (neighborLogRadius (g.sectors i).chartFace j ρ e) := by
  rw [sectors_chartFace, sectors_adjacentFace] at h
  rw [sectors_chartFace]
  fin_cases i <;> fin_cases j <;> simp [neighbor] at h <;> simp [logCellCoords, neighborLogRadius, logSectorCoords] <;> constructor <;> ring

lemma continuousOn_scaledLogNorm_fst (hN : g.FromNormalizedProperties) (D : TubeFace) : ContinuousOn (fun p : ComplexTwoSpace => g.scaledLogNorm p.1) (g.normalizedTubeDomain D) := by
  intro p hp
  have h0 : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 (hN.fst_ne_zero_of_mem_normalizedTubeDomain D p hp)
  apply ContinuousAt.continuousWithinAt
  unfold GluingData.scaledLogNorm logNorm
  exact ((continuous_fst.norm.continuousAt).log h0).div_const _

lemma inSector_normalizedTubeChart (hS : g.NormalizedTubeChartProperties) (i : Fin 6) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain (g.sectors i).chartFace)
    (hp' : p' ∈ g.normalizedTubeDomain (g.sectors i).adjacentFace) (e : g.normalizedTubeChart (g.sectors i).chartFace p = g.normalizedTubeChart (g.sectors i).adjacentFace p') :
    g.InSector i (g.normalizedTubeChart (g.sectors i).chartFace p) ((g.sectors i).chart (g.fromNormalized (g.sectors i).chartFace p)) := by
  refine ⟨?_, g.fromNormalized (g.sectors i).chartFace p, hp.2.2, rfl, rfl⟩
  rw [e, ← hS.image_normalizedTubeChart]
  exact ⟨p', hp', rfl⟩

lemma scaledLogNorm_eq_logSectorCoords_of_inSector (hB : g.TubeNeighborProperties) (i : Fin 6) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain (g.sectors i).chartFace)
    (hp' : p' ∈ g.normalizedTubeDomain (g.sectors i).adjacentFace) (e : g.normalizedTubeChart (g.sectors i).chartFace p = g.normalizedTubeChart (g.sectors i).adjacentFace p') :
    ∀ i' κ', g.InSector i' (g.normalizedTubeChart (g.sectors i).chartFace p) κ' → κ'.1 ≠ 0 ∧ κ'.2 ≠ 0 ∧
      (g.scaledLogNorm κ'.1, g.scaledLogNorm κ'.2) = logSectorCoords i (g.scaledLogNorm p.1) (g.scaledLogNorm p'.1) := by
  obtain ⟨j, hj, hl, hk⟩ := hB.neighbor_of_normalizedTubeChart_eq _ _ (sectors_chartFace_ne_adjacentFace g i) p hp p' hp' e
  intro i' κ' h
  obtain ⟨n1, n2, hκ⟩ := hk i' κ' h
  refine ⟨n1, n2, ?_⟩
  rw [hκ, logCellCoords_eq_logSectorCoords g i j hj.symm, hl]

lemma exists_normalizedTubeChart_of_inSector (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties) {i : Fin 6} {u κ : ComplexTwoSpace}
    (h : g.InSector i u κ) :
    ∃ p ∈ g.normalizedTubeDomain (g.sectors i).chartFace, ∃ p' ∈ g.normalizedTubeDomain (g.sectors i).adjacentFace, g.normalizedTubeChart (g.sectors i).chartFace p = u ∧
      g.normalizedTubeChart (g.sectors i).adjacentFace p' = u ∧ ∀ i' κ', g.InSector i' u κ' → κ'.1 ≠ 0 ∧ κ'.2 ≠ 0 ∧
      (g.scaledLogNorm κ'.1, g.scaledLogNorm κ'.2) = logSectorCoords i (g.scaledLogNorm p.1) (g.scaledLogNorm p'.1) := by
  obtain ⟨hT', q, hq, eq, -⟩ := h
  obtain ⟨p, hp, hpq⟩ := hN.exists_fromNormalized_eq _ q hq
  have ep : g.normalizedTubeChart (g.sectors i).chartFace p = u := by unfold GluingData.normalizedTubeChart; rw [hpq, eq]
  rw [← hS.image_normalizedTubeChart] at hT'
  obtain ⟨p', hp', ep'⟩ := hT'
  refine ⟨p, hp, p', hp', ep, ep', ?_⟩
  rw [← ep]
  exact scaledLogNorm_eq_logSectorCoords_of_inSector hB i hp hp' (ep.trans ep'.symm)

lemma scaledLogNormRadius_eq_of_inSector (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties) {i i' : Fin 6} {u κ κ' : ComplexTwoSpace}
    (h : g.InSector i u κ) (h' : g.InSector i' u κ') : g.scaledLogNormRadius κ = g.scaledLogNormRadius κ' := by
  obtain ⟨p, -, p', -, -, -, hk⟩ := exists_normalizedTubeChart_of_inSector hN hS hB h
  unfold GluingData.scaledLogNormRadius
  rw [(hk i κ h).2.2, (hk i' κ' h').2.2]

def smallSectorCoordSet (g : GluingData) : Set ComplexTwoSpace := {u | ∃ i κ, g.InSector i u κ ∧ g.scaledLogNormRadius κ < 35}

lemma isOpen_smallSectorCoordSet (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties) : IsOpen (smallSectorCoordSet g) := by
  rw [isOpen_iff_forall_mem_open]
  rintro u0 ⟨i, κ0, hin, hlt⟩
  obtain ⟨p0, hp0, p0', hp0', e0, e0', hk⟩ := exists_normalizedTubeChart_of_inSector hN hS hB hin
  have hF : ‖logSectorCoords i (g.scaledLogNorm p0.1) (g.scaledLogNorm p0'.1)‖ < 35 := by
    have := (hk i κ0 hin).2.2
    unfold GluingData.scaledLogNormRadius at hlt; rw [this] at hlt; exact hlt
  have hΩ : IsOpen {q : ℝ × ℝ | ‖logSectorCoords i q.1 q.2‖ < 35} :=
    isOpen_lt (continuous_logSectorCoords_uncurry i).norm continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ (g.scaledLogNorm p0.1, g.scaledLogNorm p0'.1) hF
  set D := (g.sectors i).chartFace with hD
  set D' := (g.sectors i).adjacentFace with hD'
  set W := g.normalizedTubeDomain D ∩ (fun p : ComplexTwoSpace => g.scaledLogNorm p.1) ⁻¹' ball (g.scaledLogNorm p0.1) ε
  set W' := g.normalizedTubeDomain D' ∩ (fun p : ComplexTwoSpace => g.scaledLogNorm p.1) ⁻¹' ball (g.scaledLogNorm p0'.1) ε
  have hW : IsOpen W := (continuousOn_scaledLogNorm_fst hN D).isOpen_inter_preimage (hS.isOpen_normalizedTubeDomain D) isOpen_ball
  have hW' : IsOpen W' := (continuousOn_scaledLogNorm_fst hN D').isOpen_inter_preimage (hS.isOpen_normalizedTubeDomain D') isOpen_ball
  refine ⟨g.normalizedTubeChart D '' W ∩ g.normalizedTubeChart D' '' W', ?_, ?_, ?_⟩
  · rintro u ⟨⟨p, hp, rfl⟩, ⟨p', hp', e'⟩⟩
    have hin' := inSector_normalizedTubeChart hS i hp.1 hp'.1 e'.symm
    refine ⟨i, _, hin', ?_⟩
    have hk' := (scaledLogNorm_eq_logSectorCoords_of_inSector hB i hp.1 hp'.1 e'.symm i _ hin').2.2
    unfold GluingData.scaledLogNormRadius; rw [hk']
    have hm : (g.scaledLogNorm p.1, g.scaledLogNorm p'.1) ∈ ball (g.scaledLogNorm p0.1, g.scaledLogNorm p0'.1) ε := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨mem_ball.1 hp.2, mem_ball.1 hp'.2⟩
    exact hball hm
  · exact (hS.isOpen_image_normalizedTubeChart D W hW inter_subset_left).inter
      (hS.isOpen_image_normalizedTubeChart D' W' hW' inter_subset_left)
  · exact ⟨⟨p0, ⟨hp0, mem_ball_self hε⟩, e0⟩, ⟨p0', ⟨hp0', mem_ball_self hε⟩, e0'⟩⟩

lemma middlePieceAwayFromCorners_eq_diff (g : GluingData) : g.middlePieceAwayFromCorners = g.setOfLogRadiusGe 0 \ smallSectorCoordSet g := by
  ext u
  simp only [GluingData.middlePieceAwayFromCorners, smallSectorCoordSet, mem_ofPred_eq, mem_sdiff, not_exists, not_and, not_lt]

lemma isCompact_middlePieceAwayFromCorners (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties) (hT : g.TopologicalProperties) :
    IsCompact g.middlePieceAwayFromCorners := by
  rw [middlePieceAwayFromCorners_eq_diff]
  exact (hT.isCompact_setOfLogRadiusGe 0 (by norm_num) (by norm_num)).diff (isOpen_smallSectorCoordSet hN hS hB)

lemma middlePieceAwayFromCorners_subset_middleDomain (g : GluingData) : g.middlePieceAwayFromCorners ⊆ g.middleDomain := by
  rintro u ⟨⟨hu, hpp⟩, hgood⟩
  refine ⟨hu, fun D p hp e => ?_, fun i κ h => ?_⟩
  · have := hpp D p hp e; linarith
  · have := hgood i κ h; linarith

end SectorCoordinateCover
end MonopoleEquations.BubbleGluing
