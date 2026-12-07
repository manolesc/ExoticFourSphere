import MonopoleEquations.QuotientGluingModel.ExtendedCoverCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.MiddleDomainCharacterization
open MonopoleEquations.BubbleGluing

lemma neighbor_ne (D : TubeFace) (j : Fin 3) : neighbor D j ≠ D := by
  cases D <;> fin_cases j <;> decide

lemma neighbor_injective (D : TubeFace) (j j' : Fin 3) (h : neighbor D j = neighbor D j') : j = j' := by
  cases D <;> fin_cases j <;> fin_cases j' <;> first | rfl | (exfalso; revert h; decide)

lemma chartFace_ne_adjacentFace (g : GluingData) (i : Fin 6) : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace := by
  fin_cases i <;> simp [GluingData.sectors]

lemma logCellCoords_eq_or_exists_sector (g : GluingData) (D : TubeFace) (j : Fin 3) : (∀ ρ e, logCellCoords D j ρ e = (31, 0)) ∨
    ∃ i, ((g.sectors i).chartFace = D ∧ (g.sectors i).adjacentFace = neighbor D j) ∨ ((g.sectors i).chartFace = neighbor D j ∧ (g.sectors i).adjacentFace = D) := by
  cases D <;> fin_cases j <;>
    first
    | (left; intro _ _; rfl)
    | (right; refine ⟨0, ?_⟩; simp [GluingData.sectors, neighbor]; done)
    | (right; refine ⟨1, ?_⟩; simp [GluingData.sectors, neighbor]; done)
    | (right; refine ⟨2, ?_⟩; simp [GluingData.sectors, neighbor]; done)
    | (right; refine ⟨3, ?_⟩; simp [GluingData.sectors, neighbor]; done)
    | (right; refine ⟨4, ?_⟩; simp [GluingData.sectors, neighbor]; done)
    | (right; refine ⟨5, ?_⟩; simp [GluingData.sectors, neighbor]; done)

lemma neighborLogRadius_and_logCellCoords_gt_of_far (D : TubeFace) (j : Fin 3) (ρ e : ℝ) (h1 : -1 < ρ) (he : 100 ≤ e)
    (h24 : D = .horizontalNegDeck → j = 2 → ρ < e + 1) :
    -1 < neighborLogRadius D j ρ e ∧ 30 < ‖logCellCoords D j ρ e‖ := by
  constructor
  · cases D <;> fin_cases j <;> simp [neighborLogRadius] at h24 ⊢ <;> linarith
  · by_contra hc
    push Not at hc
    have ha := (norm_fst_le (logCellCoords D j ρ e)).trans hc
    have hb := (norm_snd_le (logCellCoords D j ρ e)).trans hc
    rw [Real.norm_eq_abs, abs_le] at ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    cases D <;> fin_cases j <;> simp [logCellCoords] at ha1 ha2 hb1 hb2 <;> linarith

lemma normalizedTubeChart_mem_tube (g : GluingData) (E : TubeFace) (x : ComplexTwoSpace) (hx : x ∈ g.normalizedTubeDomain E) : g.normalizedTubeChart E x ∈ tube g.params E :=
  ⟨g.fromNormalized E x, hx.2.2, rfl⟩

lemma exists_inSector_of_normalizedTubeChart_eq (g : GluingData) (D E : TubeFace) (i : Fin 6)
    (hi : ((g.sectors i).chartFace = D ∧ (g.sectors i).adjacentFace = E) ∨ ((g.sectors i).chartFace = E ∧ (g.sectors i).adjacentFace = D))
    (p p' : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain E) (heq : g.normalizedTubeChart E p' = g.normalizedTubeChart D p) :
    ∃ κ, g.InSector i (g.normalizedTubeChart D p) κ := by
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(g.sectors i).chart (g.fromNormalized D p), ?_⟩
    unfold GluingData.InSector
    rw [h1, h2]
    exact ⟨heq ▸ normalizedTubeChart_mem_tube g E p' hp', g.fromNormalized D p, hp.2.2, rfl, rfl⟩
  · refine ⟨(g.sectors i).chart (g.fromNormalized E p'), ?_⟩
    unfold GluingData.InSector
    rw [h1, h2]
    exact ⟨normalizedTubeChart_mem_tube g D p hp, g.fromNormalized E p', hp'.2.2, heq, rfl⟩

lemma neighborLogRadius_and_logCellCoords_gt_of_neighbor_eq (g : GluingData) (hN : g.TubeNeighborProperties) (D : TubeFace) (j : Fin 3) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hu : g.normalizedTubeChart D p ∈ g.middleDomain) (p' : ComplexTwoSpace) (hp' : p' ∈ g.normalizedTubeDomain (neighbor D j))
    (heq : g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p) :
    -1 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧ 30 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖ := by
  obtain ⟨-, hlow, hsec⟩ := hu
  obtain ⟨j', hj', hlr, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq D (neighbor D j) (neighbor_ne D j).symm p hp p' hp' heq.symm
  obtain rfl := neighbor_injective D j j' hj'
  refine ⟨hlr ▸ hlow _ p' hp' heq, ?_⟩
  rcases logCellCoords_eq_or_exists_sector g D j with h31 | ⟨i, hi⟩
  · rw [h31]; norm_num [Prod.norm_def]
  · obtain ⟨κ, hκ⟩ := exists_inSector_of_normalizedTubeChart_eq g D (neighbor D j) i hi p p' hp hp' heq
    have h30 := hsec i κ hκ
    obtain ⟨-, -, hkm⟩ := hk i κ hκ
    unfold GluingData.scaledLogNormRadius at h30
    rwa [hkm] at h30

lemma normalizedTubeChart_mem_middleDomain_of_forall (g : GluingData) (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (D : TubeFace) (p : ComplexTwoSpace) (hd : p ∈ g.normalizedTubeDomain D)
    (h4 : -1 < g.scaledLogNorm p.1)
    (h6 : ∀ j, -1 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧ 30 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖) :
    g.normalizedTubeChart D p ∈ g.middleDomain := by
  refine ⟨hS.mapsTo_normalizedTubeChart D hd, fun D' p' hp' heq => ?_, fun i κ hκ => ?_⟩
  · by_cases hDD : D' = D
    · subst hDD
      rwa [hS.injOn_normalizedTubeChart D' hp' hd heq]
    · obtain ⟨j, -, hlr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' (Ne.symm hDD) p hd p' hp' heq.symm
      rw [hlr]; exact (h6 j).1
  · have hE : ∃ E, E ≠ D ∧ g.normalizedTubeChart D p ∈ tube g.params E := by
      obtain ⟨hT, q, hq, hqu, -⟩ := hκ
      by_cases hiD : (g.sectors i).chartFace = D
      · exact ⟨_, fun h => chartFace_ne_adjacentFace g i (hiD.trans h.symm), hT⟩
      · exact ⟨_, hiD, ⟨q, hq, hqu⟩⟩
    obtain ⟨E, hED, hT⟩ := hE
    rw [← hS.image_normalizedTubeChart E] at hT
    obtain ⟨r, hr, hru⟩ := hT
    obtain ⟨j, -, -, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq D E (Ne.symm hED) p hd r hr hru.symm
    obtain ⟨-, -, hkm⟩ := hk i κ hκ
    unfold GluingData.scaledLogNormRadius
    rw [hkm]; exact (h6 j).2

end MonopoleEquations.MiddleDomainCharacterization
