import MonopoleEquations.QuotientGluingModel.SectorGluingRelation

open Set FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.SectorGluingInjectivity
open MonopoleEquations.BubbleGluing

def sectorFirstFaceHeight (i : Fin 6) (m1 m2 : ℝ) : ℝ :=
  ![m1 - m2 / 4, -(m1 / 2 + m2 / 4), -(m1 - m2 / 4), m1 - m2 / 4, -(m1 / 2 + m2 / 4), -(m1 - m2 / 4)] i
def sectorSecondFaceHeight (i : Fin 6) (m1 m2 : ℝ) : ℝ :=
  ![m1 / 2 + m2 / 4, m1 - m2, m2 - m1, m1 / 2 + m2 / 4, m1 - m2, m2 - m1] i

lemma exists_normalizedTubeChart_heights_of_inSector (g : GluingData) (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties) (i : Fin 6) (u κ : ComplexTwoSpace)
    (h : g.InSector i u κ) :
    ∃ p ∈ g.normalizedTubeDomain (sectorVerticalFace i), g.normalizedTubeChart (sectorVerticalFace i) p = u ∧ ∃ p' ∈ g.normalizedTubeDomain (sectorOtherFace i), g.normalizedTubeChart (sectorOtherFace i) p' = u ∧
      g.scaledLogNorm p.1 = sectorFirstFaceHeight i (g.scaledLogNorm κ.1) (g.scaledLogNorm κ.2) ∧ g.scaledLogNorm p'.1 = sectorSecondFaceHeight i (g.scaledLogNorm κ.1) (g.scaledLogNorm κ.2) := by
  have h0 := h
  obtain ⟨hD', p0, hp0, e0, -⟩ := h
  rw [sectors_chartFace] at hp0 e0
  rw [sectors_adjacentFace] at hD'
  obtain ⟨p, hp, hnp⟩ := hN.exists_fromNormalized_eq _ p0 hp0
  have hpu : g.normalizedTubeChart (sectorVerticalFace i) p = u := by
    show tubeChart g.params _ (g.fromNormalized _ p) = u
    rw [hnp, e0]
  rw [← hS.image_normalizedTubeChart] at hD'
  obtain ⟨p', hp', hpu'⟩ := hD'
  obtain ⟨j, hj, hr, hk⟩ := hB.neighbor_of_normalizedTubeChart_eq _ _ (sectorVerticalFace_ne_sectorOtherFace i) p hp p' hp' (hpu.trans hpu'.symm)
  have hk2 := (hk i κ (by rw [hpu]; exact h0)).2.2
  refine ⟨p, hp, hpu, p', hp', hpu', ?_⟩
  rw [hr]
  generalize g.scaledLogNorm p.1 = ρ at hk2 ⊢
  generalize g.neighborOffset (sectorVerticalFace i) j p.2 = e at hk2 ⊢
  rw [Prod.ext_iff] at hk2
  obtain ⟨k1, k2⟩ := hk2
  simp only at k1 k2
  rw [k1, k2]
  fin_cases i <;> fin_cases j <;>
    simp [sectorVerticalFace, sectorOtherFace, neighbor, neighborLogRadius, logCellCoords, sectorFirstFaceHeight, sectorSecondFaceHeight] at hj ⊢ <;> (try constructor) <;> ring

lemma mem_tubeStrip_one_of_scaledLogNorm_lt_one (g : GluingData) (hM : g.MiddleDomainProperties) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (hl : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 := by
  have h := (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hl, h.2.2.2.2.2⟩

lemma mem_normalizedTubeDomain_of_mem_tubeStrip_one (g : GluingData) (hM : g.MiddleDomainProperties) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩

lemma tubeGluing_forward_of_isStripGluingMap (g : GluingData) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (D F : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace)
    (hW : g.IsStripGluingMap D F W) (fl : Bool) (a : LabeledPiece × ComplexTwoSpace) (h1 : a.1.1 = .middle) (hu : a.2 ∈ g.middleDomain) (p : ComplexTwoSpace)
    (hp : p ∈ g.normalizedTubeDomain D) (hpu : g.normalizedTubeChart D p = a.2) (hl : g.scaledLogNorm p.1 < 1) :
    g.TubeGluing D F fl (fun p p' => p' = W p) a ((.middle, xor a.1.2 fl), g.normalizedTubeChart F (W p)) ∧
      g.normalizedTubeChart F (W p) ∈ tube g.params F := by
  have hs := mem_tubeStrip_one_of_scaledLogNorm_lt_one g hM D p hp (hpu ▸ hu) hl
  have hs' := hW.1.mapsTo hs
  obtain ⟨hd', hm'⟩ := mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM F _ hs'
  refine ⟨⟨h1, rfl, rfl, hu, hm', p, hp, W p, hd', hpu, rfl, hl, rfl⟩, ?_⟩
  rw [← hS.image_normalizedTubeChart]
  exact mem_image_of_mem _ hd'

lemma exists_tubeGluing_backward_mem_middleDomain (g : GluingData) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (D F : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace)
    (hW : g.IsStripGluingMap D F W) (fl : Bool) (a : LabeledPiece × ComplexTwoSpace) (h1 : a.1.1 = .middle) (hu : a.2 ∈ g.middleDomain) (p : ComplexTwoSpace)
    (hp : p ∈ g.normalizedTubeDomain F) (hpu : g.normalizedTubeChart F p = a.2) (hl : g.scaledLogNorm p.1 < 1) :
    ∃ v, g.TubeGluing D F fl (fun p p' => p' = W p) ((.middle, xor a.1.2 fl), v) a ∧ v ∈ tube g.params D ∧
      v ∈ g.middleDomain := by
  have hs := mem_tubeStrip_one_of_scaledLogNorm_lt_one g hM F p hp (hpu ▸ hu) hl
  obtain ⟨p0, hs0, e0⟩ := hW.1.surjOn hs
  obtain ⟨hd0, hm0⟩ := mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM D _ hs0
  refine ⟨g.normalizedTubeChart D p0, ⟨rfl, h1, ?_, hm0, hu, p0, hd0, p, hp, rfl, hpu, hs0.2.2.2.2.1, e0.symm⟩, ?_, hm0⟩
  · simp
  · rw [← hS.image_normalizedTubeChart]
    exact mem_image_of_mem _ hd0

end MonopoleEquations.SectorGluingInjectivity
