import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace SectorGluing
variable {g : GluingData}

def sectorVerticalFace : Fin 6 → TubeFace := ![.verticalInv, .vertical, .verticalInv, .vertical, .verticalDeck, .verticalInvDeck]
def sectorOtherFace : Fin 6 → TubeFace := ![.verticalInvDeck, .horizontalNegDeck, .horizontal, .verticalDeck, .horizontalNeg, .horizontalNeg]
def sectorEnd : Fin 6 → Fin 3 := ![2, 0, 0, 2, 0, 1]

lemma sectors_chartFace (i : Fin 6) : (g.sectors i).chartFace = sectorVerticalFace i := by fin_cases i <;> rfl
lemma sectors_adjacentFace (i : Fin 6) : (g.sectors i).adjacentFace = sectorOtherFace i := by fin_cases i <;> rfl
lemma sectors_endPiece_ne_middle (i : Fin 6) : (g.sectors i).endPiece ≠ .middle := by
  fin_cases i <;> exact fun h => GluingPiece.noConfusion h
lemma sectorVerticalFace_ne_sectorOtherFace : ∀ i, sectorVerticalFace i ≠ sectorOtherFace i := by decide
lemma neighbor_sectorEnd : ∀ i, neighbor (sectorVerticalFace i) (sectorEnd i) = sectorOtherFace i := by decide
lemma neighbor_injective : ∀ (D : TubeFace) (j j' : Fin 3), neighbor D j = neighbor D j' → j = j' := by decide

def InNormalizedTube (g : GluingData) (D : TubeFace) (u : ComplexTwoSpace) : Prop := ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u

open Classical in
def normalizedTubeInv (g : GluingData) (D : TubeFace) (u : ComplexTwoSpace) : ComplexTwoSpace := if h : InNormalizedTube g D u then h.choose else 0

lemma normalizedTubeInv_mem_and_chart_eq {D : TubeFace} {u : ComplexTwoSpace} (h : InNormalizedTube g D u) :
    normalizedTubeInv g D u ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D (normalizedTubeInv g D u) = u := by
  unfold normalizedTubeInv; rw [dif_pos h]; exact h.choose_spec

lemma normalizedTubeInv_normalizedTubeChart (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) :
    normalizedTubeInv g D (g.normalizedTubeChart D p) = p :=
  hS.injOn_normalizedTubeChart D (normalizedTubeInv_mem_and_chart_eq ⟨p, hp, rfl⟩).1 hp (normalizedTubeInv_mem_and_chart_eq ⟨p, hp, rfl⟩).2

lemma inNormalizedTube_iff_mem_tube (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {u : ComplexTwoSpace} : InNormalizedTube g D u ↔ u ∈ tube g.params D := by
  rw [← hS.image_normalizedTubeChart D]; rfl

lemma isOpen_inNormalizedTube (hS : g.NormalizedTubeChartProperties) (D : TubeFace) : IsOpen {u | InNormalizedTube g D u} := by
  have := hS.isOpen_image_normalizedTubeChart D (g.normalizedTubeDomain D) (hS.isOpen_normalizedTubeDomain D) subset_rfl
  convert this using 1
  ext u; simp only [mem_setOf_eq, mem_image]; rfl

lemma continuousOn_normalizedTubeInv (hS : g.NormalizedTubeChartProperties) (D : TubeFace) : ContinuousOn (normalizedTubeInv g D) {u | InNormalizedTube g D u} := by
  rw [_root_.continuousOn_iff']
  intro W hW
  refine ⟨g.normalizedTubeChart D '' (W ∩ g.normalizedTubeDomain D),
    hS.isOpen_image_normalizedTubeChart D _ (hW.inter (hS.isOpen_normalizedTubeDomain D)) inter_subset_right, ?_⟩
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨hw, hu⟩
    exact ⟨⟨normalizedTubeInv g D u, ⟨hw, (normalizedTubeInv_mem_and_chart_eq hu).1⟩, (normalizedTubeInv_mem_and_chart_eq hu).2⟩, hu⟩
  · rintro ⟨⟨p, ⟨hw, hp⟩, rfl⟩, hu⟩
    rw [normalizedTubeInv_normalizedTubeChart hS hp]; exact ⟨hw, hu⟩

lemma continuousAt_normalizedTubeInv (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {u : ComplexTwoSpace} (h : InNormalizedTube g D u) :
    ContinuousAt (normalizedTubeInv g D) u :=
  (continuousOn_normalizedTubeInv hS D).continuousAt ((isOpen_inNormalizedTube hS D).mem_nhds h)

def sectorCellRadius (g : GluingData) (i : Fin 6) (u : ComplexTwoSpace) : ℝ :=
  ‖logCellCoords (sectorVerticalFace i) (sectorEnd i) (g.scaledLogNorm (normalizedTubeInv g (sectorVerticalFace i) u).1) (g.neighborOffset (sectorVerticalFace i) (sectorEnd i) (normalizedTubeInv g (sectorVerticalFace i) u).2)‖

lemma inNormalizedTube_of_inSector (hS : g.NormalizedTubeChartProperties) {i : Fin 6} {u κ : ComplexTwoSpace} (h : g.InSector i u κ) :
    InNormalizedTube g (sectorVerticalFace i) u ∧ InNormalizedTube g (sectorOtherFace i) u := by
  obtain ⟨h1, p, hp, e, -⟩ := h
  rw [sectors_adjacentFace] at h1; rw [sectors_chartFace] at hp e
  exact ⟨(inNormalizedTube_iff_mem_tube hS).mpr ⟨p, hp, e⟩, (inNormalizedTube_iff_mem_tube hS).mpr h1⟩

lemma inSector_of_inNormalizedTube (hS : g.NormalizedTubeChartProperties) {i : Fin 6} {u : ComplexTwoSpace} (h : InNormalizedTube g (sectorVerticalFace i) u) (h' : InNormalizedTube g (sectorOtherFace i) u) :
    g.InSector i u ((g.sectors i).chart (g.fromNormalized (sectorVerticalFace i) (normalizedTubeInv g (sectorVerticalFace i) u))) := by
  refine ⟨by rw [sectors_adjacentFace]; exact (inNormalizedTube_iff_mem_tube hS).mp h', ?_⟩
  rw [sectors_chartFace]
  exact ⟨_, (normalizedTubeInv_mem_and_chart_eq h).1.2.2, (normalizedTubeInv_mem_and_chart_eq h).2, rfl⟩

lemma scaledLogNormRadius_eq_sectorCellRadius (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {i i' : Fin 6} {u κ : ComplexTwoSpace} (h : InNormalizedTube g (sectorVerticalFace i) u)
    (h' : InNormalizedTube g (sectorOtherFace i) u) (hκ : g.InSector i' u κ) : g.scaledLogNormRadius κ = sectorCellRadius g i u ∧ κ.1 ≠ 0 ∧ κ.2 ≠ 0 := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨p', hp', e'⟩ := h'
  obtain ⟨j, hj, -, hk⟩ := hN.neighbor_of_normalizedTubeChart_eq (sectorVerticalFace i) (sectorOtherFace i) (sectorVerticalFace_ne_sectorOtherFace i) p hp p' hp' (e.trans e'.symm)
  have hj' : j = sectorEnd i := neighbor_injective _ _ _ (hj.symm.trans (neighbor_sectorEnd i).symm)
  subst hj'
  rw [e] at hk
  obtain ⟨a, b, c⟩ := hk i' κ hκ
  refine ⟨?_, a, b⟩
  unfold GluingData.scaledLogNormRadius sectorCellRadius
  rw [c, ← e, normalizedTubeInv_normalizedTubeChart hS hp]

end SectorGluing
end MonopoleEquations.BubbleGluing
