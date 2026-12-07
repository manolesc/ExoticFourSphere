import MonopoleEquations.QuotientGluingModel.SectorCharts
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
def IsNeighborCompatible (g : GluingData) (D D' : TubeFace) (p p' : ComplexTwoSpace) : Prop := ∃ j, D' = neighbor D j ∧
  g.scaledLogNorm p'.1 = neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧
  ∀ i κ, g.InSector i (g.normalizedTubeChart D p) κ → κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧
    (g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) = logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)

def sectorFaces : Fin 6 → TubeFace × TubeFace :=
  ![(.verticalInv, .verticalInvDeck), (.vertical, .horizontalNegDeck), (.verticalInv, .horizontal), (.vertical, .verticalDeck), (.verticalDeck, .horizontalNeg), (.verticalInvDeck, .horizontalNeg)]
lemma sectors_faces_eq_sectorFaces (i : Fin 6) : (g.sectors i).chartFace = (sectorFaces i).1 ∧ (g.sectors i).adjacentFace = (sectorFaces i).2 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

lemma normalizedTubeChart_mem_tube {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) : g.normalizedTubeChart D p ∈ tube g.params D := ⟨_, hp.2.2, rfl⟩

namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma faces_eq_or_swap_of_inSector {D D' : TubeFace} (hne : D ≠ D') {u κ : ComplexTwoSpace} {i : Fin 6}
    (h1 : u ∈ tube g.params D) (h2 : u ∈ tube g.params D') (hin : g.InSector i u κ) :
    ((g.sectors i).chartFace = D ∧ (g.sectors i).adjacentFace = D') ∨ ((g.sectors i).chartFace = D' ∧ (g.sectors i).adjacentFace = D) := by
  have t1 : u ∈ tube g.params (g.sectors i).adjacentFace := hin.1
  obtain ⟨p, hp, hu, -⟩ := hin.2
  have t2 : u ∈ tube g.params (g.sectors i).chartFace := ⟨p, hp, hu⟩
  have hd : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace := by
    rw [(sectors_faces_eq_sectorFaces i).1, (sectors_faces_eq_sectorFaces i).2]
    have key : ∀ j : Fin 6, (sectorFaces j).1 ≠ (sectorFaces j).2 := by decide
    exact key i
  have a := eq_or_eq_or_eq_of_mem_tube_of_tubeOverlapsAtCorners E.tube_atlas.tubeOverlapsAtCorners D D' _ u h1 h2 t2
  have b := eq_or_eq_or_eq_of_mem_tube_of_tubeOverlapsAtCorners E.tube_atlas.tubeOverlapsAtCorners D D' _ u h1 h2 t1
  rcases a with a | a | a
  · exact absurd a hne
  · rcases b with b | b | b
    · exact absurd b hne
    · exact absurd (a.symm.trans b) hd
    · exact Or.inl ⟨a.symm, b.symm⟩
  · rcases b with b | b | b
    · exact absurd b hne
    · exact Or.inr ⟨a.symm, b.symm⟩
    · exact absurd (a.symm.trans b) hd
lemma inSector_elim_of_not_sectorFaces {D D' : TubeFace} (hne : D ≠ D') {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain D')
    (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' p')
    (hns : ∀ i : Fin 6, ¬(((sectorFaces i).1 = D ∧ (sectorFaces i).2 = D') ∨ ((sectorFaces i).1 = D' ∧ (sectorFaces i).2 = D)))
    {Q : Fin 6 → ComplexTwoSpace → Prop} : ∀ i κ, g.InSector i (g.normalizedTubeChart D p) κ → Q i κ := by
  intro i κ hin
  have := E.faces_eq_or_swap_of_inSector hne (normalizedTubeChart_mem_tube hp) (he ▸ normalizedTubeChart_mem_tube hp') hin
  rw [(sectors_faces_eq_sectorFaces i).1, (sectors_faces_eq_sectorFaces i).2] at this
  exact absurd this (hns i)
lemma sector_index_eq_of_inSector {D D' : TubeFace} (hne : D ≠ D') {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain D')
    (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' p') {i0 : Fin 6}
    (hsel : ∀ i : Fin 6, (((sectorFaces i).1 = D ∧ (sectorFaces i).2 = D') ∨ ((sectorFaces i).1 = D' ∧ (sectorFaces i).2 = D))
      → i = i0) {i : Fin 6} {κ : ComplexTwoSpace} (hin : g.InSector i (g.normalizedTubeChart D p) κ) : i = i0 := by
  have := E.faces_eq_or_swap_of_inSector hne (normalizedTubeChart_mem_tube hp) (he ▸ normalizedTubeChart_mem_tube hp') hin
  rw [(sectors_faces_eq_sectorFaces i).1, (sectors_faces_eq_sectorFaces i).2] at this
  exact hsel i this
lemma eq_chart_of_inSector {i : Fin 6} {u κ : ComplexTwoSpace} (hin : g.InSector i u κ) {X : TubeFace} (hX : (g.sectors i).chartFace = X) {P : ComplexTwoSpace}
    (hP : P ∈ tubeDomain g.params X) (hu : tubeChart g.params X P = u) : κ = (g.sectors i).chart P := by
  obtain ⟨-, p'', hp'', hu'', hκ⟩ := hin
  subst hX
  have := (E.tube_atlas.tubesAreOpenCharts _).2.2.1 hp'' hP (hu''.trans hu.symm)
  rw [hκ, this]

lemma isNeighborCompatible_horizontal_verticalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .verticalDeck)
    (he : g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .verticalDeck p') (hc : IsCornerZeroInfinity (g.fromNormalized .horizontal p) (g.fromNormalized .verticalDeck p')) : IsNeighborCompatible g .horizontal .verticalDeck p p' :=
  ⟨0, rfl, (E.scaledLogNorm_of_isCornerZeroInfinity_horizontal_verticalDeck hp hp' hc).1, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_verticalDeck_horizontal {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (hp' : p' ∈ g.normalizedTubeDomain .horizontal)
    (he : g.normalizedTubeChart .verticalDeck p = g.normalizedTubeChart .horizontal p') (hc : IsCornerZeroInfinity (g.fromNormalized .horizontal p') (g.fromNormalized .verticalDeck p)) : IsNeighborCompatible g .verticalDeck .horizontal p p' :=
  ⟨1, rfl, (E.scaledLogNorm_of_isCornerZeroInfinity_horizontal_verticalDeck hp' hp hc).2, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_horizontalNegDeck_verticalInv {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (hp' : p' ∈ g.normalizedTubeDomain .verticalInv)
    (he : g.normalizedTubeChart .horizontalNegDeck p = g.normalizedTubeChart .verticalInv p') (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalNegDeck p) (g.fromNormalized .verticalInv p')) : IsNeighborCompatible g .horizontalNegDeck .verticalInv p p' :=
  ⟨0, rfl, (E.scaledLogNorm_of_isCornerZeroInfinity_horizontalNegDeck_verticalInv hp hp' hc).1, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_verticalInv_horizontalNegDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInv) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNegDeck)
    (he : g.normalizedTubeChart .verticalInv p = g.normalizedTubeChart .horizontalNegDeck p') (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalNegDeck p') (g.fromNormalized .verticalInv p)) : IsNeighborCompatible g .verticalInv .horizontalNegDeck p p' :=
  ⟨1, rfl, (E.scaledLogNorm_of_isCornerZeroInfinity_horizontalNegDeck_verticalInv hp' hp hc).2, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_horizontalDeck_vertical {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hp' : p' ∈ g.normalizedTubeDomain .vertical)
    (he : g.normalizedTubeChart .horizontalDeck p = g.normalizedTubeChart .vertical p') (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalDeck p) (g.fromNormalized .vertical p')) : IsNeighborCompatible g .horizontalDeck .vertical p p' :=
  ⟨0, rfl, (E.scaledLogNorm_of_isCornerZeroInfinity_horizontalDeck_vertical hp hp' hc).1, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_vertical_horizontalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .vertical) (hp' : p' ∈ g.normalizedTubeDomain .horizontalDeck)
    (he : g.normalizedTubeChart .vertical p = g.normalizedTubeChart .horizontalDeck p') (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalDeck p') (g.fromNormalized .vertical p)) : IsNeighborCompatible g .vertical .horizontalDeck p p' :=
  ⟨1, rfl, (E.scaledLogNorm_of_isCornerZeroInfinity_horizontalDeck_vertical hp' hp hc).2, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_horizontalNeg_verticalInvDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .verticalInvDeck)
    (he : g.normalizedTubeChart .horizontalNeg p = g.normalizedTubeChart .verticalInvDeck p') (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalNeg p) (g.fromNormalized .verticalInvDeck p')) : IsNeighborCompatible g .horizontalNeg .verticalInvDeck p p' := by
  refine ⟨0, rfl, (E.scaledLogNorm_of_isCornerZeroInfinity_horizontalNeg_verticalInvDeck hp hp' hc).1, ?_⟩
  intro i κ hin
  have hi : i = 5 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .verticalInvDeck) rfl hp'.2.2 he.symm
  have s := E.sector_five_scaledLogNorm_eq hp hp' hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.2.2.1 s.2.2.2.2.2⟩
lemma isNeighborCompatible_verticalInvDeck_horizontalNeg {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNeg)
    (he : g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalNeg p') (hc : IsCornerZeroInfinity (g.fromNormalized .horizontalNeg p') (g.fromNormalized .verticalInvDeck p)) : IsNeighborCompatible g .verticalInvDeck .horizontalNeg p p' := by
  refine ⟨1, rfl, (E.scaledLogNorm_of_isCornerZeroInfinity_horizontalNeg_verticalInvDeck hp' hp hc).2, ?_⟩
  intro i κ hin
  have hi : i = 5 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .verticalInvDeck) rfl hp.2.2 rfl
  have s := E.sector_five_scaledLogNorm_eq hp' hp hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.1 s.2.2.2.1⟩
lemma isNeighborCompatible_horizontal_verticalInv {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .verticalInv)
    (he : g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .verticalInv p') (hc : IsCornerInfinityZero (g.fromNormalized .horizontal p) (g.fromNormalized .verticalInv p')) : IsNeighborCompatible g .horizontal .verticalInv p p' := by
  refine ⟨1, rfl, (E.scaledLogNorm_of_isCornerInfinityZero_horizontal_verticalInv hp hp' hc).1, ?_⟩
  intro i κ hin
  have hi : i = 2 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .verticalInv) rfl hp'.2.2 he.symm
  have s := E.sector_two_scaledLogNorm_eq hp hp' hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.2.2.1 s.2.2.2.2.2⟩
lemma isNeighborCompatible_verticalInv_horizontal {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInv) (hp' : p' ∈ g.normalizedTubeDomain .horizontal)
    (he : g.normalizedTubeChart .verticalInv p = g.normalizedTubeChart .horizontal p') (hc : IsCornerInfinityZero (g.fromNormalized .horizontal p') (g.fromNormalized .verticalInv p)) : IsNeighborCompatible g .verticalInv .horizontal p p' := by
  refine ⟨0, rfl, (E.scaledLogNorm_of_isCornerInfinityZero_horizontal_verticalInv hp' hp hc).2, ?_⟩
  intro i κ hin
  have hi : i = 2 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .verticalInv) rfl hp.2.2 rfl
  have s := E.sector_two_scaledLogNorm_eq hp' hp hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.1 s.2.2.2.1⟩
lemma isNeighborCompatible_horizontalNegDeck_vertical {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (hp' : p' ∈ g.normalizedTubeDomain .vertical)
    (he : g.normalizedTubeChart .horizontalNegDeck p = g.normalizedTubeChart .vertical p') (hc : IsCornerInfinityZero (g.fromNormalized .horizontalNegDeck p) (g.fromNormalized .vertical p')) : IsNeighborCompatible g .horizontalNegDeck .vertical p p' := by
  refine ⟨1, rfl, (E.scaledLogNorm_of_isCornerInfinityZero_horizontalNegDeck_vertical hp hp' hc).1, ?_⟩
  intro i κ hin
  have hi : i = 1 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .vertical) rfl hp'.2.2 he.symm
  have s := E.sector_one_scaledLogNorm_eq hp hp' hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.2.2.1 s.2.2.2.2.2⟩
lemma isNeighborCompatible_vertical_horizontalNegDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .vertical) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNegDeck)
    (he : g.normalizedTubeChart .vertical p = g.normalizedTubeChart .horizontalNegDeck p') (hc : IsCornerInfinityZero (g.fromNormalized .horizontalNegDeck p') (g.fromNormalized .vertical p)) : IsNeighborCompatible g .vertical .horizontalNegDeck p p' := by
  refine ⟨0, rfl, (E.scaledLogNorm_of_isCornerInfinityZero_horizontalNegDeck_vertical hp' hp hc).2, ?_⟩
  intro i κ hin
  have hi : i = 1 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .vertical) rfl hp.2.2 rfl
  have s := E.sector_one_scaledLogNorm_eq hp' hp hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.1 s.2.2.2.1⟩
lemma isNeighborCompatible_horizontalDeck_verticalInvDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hp' : p' ∈ g.normalizedTubeDomain .verticalInvDeck)
    (he : g.normalizedTubeChart .horizontalDeck p = g.normalizedTubeChart .verticalInvDeck p') (hc : IsCornerInfinityZero (g.fromNormalized .horizontalDeck p) (g.fromNormalized .verticalInvDeck p')) : IsNeighborCompatible g .horizontalDeck .verticalInvDeck p p' :=
  ⟨1, rfl, (E.scaledLogNorm_of_isCornerInfinityZero_horizontalDeck_verticalInvDeck hp hp' hc).1, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_verticalInvDeck_horizontalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hp' : p' ∈ g.normalizedTubeDomain .horizontalDeck)
    (he : g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalDeck p') (hc : IsCornerInfinityZero (g.fromNormalized .horizontalDeck p') (g.fromNormalized .verticalInvDeck p)) : IsNeighborCompatible g .verticalInvDeck .horizontalDeck p p' :=
  ⟨0, rfl, (E.scaledLogNorm_of_isCornerInfinityZero_horizontalDeck_verticalInvDeck hp' hp hc).2, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_horizontalNeg_verticalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .verticalDeck)
    (he : g.normalizedTubeChart .horizontalNeg p = g.normalizedTubeChart .verticalDeck p') (hc : IsCornerInfinityZero (g.fromNormalized .horizontalNeg p) (g.fromNormalized .verticalDeck p')) : IsNeighborCompatible g .horizontalNeg .verticalDeck p p' := by
  refine ⟨1, rfl, (E.scaledLogNorm_of_isCornerInfinityZero_horizontalNeg_verticalDeck hp hp' hc).1, ?_⟩
  intro i κ hin
  have hi : i = 4 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .verticalDeck) rfl hp'.2.2 he.symm
  have s := E.sector_four_scaledLogNorm_eq hp hp' hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.2.2.1 s.2.2.2.2.2⟩
lemma isNeighborCompatible_verticalDeck_horizontalNeg {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNeg)
    (he : g.normalizedTubeChart .verticalDeck p = g.normalizedTubeChart .horizontalNeg p') (hc : IsCornerInfinityZero (g.fromNormalized .horizontalNeg p') (g.fromNormalized .verticalDeck p)) : IsNeighborCompatible g .verticalDeck .horizontalNeg p p' := by
  refine ⟨0, rfl, (E.scaledLogNorm_of_isCornerInfinityZero_horizontalNeg_verticalDeck hp' hp hc).2, ?_⟩
  intro i κ hin
  have hi : i = 4 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .verticalDeck) rfl hp.2.2 rfl
  have s := E.sector_four_scaledLogNorm_eq hp' hp hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.1 s.2.2.2.1⟩
lemma isNeighborCompatible_vertical_verticalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .vertical) (hp' : p' ∈ g.normalizedTubeDomain .verticalDeck)
    (he : g.normalizedTubeChart .vertical p = g.normalizedTubeChart .verticalDeck p') (hc : IsCornerIndexTwo g.params (g.fromNormalized .vertical p) (g.fromNormalized .verticalDeck p')) : IsNeighborCompatible g .vertical .verticalDeck p p' := by
  refine ⟨2, rfl, (E.scaledLogNorm_eq_of_isCornerIndexTwo_vertical_verticalDeck hp hp' hc).1, ?_⟩
  intro i κ hin
  have hi : i = 3 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .vertical) rfl hp.2.2 rfl
  have s := E.sector_three_scaledLogNorm_eq hp hp' hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.1 s.2.2.2.1⟩
lemma isNeighborCompatible_verticalDeck_vertical {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (hp' : p' ∈ g.normalizedTubeDomain .vertical)
    (he : g.normalizedTubeChart .verticalDeck p = g.normalizedTubeChart .vertical p') (hc : IsCornerIndexTwo g.params (g.fromNormalized .vertical p') (g.fromNormalized .verticalDeck p)) : IsNeighborCompatible g .verticalDeck .vertical p p' := by
  refine ⟨2, rfl, (E.scaledLogNorm_eq_of_isCornerIndexTwo_vertical_verticalDeck hp' hp hc).2, ?_⟩
  intro i κ hin
  have hi : i = 3 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .vertical) rfl hp'.2.2 he.symm
  have s := E.sector_three_scaledLogNorm_eq hp' hp hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.2.2.1 s.2.2.2.2.2⟩
lemma isNeighborCompatible_verticalInvDeck_verticalInv {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInvDeck) (hp' : p' ∈ g.normalizedTubeDomain .verticalInv)
    (he : g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .verticalInv p') (hc : IsCornerIndexTwo g.params (g.fromNormalized .verticalInvDeck p) (g.fromNormalized .verticalInv p')) : IsNeighborCompatible g .verticalInvDeck .verticalInv p p' := by
  refine ⟨2, rfl, (E.scaledLogNorm_eq_of_isCornerIndexTwo_verticalInvDeck_verticalInv hp hp' hc).1, ?_⟩
  intro i κ hin
  have hi : i = 0 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .verticalInv) rfl hp'.2.2 he.symm
  have s := E.sector_zero_scaledLogNorm_eq hp hp' hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.2.2.1 s.2.2.2.2.2⟩
lemma isNeighborCompatible_verticalInv_verticalInvDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInv) (hp' : p' ∈ g.normalizedTubeDomain .verticalInvDeck)
    (he : g.normalizedTubeChart .verticalInv p = g.normalizedTubeChart .verticalInvDeck p') (hc : IsCornerIndexTwo g.params (g.fromNormalized .verticalInvDeck p') (g.fromNormalized .verticalInv p)) : IsNeighborCompatible g .verticalInv .verticalInvDeck p p' := by
  refine ⟨2, rfl, (E.scaledLogNorm_eq_of_isCornerIndexTwo_verticalInvDeck_verticalInv hp' hp hc).2, ?_⟩
  intro i κ hin
  have hi : i = 0 := E.sector_index_eq_of_inSector (by decide) hp hp' he (by decide) hin
  subst hi
  have hκ := E.eq_chart_of_inSector hin (X := .verticalInv) rfl hp.2.2 rfl
  have s := E.sector_zero_scaledLogNorm_eq hp' hp hc
  rw [hκ]; exact ⟨s.1, s.2.1, Prod.ext s.2.2.1 s.2.2.2.1⟩
lemma isNeighborCompatible_horizontal_horizontalDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .horizontalDeck)
    (he : g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .horizontalDeck p') (hc : IsNodeCorner g.params (g.fromNormalized .horizontal p) (g.fromNormalized .horizontalDeck p')) : IsNeighborCompatible g .horizontal .horizontalDeck p p' :=
  ⟨2, rfl, (E.scaledLogNorm_eq_of_isNodeCorner_horizontal_horizontalDeck hp hp' hc).1, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_horizontalDeck_horizontal {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hp' : p' ∈ g.normalizedTubeDomain .horizontal)
    (he : g.normalizedTubeChart .horizontalDeck p = g.normalizedTubeChart .horizontal p') (hc : IsNodeCorner g.params (g.fromNormalized .horizontal p') (g.fromNormalized .horizontalDeck p)) : IsNeighborCompatible g .horizontalDeck .horizontal p p' :=
  ⟨2, rfl, (E.scaledLogNorm_eq_of_isNodeCorner_horizontal_horizontalDeck hp' hp hc).2, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_horizontalNegDeck_horizontalNeg {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNegDeck) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNeg)
    (he : g.normalizedTubeChart .horizontalNegDeck p = g.normalizedTubeChart .horizontalNeg p') (hc : IsNodeCorner g.params (g.fromNormalized .horizontalNegDeck p) (g.fromNormalized .horizontalNeg p')) : IsNeighborCompatible g .horizontalNegDeck .horizontalNeg p p' :=
  ⟨2, rfl, (E.scaledLogNorm_eq_of_isNodeCorner_horizontalNegDeck_horizontalNeg hp hp' hc).1, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩
lemma isNeighborCompatible_horizontalNeg_horizontalNegDeck {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNegDeck)
    (he : g.normalizedTubeChart .horizontalNeg p = g.normalizedTubeChart .horizontalNegDeck p') (hc : IsNodeCorner g.params (g.fromNormalized .horizontalNegDeck p') (g.fromNormalized .horizontalNeg p)) : IsNeighborCompatible g .horizontalNeg .horizontalNegDeck p p' :=
  ⟨2, rfl, (E.scaledLogNorm_eq_of_isNodeCorner_horizontalNegDeck_horizontalNeg hp' hp hc).2, E.inSector_elim_of_not_sectorFaces (by decide) hp hp' he (by decide)⟩

end StandingAssumptions
end MonopoleEquations.NeighborTubeCompatibility
