import MonopoleEquations.QuotientGluingModel.TubeGluingRelationSymmetries
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceTubeGluing
open MonopoleEquations.BubbleGluing

def isEndWithoutCell : TubeFace → Fin 3 → Bool
  | .vertical => ![false, true, false] | .verticalDeck => ![false, true, false]
  | .verticalInv => ![false, true, false] | .verticalInvDeck => ![true, false, false]
  | .horizontal => ![true, false, true] | .horizontalNegDeck => ![true, false, true]
  | .horizontalDeck => ![true, true, true] | .horizontalNeg => ![false, false, true]

lemma isEndWithoutCell_of_lt_norm_logCellCoords (D : TubeFace) (j : Fin 3) (ρ e : ℝ) (h1 : -1 < ρ) (h2 : ρ < 1)
    (h3 : -1 < neighborLogRadius D j ρ e) (h4 : neighborLogRadius D j ρ e < 1) (h5 : 30 < ‖logCellCoords D j ρ e‖) :
    isEndWithoutCell D j = true := by
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h5
  rcases h5 with h | h <;> rcases lt_abs.1 h with h | h
  all_goals (cases D <;> fin_cases j <;> simp [isEndWithoutCell, neighborLogRadius, logCellCoords] at h h3 h4 ⊢ <;> linarith)

lemma neighbor_injective : ∀ (D : TubeFace) (j j' : Fin 3), neighbor D j = neighbor D j' → j = j' := by
  intro D; cases D <;> decide

variable {g : GluingData}

lemma exists_neighbor_of_normalizedTubeChart_eq (N : g.TubeNeighborProperties) (M : g.MiddleDomainProperties) {D D' : TubeFace} (hD : D ≠ D') {p p' : ComplexTwoSpace}
    (hp : p ∈ g.tubeStrip D 1) (hp' : p' ∈ g.tubeStrip D' 1) (h : g.normalizedTubeChart D p = g.normalizedTubeChart D' p') :
    ∃ j, D' = neighbor D j ∧ isEndWithoutCell D j = true ∧ g.scaledLogNorm p'.1 = neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) := by
  obtain ⟨j, e1, e2, -⟩ := N.neighbor_of_normalizedTubeChart_eq D D' hD p (mem_normalizedTubeDomain_of_mem_tubeStrip M hp) p' (mem_normalizedTubeDomain_of_mem_tubeStrip M hp') h
  exact ⟨j, e1, isEndWithoutCell_of_lt_norm_logCellCoords D j _ _ hp.2.2.2.1 hp.2.2.2.2.1 (hp.2.2.2.2.2 j).1
    (e2 ▸ hp'.2.2.2.2.1) (hp.2.2.2.2.2 j).2, e2⟩

lemma exists_mem_tubeStrip_neighbor_of_neighborOffset_lt (N : g.TubeNeighborProperties) (M : g.MiddleDomainProperties) {D : TubeFace} (j : Fin 3) {p : ComplexTwoSpace}
    (hp : p ∈ g.tubeStrip D 1) (he : g.neighborOffset D j p.2 < 1) (hn : ∀ ρ e, neighborLogRadius D j ρ e = e)
    (hD : neighbor D j ≠ D) : ∃ p' ∈ g.tubeStrip (neighbor D j) 1, g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p := by
  obtain ⟨p', h1, h2⟩ := N.exists_normalizedTubeChart_neighbor_eq D j p (mem_normalizedTubeDomain_of_mem_tubeStrip M hp) (by linarith)
  obtain ⟨j', e1, e2, -⟩ := N.neighbor_of_normalizedTubeChart_eq D (neighbor D j) hD.symm p (mem_normalizedTubeDomain_of_mem_tubeStrip M hp) p' h1 h2.symm
  have := neighbor_injective D j j' e1
  subst this
  exact ⟨p', mem_tubeStrip_one_of_mem_middleDomain M h1 (h2 ▸ normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip M hp) (by rw [e2, hn]; exact he), h2⟩

variable [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] [Fact MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold]
  [Fact MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps] [Fact MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties] [Fact MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings]

lemma relAfterWalls_horizontalDeckPeriodMap (hg : g.IsAdmissible) (l : Bool) {r : ComplexTwoSpace} (hr : r ∈ g.tubeStrip .horizontalDeck 1)
    (hr' : g.horizontalDeckPeriodMap r ∈ g.tubeStrip .horizontalDeck 1) :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart .horizontalDeck r) ((.middle, l), g.normalizedTubeChart .horizontalDeck (g.horizontalDeckPeriodMap r)) := by
  have P := (Fact.out : MonopoleEquations.BubbleGluing.ParameterBoundsHold) g hg
  have N := (Fact.out : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) g hg
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  have h0 : -1 < g.scaledLogNorm ((g.expNegDepth : ℂ) * r.2) + 500 := (hr'.2.2.2.2.2 0).1
  rw [scaledLogNorm_expNegDepth_mul P hr.2.1] at h0
  obtain ⟨p, hp, e⟩ := exists_mem_tubeStrip_neighbor_of_neighborOffset_lt N M (D := .horizontalDeck) 1 hr
    (show 500 - g.scaledLogNorm r.2 < 1 by linarith) (fun _ _ => rfl) (by decide)
  have hp : p ∈ g.tubeStrip .verticalInvDeck 1 := hp
  have e : g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalDeck r := e
  have hW := ((Fact.out : MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps) g hg).2.1.1 hp
  obtain ⟨-, e'⟩ := ((Fact.out : MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings) g hg).2.2 p hp r (mem_normalizedTubeDomain_of_mem_tubeStrip M hr) e
  rw [← e, ← e']
  exact relAfterWalls_verticalGluingMap M l hp hW

lemma relAfterWalls_of_horizontalDeckFoldRel (hg : g.IsAdmissible) (l : Bool) {r s s' : ComplexTwoSpace} (hs : s ∈ g.tubeStrip .horizontalDeck 1)
    (hs' : s' ∈ g.tubeStrip .horizontalDeck 1) (h : g.HorizontalDeckFoldRel r s) (h' : g.HorizontalDeckFoldRel r s') :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart .horizontalDeck s) ((.middle, l), g.normalizedTubeChart .horizontalDeck s') := by
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  rcases ((Fact.out : MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties) g hg).2.2.1 r s hs s' hs' h h' with e | e | e
  · rw [e]; exact relAfterWalls_refl M l hs
  · subst e; exact relAfterWalls_horizontalDeckPeriodMap hg l hs hs'
  · subst e; exact relAfterWalls_symm (relAfterWalls_horizontalDeckPeriodMap hg l hs' hs)

end MonopoleEquations.FaceTubeGluing
