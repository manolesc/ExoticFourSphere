import MonopoleEquations.QuotientGluingModel.FoldingMapCrossing
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceTubeGluing
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

def faceFoldRel (g : GluingData) : TubeFace → ComplexTwoSpace → ComplexTwoSpace → Prop
  | .verticalDeck => fun p p' => p' = verticalFoldingMap p
  | .verticalInv => fun p p' => p' = verticalFoldingMap p
  | .horizontalNeg => fun p p' => p' = horizontalNegFoldingMap p
  | .horizontalDeck => g.HorizontalDeckFoldRel
  | _ => fun _ _ => False

variable [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold] [Fact MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold]
  [Fact MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps] [Fact MonopoleEquations.BubbleGluing.FoldingMapsAreInvolutions] [Fact MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties] [Fact MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings]

lemma exists_faceFoldRel_of_foldGluing (hg : g.IsAdmissible) {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) :
    ∃ D l, ∃ p ∈ g.tubeStrip D 1, ∃ p' ∈ g.tubeStrip D 1, faceFoldRel g D p p' ∧ a = ((.middle, l), g.normalizedTubeChart D p) ∧
      b = ((.middle, xor l true), g.normalizedTubeChart D p') := by
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  have F := (Fact.out : MonopoleEquations.BubbleGluing.FoldingMapsAreInvolutions) g hg
  rcases h with h | h | h | h
  · exact ⟨.verticalDeck, exists_mem_tubeStrip_of_tubeGluing M (by rintro p hp _ rfl; exact (F.1.2 p hp).1) h⟩
  · exact ⟨.verticalInv, exists_mem_tubeStrip_of_tubeGluing M (by rintro p hp _ rfl; exact (F.2.1.2 p hp).1) h⟩
  · exact ⟨.horizontalNeg, exists_mem_tubeStrip_of_tubeGluing M (by rintro p hp _ rfl; exact (F.2.2.1.2 p hp).1) h⟩
  · exact ⟨.horizontalDeck, exists_mem_tubeStrip_of_tubeGluing M (fun p hp p' h =>
      (((Fact.out : MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties) g hg).1 p p' hp.1 h).2.1) h⟩

lemma relAfterWalls_of_faceFoldRel_of_eq (hg : g.IsAdmissible) (l : Bool) {D D' : TubeFace} {r s r' s' : ComplexTwoSpace} (hr : r ∈ g.tubeStrip D 1)
    (hs : s ∈ g.tubeStrip D 1) (hr' : r' ∈ g.tubeStrip D' 1) (hs' : s' ∈ g.tubeStrip D' 1)
    (h : faceFoldRel g D r s) (h' : faceFoldRel g D' r' s') (e : g.normalizedTubeChart D r = g.normalizedTubeChart D' r') :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart D s) ((.middle, l), g.normalizedTubeChart D' s') := by
  have S := (Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hg
  have N := (Fact.out : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) g hg
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  by_cases hD : D = D'
  · subst hD
    have := S.injOn_normalizedTubeChart D (mem_normalizedTubeDomain_of_mem_tubeStrip M hr) (mem_normalizedTubeDomain_of_mem_tubeStrip M hr') e
    subst this
    cases D
    case horizontalDeck => exact relAfterWalls_of_horizontalDeckFoldRel hg l hs hs' h h'
    all_goals first
      | exact False.elim h
      | (have : s' = s := Eq.trans h' (Eq.symm h)
         rw [this]; exact relAfterWalls_refl M l hs)
  · obtain ⟨j, rfl, e2, -⟩ := exists_neighbor_of_normalizedTubeChart_eq N M hD hr hr' e
    exfalso
    cases D <;> fin_cases j <;> first | exact h | exact h' | exact absurd e2 (by decide)

lemma relAfterWalls_xor_of_horizontalGluingMap (hg : g.IsAdmissible) (l : Bool) {D D' : TubeFace} {p r s r' s' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontal 1)
    (hp' : horizontalGluingMap p ∈ g.tubeStrip .horizontalNegDeck 1) (hr : r ∈ g.tubeStrip D 1) (hs : s ∈ g.tubeStrip D 1)
    (hr' : r' ∈ g.tubeStrip D' 1) (hs' : s' ∈ g.tubeStrip D' 1) (h : faceFoldRel g D r s) (h' : faceFoldRel g D' r' s')
    (e : g.normalizedTubeChart .horizontal p = g.normalizedTubeChart D r) (e' : g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart D' r') :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart D s) ((.middle, xor l true), g.normalizedTubeChart D' s') := by
  have S := (Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hg
  have N := (Fact.out : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) g hg
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  obtain ⟨j, e1, e2, e3⟩ := exists_neighbor_of_normalizedTubeChart_eq N M (by rintro rfl; exact h) hp hr e
  obtain ⟨j', e1', e2', e3'⟩ := exists_neighbor_of_normalizedTubeChart_eq N M (by rintro rfl; exact h') hp' hr' e'
  have hj : j = 0 ∨ j = 2 := by revert e2; fin_cases j <;> decide
  have hj' : j' = 0 ∨ j' = 2 := by revert e2'; fin_cases j' <;> decide
  have x0 : g.neighborOffset .horizontalNegDeck 0 (horizontalGluingMap p).2 = g.neighborOffset .horizontal 0 p.2 := by
    show g.scaledLogNorm (conj p.2) + 500 = g.scaledLogNorm p.2 + 500
    rw [scaledLogNorm_conj]
  have x2 : g.neighborOffset .horizontalNegDeck 2 (horizontalGluingMap p).2 = g.neighborOffset .horizontal 2 p.2 := by
    show g.scaledLogNorm (localCoordAtOne (conj p.2)) + 2000 = g.scaledLogNorm (localCoordAtOne p.2) + 2000
    rw [localCoordAtOne_conj, scaledLogNorm_conj]
  have one : ∀ i i', g.neighborOffset .horizontal i p.2 < 2 → g.neighborOffset .horizontal i' p.2 < 2 → i = i' := fun i i' a b =>
    S.eq_of_neighborOffset_lt .horizontal i i' p.2 hp.2.1 hp.2.2.1 (by linarith) (by linarith)
  have a1 := hr.2.2.2.2.1
  have a2 := hr'.2.2.2.2.1
  have a3 := hp.2.2.2.1
  have a4 := hp'.2.2.2.2.1
  rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
  · have e1 : D = .verticalDeck := e1
    have e1' : D' = .verticalInv := e1'
    subst e1 e1'
    have h : s = verticalFoldingMap r := h
    have h' : s' = verticalFoldingMap r' := h'
    subst h h'
    exact relAfterWalls_verticalFoldingMap_of_crossing hg l hp hr hr' hs e e'
  · have b1 : g.scaledLogNorm r.1 = g.neighborOffset .horizontal 0 p.2 := e3
    have b2 : g.scaledLogNorm r'.1 = g.neighborOffset .horizontalNegDeck 2 (horizontalGluingMap p).2 - g.scaledLogNorm (horizontalGluingMap p).1 := e3'
    rw [x2] at b2
    exact absurd (one 0 2 (by linarith) (by linarith)) (by decide)
  · have b1 : g.scaledLogNorm r.1 = g.neighborOffset .horizontal 2 p.2 + g.scaledLogNorm p.1 := e3
    have b2 : g.scaledLogNorm r'.1 = g.neighborOffset .horizontalNegDeck 0 (horizontalGluingMap p).2 := e3'
    rw [x0] at b2
    exact absurd (one 0 2 (by linarith) (by linarith)) (by decide)
  · have e1 : D = .horizontalDeck := e1
    have e1' : D' = .horizontalNeg := e1'
    subst e1 e1'
    have h' : s' = horizontalNegFoldingMap r' := h'
    subst h'
    exact relAfterWalls_horizontalNegFoldingMap_of_crossing hg l hp hr hs h hr' e e'

lemma relAfterWalls_of_verticalGluingMap (hg : g.IsAdmissible) (l : Bool) {D D' : TubeFace} {p r s r' s' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .verticalInvDeck 1)
    (hp' : verticalGluingMap p ∈ g.tubeStrip .vertical 1) (hr : r ∈ g.tubeStrip D 1) (hs : s ∈ g.tubeStrip D 1)
    (hr' : r' ∈ g.tubeStrip D' 1) (hs' : s' ∈ g.tubeStrip D' 1) (h : faceFoldRel g D r s) (h' : faceFoldRel g D' r' s')
    (e : g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart D r) (e' : g.normalizedTubeChart .vertical (verticalGluingMap p) = g.normalizedTubeChart D' r') :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart D s) ((.middle, l), g.normalizedTubeChart D' s') := by
  have S := (Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hg
  have N := (Fact.out : MonopoleEquations.BubbleGluing.NeighborPropertiesHold) g hg
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  obtain ⟨j, e1, e2, -⟩ := exists_neighbor_of_normalizedTubeChart_eq N M (by rintro rfl; exact h) hp hr e
  obtain ⟨j', e1', e2', -⟩ := exists_neighbor_of_normalizedTubeChart_eq N M (by rintro rfl; exact h') hp' hr' e'
  have hD : D = .horizontalDeck := by
    revert e2; fin_cases j <;> intro e2 <;> first | exact e1 | exact absurd e2 (by decide)
  have hD' : D' = .horizontalDeck := by
    revert e2'; fin_cases j' <;> intro e2' <;> first | exact e1' | exact absurd e2' (by decide)
  subst hD hD'
  obtain ⟨hper, e''⟩ := ((Fact.out : MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings) g hg).2.2 p hp r (mem_normalizedTubeDomain_of_mem_tubeStrip M hr) e
  have := S.injOn_normalizedTubeChart .horizontalDeck (mem_normalizedTubeDomain_of_mem_tubeStrip M hr') hper (e'.symm.trans e'')
  subst this
  exact relAfterWalls_of_horizontalDeckFoldRel hg l hs hs' (((Fact.out : MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties) g hg).1 r s hr.1 h).2.2.1 h'

lemma relAfterWalls_of_foldGluing_of_pairGluing (hg : g.IsAdmissible) {a a' b b' : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) (h' : g.FoldGluing a' b')
    (gg : g.PairGluing a a') : g.RelAfterWalls b b' := by
  have M := (Fact.out : MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold) g hg
  have W := (Fact.out : MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps) g hg
  obtain ⟨D, l, r, hr, s, hs, f, rfl, rfl⟩ := exists_faceFoldRel_of_foldGluing hg h
  obtain ⟨D', l', r', hr', s', hs', f', rfl, rfl⟩ := exists_faceFoldRel_of_foldGluing hg h'
  rcases gg with gg | gg
  · obtain ⟨m, p, hp, p', hp', rfl, e, e'⟩ :=
      exists_mem_tubeStrip_of_tubeGluing M (by rintro p hp _ rfl; exact (W.1.2 p hp).1) gg
    simp only [Prod.mk.injEq, true_and] at e e'
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, e'⟩ := e'
    exact relAfterWalls_xor_of_horizontalGluingMap hg _ hp hp' hr hs hr' hs' f f' e.symm e'.symm
  · obtain ⟨m, p, hp, p', hp', rfl, e, e'⟩ :=
      exists_mem_tubeStrip_of_tubeGluing M (by rintro p hp _ rfl; exact (W.2.2 p hp).1) gg
    simp only [Prod.mk.injEq, true_and, Bool.xor_false] at e e'
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, e'⟩ := e'
    exact relAfterWalls_of_verticalGluingMap hg _ hp hp' hr hs hr' hs' f f' e.symm e'.symm

end MonopoleEquations.FaceTubeGluing

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FaceTubeGluing

theorem foldGluingRespectsRelAfterWalls [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold]
    [Fact MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold] [Fact MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps] [Fact MonopoleEquations.BubbleGluing.FoldingMapsAreInvolutions] [Fact MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties]
    [Fact MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings] : MonopoleEquations.BubbleGluing.FoldGluingRespectsRelAfterWalls := by
  intro g hg a a' b b' h h' r
  rcases r with ⟨-, rfl⟩ | ⟨_, _, ⟨-, rfl⟩, gg, ⟨-, rfl⟩⟩
  · obtain ⟨D, l, r, hr, s, hs, f, rfl, rfl⟩ := exists_faceFoldRel_of_foldGluing hg h
    obtain ⟨D', l', r', hr', s', hs', f', e, rfl⟩ := exists_faceFoldRel_of_foldGluing hg h'
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨rfl, e⟩ := e
    exact relAfterWalls_of_faceFoldRel_of_eq hg _ hr hs hr' hs' f f' e
  · rcases gg with gg | gg
    · exact relAfterWalls_of_foldGluing_of_pairGluing hg h h' gg
    · exact relAfterWalls_symm (relAfterWalls_of_foldGluing_of_pairGluing hg h' h gg)

instance instFactFoldGluingRespectsRelAfterWalls
    [Fact MonopoleEquations.BubbleGluing.ParameterBoundsHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MonopoleEquations.BubbleGluing.NeighborPropertiesHold]
    [Fact MonopoleEquations.BubbleGluing.MiddleDomainPropertiesHold] [Fact MonopoleEquations.BubbleGluing.GluingMapsAreStripGluingMaps] [Fact MonopoleEquations.BubbleGluing.FoldingMapsAreInvolutions] [Fact MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties]
    [Fact MonopoleEquations.BubbleGluing.TubeChartsCompatibleAtCrossings] : Fact MonopoleEquations.BubbleGluing.FoldGluingRespectsRelAfterWalls := ⟨foldGluingRespectsRelAfterWalls⟩

end MonopoleEquations.BubbleGluing
