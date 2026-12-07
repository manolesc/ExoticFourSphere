import MonopoleEquations.QuotientGluingModel.SectorFaceHeights

open Set FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.SectorGluingInjectivity
open MonopoleEquations.BubbleGluing

def IsPartnerSectorUnique (i j : Fin 6) (F : TubeFace) (fl : Bool) : Prop :=
  ∀ i'', sectorPiece i'' = sectorPiece j → (F = sectorVerticalFace i'' ∨ F = sectorOtherFace i'') → i'' = j ∨ (i'' = i ∧ fl = true)

instance instDecidableIsPartnerSectorUnique (i j : Fin 6) (F : TubeFace) (fl : Bool) : Decidable (IsPartnerSectorUnique i j F fl) := by
  unfold IsPartnerSectorUnique; infer_instance

lemma mem_tube_of_inSector (g : GluingData) (i : Fin 6) (u κ : ComplexTwoSpace) (h : g.InSector i u κ) :
    u ∈ tube g.params (sectorVerticalFace i) ∧ u ∈ tube g.params (sectorOtherFace i) := by
  obtain ⟨hT', p, hp, e, -⟩ := h
  rw [sectors_adjacentFace] at hT'
  rw [sectors_chartFace] at hp e
  exact ⟨⟨p, hp, e⟩, hT'⟩

lemma relAfterFolds_of_partner_mem_tube (g : GluingData) (hB : g.TubeNeighborProperties)
    (hI : ∀ a a' b, (g.PairGluingSymm a a' ∨ g.FoldGluing a a') → g.SectorGluing a b → g.SectorGluing a' b)
    (i j : Fin 6) (F : TubeFace) (fl : Bool) (hG : IsPartnerSectorUnique i j F fl) (a a'' a' b : LabeledPiece × ComplexTwoSpace)
    (hab : GluingRelInSector g i a b) (h' : GluingRelInSector g j a' b) (hphi : g.PairGluingSymm a a'' ∨ g.FoldGluing a a'')
    (h1'' : a''.1.1 = .middle) (hl : a''.1.2 = xor a.1.2 fl) (hF : a''.2 ∈ tube g.params F)
    (hm'' : a''.2 ∈ g.middleDomain) : g.RelAfterFolds a a' := by
  obtain ⟨i'', h''⟩ := hI a a'' b hphi ⟨i, hab⟩
  have hK : sectorPiece i'' = sectorPiece j := by
    rw [← sectors_endPiece g, ← sectors_endPiece g]; exact h''.2.1.symm.trans h'.2.1
  obtain ⟨hT, hT'⟩ := mem_tube_of_inSector g i'' _ _ h''.2.2.2.2.2
  have hF' : F = sectorVerticalFace i'' ∨ F = sectorOtherFace i'' := by
    rcases hB.eq_or_eq_or_eq_of_mem_tube _ _ _ _ hT hT' hF with h | h | h
    · exact absurd h (sectorVerticalFace_ne_sectorOtherFace i'')
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases hG i'' hK hF' with rfl | ⟨rfl, rfl⟩
  · rw [← gluingRelInSector_left_unique g _ _ _ _ h'' h']
    exact relAfterFolds_of_pairGluingSymm_or_foldGluing g a a'' hab.1 hab.2.2.2.1 h1'' hm'' hphi
  · have e := gluingRelInSector_left_unique g _ _ _ _ hab h''
    rw [← e] at hl
    revert hl
    generalize a.1.2 = c
    cases c <;> simp

lemma relAfterFolds_of_forward_tubeGluing (g : GluingData) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hB : g.TubeNeighborProperties)
    (hI : ∀ a a' b, (g.PairGluingSymm a a' ∨ g.FoldGluing a a') → g.SectorGluing a b → g.SectorGluing a' b)
    (i j : Fin 6) (D F : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace) (fl : Bool) (hW : g.IsStripGluingMap D F W) (hG : IsPartnerSectorUnique i j F fl)
    (hphi : ∀ x y, g.TubeGluing D F fl (fun p p' => p' = W p) x y → g.PairGluingSymm x y ∨ g.FoldGluing x y)
    (a a' b : LabeledPiece × ComplexTwoSpace) (hab : GluingRelInSector g i a b) (h' : GluingRelInSector g j a' b) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hpu : g.normalizedTubeChart D p = a.2) (hl : g.scaledLogNorm p.1 < 1) : g.RelAfterFolds a a' := by
  obtain ⟨hgl, hT⟩ := tubeGluing_forward_of_isStripGluingMap g hS hM D F W hW fl a hab.1 hab.2.2.2.1 p hp hpu hl
  exact relAfterFolds_of_partner_mem_tube g hB hI i j F fl hG a _ a' b hab h' (hphi _ _ hgl) rfl rfl hT hgl.2.2.2.2.1

lemma relAfterFolds_of_backward_tubeGluing (g : GluingData) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hB : g.TubeNeighborProperties)
    (hI : ∀ a a' b, (g.PairGluingSymm a a' ∨ g.FoldGluing a a') → g.SectorGluing a b → g.SectorGluing a' b)
    (i j : Fin 6) (D F : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace) (fl : Bool) (hW : g.IsStripGluingMap F D W) (hG : IsPartnerSectorUnique i j F fl)
    (hphi : ∀ x y, g.TubeGluing F D fl (fun p p' => p' = W p) y x → g.PairGluingSymm x y ∨ g.FoldGluing x y)
    (a a' b : LabeledPiece × ComplexTwoSpace) (hab : GluingRelInSector g i a b) (h' : GluingRelInSector g j a' b) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D)
    (hpu : g.normalizedTubeChart D p = a.2) (hl : g.scaledLogNorm p.1 < 1) : g.RelAfterFolds a a' := by
  obtain ⟨v, hgl, hT, hm⟩ := exists_tubeGluing_backward_mem_middleDomain g hS hM F D W hW fl a hab.1 hab.2.2.2.1 p hp hpu hl
  exact relAfterFolds_of_partner_mem_tube g hB hI i j F fl hG a ((.middle, xor a.1.2 fl), v) a' b hab h' (hphi _ _ hgl) rfl rfl hT hm

end MonopoleEquations.SectorGluingInjectivity
