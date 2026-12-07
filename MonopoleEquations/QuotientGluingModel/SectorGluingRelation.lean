import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps

open scoped ComplexConjugate
open Set Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.SectorGluingInjectivity
open MonopoleEquations.BubbleGluing

lemma localCoordAtOne_inj {w w' : ℂ} (h1 : w ≠ 1) (h1' : w' ≠ 1) (h : localCoordAtOne w = localCoordAtOne w') : w = w' := by
  unfold localCoordAtOne at h
  by_cases hw : w + 1 = 0
  · by_cases hw' : w' + 1 = 0
    · linear_combination hw - hw'
    · rw [hw, div_zero, eq_comm, div_eq_zero_iff] at h
      rcases h with h | h
      · exact absurd (by linear_combination h / 2) h1'
      · exact absurd h hw'
  · by_cases hw' : w' + 1 = 0
    · rw [hw', div_zero, div_eq_zero_iff] at h
      rcases h with h | h
      · exact absurd (by linear_combination h / 2) h1
      · exact absurd h hw
    · rw [div_eq_div_iff hw hw'] at h
      linear_combination h / 4

lemma transitionAtZero_inj {f f' : ℂ} (h0 : f ≠ 0) (h0' : f' ≠ 0) (h : transitionAtZero f = transitionAtZero f') : f = f' := by
  unfold transitionAtZero at h
  by_cases hw : 2 - f = 0
  · by_cases hw' : 2 - f' = 0
    · linear_combination hw' - hw
    · rw [hw, div_zero, eq_comm, div_eq_zero_iff] at h
      rcases h with h | h
      · exact absurd (by linear_combination h / 2) h0'
      · exact absurd h hw'
  · by_cases hw' : 2 - f' = 0
    · rw [hw', div_zero, div_eq_zero_iff] at h
      rcases h with h | h
      · exact absurd (by linear_combination h / 2) h0
      · exact absurd h hw
    · rw [div_eq_div_iff hw hw'] at h
      linear_combination h / 4

lemma transitionAtInfinity_inj {f f' : ℂ} (h : transitionAtInfinity f = transitionAtInfinity f') : f = f' := by
  unfold transitionAtInfinity at h
  by_cases hw : 2 * f - 1 = 0
  · by_cases hw' : 2 * f' - 1 = 0
    · linear_combination (hw - hw') / 2
    · rw [hw, div_zero, eq_comm, div_eq_zero_iff] at h
      rcases h with h | h
      · norm_num at h
      · exact absurd h hw'
  · by_cases hw' : 2 * f' - 1 = 0
    · rw [hw', div_zero, div_eq_zero_iff] at h
      rcases h with h | h
      · norm_num at h
      · exact absurd h hw
    · rw [div_eq_div_iff hw hw'] at h
      linear_combination -h / 4

lemma eq_of_div_eq_div_of_ne_zero {a x y : ℂ} (ha : a ≠ 0) (h : a / x = a / y) : x = y := by
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact inv_injective (mul_left_cancel₀ ha h)

lemma eq_of_conj_eq_conj {x y : ℂ} (h : conj x = conj y) : x = y := (RingHom.injective _) h

lemma coords_ne_of_mem_tubeDomain (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) (h : p ∈ tubeDomain k D) : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  cases D <;> simp only [tubeDomain, verticalTubeDomain, horizontalTubeDomain, mem_ofPred_eq] at h <;> exact ⟨h.1, h.2.2.1, h.2.2.2⟩

lemma expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := by
  simp only [GluingData.expNegDepth, ne_eq, ofReal_eq_zero]; exact (Real.exp_pos _).ne'
lemma expNegTwoThirdsDepth_ne_zero (g : GluingData) : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := by
  simp only [GluingData.expNegTwoThirdsDepth, ne_eq, ofReal_eq_zero]; exact (Real.exp_pos _).ne'

lemma sectors_chart_inj (g : GluingData) (i : Fin 6) (p p' : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1)
    (h1' : p'.1 ≠ 0) (h2' : p'.2 ≠ 0) (h3' : p'.2 ≠ 1) (h : (g.sectors i).chart p = (g.sectors i).chart p') :
    p = p' := by
  have hq := expNegDepth_ne_zero g
  have hQ := expNegTwoThirdsDepth_ne_zero g
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  simp only at h1 h2 h3 h1' h2' h3'
  fin_cases i <;> simp only [GluingData.sectors, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
    Matrix.cons_val_one, Prod.mk.injEq] at h ⊢
  all_goals obtain ⟨ha, hb⟩ : _ ∧ _ := by first | exact h | exact Prod.ext_iff.1 h
  · exact ⟨(div_left_inj' hQ).1 ha, localCoordAtOne_inj h3 h3' ((div_left_inj' hQ).1 hb)⟩
  · have ex : x = x' := mul_left_cancel₀ hQ (eq_of_div_eq_div_of_ne_zero (neg_ne_zero.2 hq) ha)
    subst ex
    refine ⟨rfl, transitionAtZero_inj h2 h2' (mul_left_cancel₀ (mul_ne_zero hQ (pow_ne_zero 2 h1))
      (eq_of_div_eq_div_of_ne_zero (pow_ne_zero 2 hq) hb))⟩
  · have ex : x = x' := eq_of_conj_eq_conj (mul_left_cancel₀ hQ (eq_of_div_eq_div_of_ne_zero (neg_ne_zero.2 hq) ha))
    exact ⟨ex, transitionAtZero_inj h2 h2' (eq_of_conj_eq_conj (neg_inj.1 ((div_left_inj' hQ).1 hb)))⟩
  · exact ⟨(div_left_inj' hQ).1 ha, localCoordAtOne_inj h3 h3' ((div_left_inj' hQ).1 hb)⟩
  · have ex : x = x' := eq_of_conj_eq_conj (mul_left_cancel₀ hQ (eq_of_div_eq_div_of_ne_zero (neg_ne_zero.2 hq) ha))
    subst ex
    refine ⟨rfl, transitionAtZero_inj h2 h2' (eq_of_conj_eq_conj (mul_left_cancel₀ (mul_ne_zero hQ
      (pow_ne_zero 2 ((map_ne_zero _).2 h1))) (eq_of_div_eq_div_of_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hq)) hb)))⟩
  · have ex : x = x' := mul_left_cancel₀ hQ (eq_of_div_eq_div_of_ne_zero (neg_ne_zero.2 hq) ha)
    exact ⟨ex, transitionAtInfinity_inj (neg_inj.1 ((div_left_inj' hQ).1 hb))⟩

def GluingRelInSector (g : GluingData) (i : Fin 6) (a b : LabeledPiece × ComplexTwoSpace) : Prop :=
  a.1.1 = .middle ∧ b.1.1 = (g.sectors i).endPiece ∧ b.1.2 = xor a.1.2 (g.sectors i).flipsLabel ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.endDomain ∧
    g.InSector i a.2 b.2

lemma gluingRelInSector_left_unique (g : GluingData) (i : Fin 6) (a a' b : LabeledPiece × ComplexTwoSpace) (h : GluingRelInSector g i a b) (h' : GluingRelInSector g i a' b) : a = a' := by
  obtain ⟨⟨P, c⟩, u⟩ := a
  obtain ⟨⟨P', c'⟩, u'⟩ := a'
  obtain ⟨h1, -, h3, -, -, -, p, hp, e1, e2⟩ := h
  obtain ⟨h1', -, h3', -, -, -, p', hp', e1', e2'⟩ := h'
  simp only at h1 h1' h3 h3' e1 e1'
  subst h1 h1'
  have d := coords_ne_of_mem_tubeDomain _ _ _ hp
  have d' := coords_ne_of_mem_tubeDomain _ _ _ hp'
  have ep : p = p' := sectors_chart_inj g i p p' d.1 d.2.1 d.2.2 d'.1 d'.2.1 d'.2.2 (e2.symm.trans e2')
  subst ep
  have ec : c = c' := by
    have := h3.symm.trans h3'
    revert this; cases c <;> cases c' <;> cases (g.sectors i).flipsLabel <;> simp
  rw [← e1, e1', ec]

lemma identityRel_self_of_mem_middleDomain (g : GluingData) (a : LabeledPiece × ComplexTwoSpace) (h1 : a.1.1 = .middle) (h2 : a.2 ∈ g.middleDomain) : IdentityRel g.pieceDomain a a := by
  obtain ⟨⟨P, c⟩, u⟩ := a
  simp only at h1
  subst h1
  exact ⟨h2, rfl⟩

lemma relAfterFolds_refl (g : GluingData) (a : LabeledPiece × ComplexTwoSpace) (h1 : a.1.1 = .middle) (h2 : a.2 ∈ g.middleDomain) : g.RelAfterFolds a a :=
  Or.inl (Or.inl (identityRel_self_of_mem_middleDomain g a h1 h2))

lemma relAfterFolds_of_pairGluingSymm_or_foldGluing (g : GluingData) (a a' : LabeledPiece × ComplexTwoSpace) (h1 : a.1.1 = .middle) (h2 : a.2 ∈ g.middleDomain) (h1' : a'.1.1 = .middle)
    (h2' : a'.2 ∈ g.middleDomain) (h : g.PairGluingSymm a a' ∨ g.FoldGluing a a') : g.RelAfterFolds a a' := by
  rcases h with h | h
  · exact Or.inl (Or.inr ⟨a, a', identityRel_self_of_mem_middleDomain g a h1 h2, h, identityRel_self_of_mem_middleDomain g a' h1' h2'⟩)
  · exact Or.inr ⟨a, a', Or.inl (identityRel_self_of_mem_middleDomain g a h1 h2), h, Or.inl (identityRel_self_of_mem_middleDomain g a' h1' h2')⟩

def sectorPiece : Fin 6 → GluingPiece := ![.firstEnd, .firstEnd, .firstEnd, .secondEnd, .secondEnd, .secondEnd]
def sectorVerticalFace : Fin 6 → TubeFace := ![.verticalInv, .vertical, .verticalInv, .vertical, .verticalDeck, .verticalInvDeck]
def sectorOtherFace : Fin 6 → TubeFace := ![.verticalInvDeck, .horizontalNegDeck, .horizontal, .verticalDeck, .horizontalNeg, .horizontalNeg]
lemma sectors_endPiece (g : GluingData) (i : Fin 6) : (g.sectors i).endPiece = sectorPiece i := by fin_cases i <;> rfl
lemma sectors_chartFace (g : GluingData) (i : Fin 6) : (g.sectors i).chartFace = sectorVerticalFace i := by fin_cases i <;> rfl
lemma sectors_adjacentFace (g : GluingData) (i : Fin 6) : (g.sectors i).adjacentFace = sectorOtherFace i := by fin_cases i <;> rfl
lemma sectorVerticalFace_ne_sectorOtherFace (i : Fin 6) : sectorVerticalFace i ≠ sectorOtherFace i := by fin_cases i <;> decide
lemma sectorFaces_not_both_shared_of_ne (i j : Fin 6) (h : i ≠ j) :
    (sectorVerticalFace j ≠ sectorVerticalFace i ∧ sectorVerticalFace j ≠ sectorOtherFace i) ∨ (sectorOtherFace j ≠ sectorVerticalFace i ∧ sectorOtherFace j ≠ sectorOtherFace i) := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

end MonopoleEquations.SectorGluingInjectivity
