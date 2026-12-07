import FourManifoldQuotient.CellHolonomy.ArrangementChamberSets

open Set Complex Filter Topology

namespace FourManifoldQuotient
namespace ChamberHolonomy

lemma coe_chamberSignVector_eq_one_or_neg_one (C : Fin 12) (i : Fin 5) : (chamberSignVector C i : ℝ) = 1 ∨ (chamberSignVector C i : ℝ) = -1 := by
  rcases chamberSignVector_eq_one_or_neg_one C i with h | h <;> simp [h]

lemma mul_add_mul_sub_pos_of_mul_pos (s a b t : ℝ) (ha : 0 < s * a) (hb : 0 < s * b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < s * (a + t * (b - a)) := by
  have e : s * (a + t * (b - a)) = (1 - t) * (s * a) + t * (s * b) := by ring
  rw [e]
  rcases ht1.lt_or_eq with h | h
  · have := mul_pos (sub_pos.2 h) ha; have := mul_nonneg ht0 hb.le; linarith
  · subst h; simpa using hb

lemma add_mul_sub_ne_zero_of_mul_pos (a b t : ℝ) (hab : 0 < b * a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : a + t * (b - a) ≠ 0 := by
  have ha : a ≠ 0 := by rintro rfl; simp at hab
  intro h
  have e : (a + t * (b - a)) * a = (1 - t) * (a * a) + t * (b * a) := by ring
  rw [h, zero_mul] at e
  rcases ht0.eq_or_lt with h0 | h0
  · subst h0; simp at e; exact ha e
  · have := mul_pos h0 hab; have := mul_nonneg (sub_nonneg.2 ht1) (mul_self_nonneg a); linarith

lemma exists_forall_ne_zero_and_sign_preserved (f : Fin 5 → ℝ → ℝ → ℝ) (c : Fin 5 → ℝ) (hc : ∀ i, c i ≠ 0)
    (hf : ∀ i x y t, f i (x + t) (y + 2 * t) = f i x y + t * c i) (x y : ℝ) :
    ∃ x' y', ∀ i, f i x' y' ≠ 0 ∧ (f i x y ≠ 0 → 0 < f i x' y' * f i x y) := by
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi (0:ℝ) ∧
      ∀ i, f i x y ≠ 0 → 0 < (f i x y + t * c i) * f i x y := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
    refine eventually_all.2 fun i => ?_
    by_cases h0 : f i x y = 0
    · exact Eventually.of_forall fun _ h => (h h0).elim
    · have hpos : 0 < (f i x y + 0 * c i) * f i x y := by simpa using mul_self_pos.2 h0
      have hc' : Continuous fun t : ℝ => (f i x y + t * c i) * f i x y := by fun_prop
      exact ((hc'.tendsto 0).eventually (lt_mem_nhds hpos)).mono fun t ht _ => ht
  obtain ⟨t, ht0, ht⟩ := hev.exists
  refine ⟨x + t, y + 2 * t, fun i => ?_⟩
  rw [hf]
  by_cases h0 : f i x y = 0
  · refine ⟨?_, fun h => (h h0).elim⟩
    rw [h0, zero_add]; exact mul_ne_zero (ne_of_gt ht0) (hc i)
  · have := ht i h0
    exact ⟨fun h => by rw [h, zero_mul] at this; exact lt_irrefl _ this, fun _ => this⟩

lemma exists_realAffineForm_ne_zero_and_sign_preserved (x y : ℝ) : ∃ x' y', ∀ i, realAffineForm i x' y' ≠ 0 ∧ (realAffineForm i x y ≠ 0 → 0 < realAffineForm i x' y' * realAffineForm i x y) :=
  exists_forall_ne_zero_and_sign_preserved realAffineForm ![1, 3, 1, 3, 1] (by intro i; fin_cases i <;> norm_num)
    (by intro i x y t; fin_cases i <;> simp [realAffineForm] <;> ring) x y

lemma exists_realLinearPart_ne_zero_and_sign_preserved (x y : ℝ) : ∃ x' y', ∀ i, realLinearPart i x' y' ≠ 0 ∧ (realLinearPart i x y ≠ 0 → 0 < realLinearPart i x' y' * realLinearPart i x y) :=
  exists_forall_ne_zero_and_sign_preserved realLinearPart ![1, 3, 1, 3, 1] (by intro i; fin_cases i <;> norm_num)
    (by intro i x y t; fin_cases i <;> simp [realLinearPart] <;> ring) x y

lemma exists_mem_ambientChamberSet (z : ℂ × ℂ) (hz : z ∈ arrangementComplement) : ∃ C, z ∈ ambientChamberSet C := by
  obtain ⟨x', y', hw⟩ := exists_realAffineForm_ne_zero_and_sign_preserved z.1.re z.2.re
  obtain ⟨C, hC⟩ := exists_chamberSignVector_mul_realAffineForm_pos x' y' fun i => (hw i).1
  refine ⟨C, mem_ambientChamberSet_iff.2 fun i => ?_⟩
  rcases mem_arrangementComplement_iff.1 hz i with h | h
  · left
    have h1 := (hw i).2 h
    have h2 := hC i
    unfold arrangementFormRe
    rcases coe_chamberSignVector_eq_one_or_neg_one C i with hs | hs <;> rw [hs] at h2 ⊢ <;> nlinarith
  · right; exact h

lemma exists_segment_to_ambientImaginaryDirectionSet (z : ℂ × ℂ) (C C' : Fin 12) (h : z ∈ ambientChamberSet C) (h' : z ∈ ambientChamberSet C') :
    ∃ D q, q ∈ ambientImaginaryDirectionSet D ∧ ∀ t ∈ Icc (0:ℝ) 1, segmentPoint z q t ∈ ambientChamberSet C ∧ segmentPoint z q t ∈ ambientChamberSet C' := by
  obtain ⟨x', y', hw⟩ := exists_realLinearPart_ne_zero_and_sign_preserved z.1.im z.2.im
  obtain ⟨D, hD⟩ := exists_imaginaryDirectionSign_mul_realLinearPart_pos x' y' fun i => (hw i).1
  let q : ℂ × ℂ := (⟨z.1.re, x'⟩, ⟨z.2.re, y'⟩)
  have hA : ∀ i, arrangementFormRe i q = arrangementFormRe i z := fun i => rfl
  have hL : ∀ i, arrangementFormIm i q = realLinearPart i x' y' := fun i => rfl
  have key : ∀ C, z ∈ ambientChamberSet C → ∀ t ∈ Icc (0:ℝ) 1, segmentPoint z q t ∈ ambientChamberSet C := by
    intro C hC t ht
    refine mem_ambientChamberSet_iff.2 fun i => ?_
    rcases mem_ambientChamberSet_iff.1 hC i with h | h
    · left; rw [arrangementFormRe_segmentPoint, hA, sub_self, mul_zero, add_zero]; exact h
    · right; rw [arrangementFormIm_segmentPoint, hL]; exact add_mul_sub_ne_zero_of_mul_pos _ _ _ ((hw i).2 h) ht.1 ht.2
  exact ⟨D, q, fun i => by rw [hL]; exact hD i, fun t ht => ⟨key C h t ht, key C' h' t ht⟩⟩

noncomputable def chamberRealPoint (C : Fin 12) : ℂ × ℂ := (⟨((doubledChamberPoint C).1 : ℝ) / 2, 0⟩, ⟨((doubledChamberPoint C).2 : ℝ) / 2, 0⟩)

noncomputable def directionImaginaryPoint (D : Fin 6) : ℂ × ℂ := (⟨0, ((imaginaryDirectionVector D).1 : ℝ)⟩, ⟨0, ((imaginaryDirectionVector D).2 : ℝ)⟩)

noncomputable def chamberDirectionPoint (C : Fin 12) (D : Fin 6) : ℂ × ℂ :=
  (⟨((doubledChamberPoint C).1 : ℝ) / 2, ((imaginaryDirectionVector D).1 : ℝ)⟩, ⟨((doubledChamberPoint C).2 : ℝ) / 2, ((imaginaryDirectionVector D).2 : ℝ)⟩)

lemma chamberSignVector_mul_arrangementFormRe_chamberRealPoint_pos (C : Fin 12) (i : Fin 5) : 0 < (chamberSignVector C i : ℝ) * arrangementFormRe i (chamberRealPoint C) := by
  fin_cases C <;> fin_cases i <;> simp [arrangementFormRe, realAffineForm, chamberRealPoint, chamberSignVector, doubledChamberPoint] <;> norm_num

lemma arrangementFormIm_chamberRealPoint (C : Fin 12) (i : Fin 5) : arrangementFormIm i (chamberRealPoint C) = 0 := by
  fin_cases i <;> simp [arrangementFormIm, realLinearPart, chamberRealPoint]

lemma imaginaryDirectionSign_mul_arrangementFormIm_pos (D : Fin 6) (i : Fin 5) : 0 < (imaginaryDirectionSign D i : ℝ) * arrangementFormIm i (directionImaginaryPoint D) := by
  fin_cases D <;> fin_cases i <;> simp [arrangementFormIm, realLinearPart, directionImaginaryPoint, imaginaryDirectionSign, imaginaryDirectionVector] <;> norm_num

lemma chamberRealPoint_mem_ambientChamberSet (C : Fin 12) : chamberRealPoint C ∈ ambientChamberSet C := mem_ambientChamberSet_iff.2 fun i => Or.inl (chamberSignVector_mul_arrangementFormRe_chamberRealPoint_pos C i)

lemma directionImaginaryPoint_mem_ambientImaginaryDirectionSet (D : Fin 6) : directionImaginaryPoint D ∈ ambientImaginaryDirectionSet D := fun i => imaginaryDirectionSign_mul_arrangementFormIm_pos D i

lemma chamberDirectionPoint_mem_ambientImaginaryDirectionSet (C : Fin 12) (D : Fin 6) : chamberDirectionPoint C D ∈ ambientImaginaryDirectionSet D := fun i => imaginaryDirectionSign_mul_arrangementFormIm_pos D i

lemma segmentPoint_chamberRealPoint_mem_ambientChamberSet {C : Fin 12} {z : ℂ × ℂ} (hz : z ∈ ambientChamberSet C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    segmentPoint (chamberRealPoint C) z t ∈ ambientChamberSet C := by
  refine mem_ambientChamberSet_iff.2 fun i => ?_
  rcases mem_ambientChamberSet_iff.1 hz i with h | h
  · left; rw [arrangementFormRe_segmentPoint]; exact mul_add_mul_sub_pos_of_mul_pos _ _ _ _ (chamberSignVector_mul_arrangementFormRe_chamberRealPoint_pos C i) h ht.1 ht.2
  · rcases ht.1.eq_or_lt with h0 | h0
    · left; rw [arrangementFormRe_segmentPoint, ← h0, zero_mul, add_zero]; exact chamberSignVector_mul_arrangementFormRe_chamberRealPoint_pos C i
    · right; rw [arrangementFormIm_segmentPoint, arrangementFormIm_chamberRealPoint, zero_add, sub_zero]; exact mul_ne_zero (ne_of_gt h0) h

lemma segmentPoint_mem_ambientImaginaryDirectionSet {D : Fin 6} {z w : ℂ × ℂ} (hz : z ∈ ambientImaginaryDirectionSet D) (hw : w ∈ ambientImaginaryDirectionSet D) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : segmentPoint z w t ∈ ambientImaginaryDirectionSet D := fun i => by
  rw [arrangementFormIm_segmentPoint]; exact mul_add_mul_sub_pos_of_mul_pos _ _ _ _ (hz i) (hw i) ht.1 ht.2

lemma segmentPoint_chamberDirectionPoint_mem_ambientChamberSet (C : Fin 12) (D D' : Fin 6) {t : ℝ} :
    segmentPoint (chamberDirectionPoint C D) (chamberDirectionPoint C D') t ∈ ambientChamberSet C := by
  refine mem_ambientChamberSet_iff.2 fun i => Or.inl ?_
  rw [arrangementFormRe_segmentPoint]
  have e1 : arrangementFormRe i (chamberDirectionPoint C D) = arrangementFormRe i (chamberRealPoint C) := rfl
  have e2 : arrangementFormRe i (chamberDirectionPoint C D') = arrangementFormRe i (chamberRealPoint C) := rfl
  rw [e1, e2, sub_self, mul_zero, add_zero]; exact chamberSignVector_mul_arrangementFormRe_chamberRealPoint_pos C i

lemma segmentPoint_chamberDirectionPoint_mem_of_sign_eq (C C' : Fin 12) (D D' : Fin 6) (hrel : ∀ i, chamberSignVector C i ≠ chamberSignVector C' i → imaginaryDirectionSign D i = imaginaryDirectionSign D' i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : segmentPoint (chamberDirectionPoint C D) (chamberDirectionPoint C D') t ∈ ambientChamberSet C' := by
  refine mem_ambientChamberSet_iff.2 fun i => ?_
  by_cases hs : chamberSignVector C i = chamberSignVector C' i
  · left
    rw [arrangementFormRe_segmentPoint]
    have e1 : arrangementFormRe i (chamberDirectionPoint C D) = arrangementFormRe i (chamberRealPoint C) := rfl
    have e2 : arrangementFormRe i (chamberDirectionPoint C D') = arrangementFormRe i (chamberRealPoint C) := rfl
    rw [e1, e2, sub_self, mul_zero, add_zero, ← hs]; exact chamberSignVector_mul_arrangementFormRe_chamberRealPoint_pos C i
  · right
    have hd := hrel i hs
    rw [arrangementFormIm_segmentPoint]
    have e1 : arrangementFormIm i (chamberDirectionPoint C D) = arrangementFormIm i (directionImaginaryPoint D) := rfl
    have e2 : arrangementFormIm i (chamberDirectionPoint C D') = arrangementFormIm i (directionImaginaryPoint D') := rfl
    rw [e1, e2]
    intro h0
    have := mul_add_mul_sub_pos_of_mul_pos _ _ _ _ (imaginaryDirectionSign_mul_arrangementFormIm_pos D i) (hd ▸ imaginaryDirectionSign_mul_arrangementFormIm_pos D' i) ht.1 ht.2
    rw [h0, mul_zero] at this; exact lt_irrefl _ this

end ChamberHolonomy
end FourManifoldQuotient
