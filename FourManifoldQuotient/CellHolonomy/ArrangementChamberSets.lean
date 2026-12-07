import FourManifoldQuotient.CellHolonomy.ChamberDirections
import Mathlib

open Set Complex Filter Topology

namespace FourManifoldQuotient
namespace ChamberHolonomy

def realAffineForm (i : Fin 5) (x y : ℝ) : ℝ := ![x, y + 1 + x, y + 1 - x, y - 1 + x, y - 1 - x] i

def realLinearPart (i : Fin 5) (x y : ℝ) : ℝ := ![x, y + x, y - x, y + x, y - x] i

def arrangementFormRe (i : Fin 5) (z : ℂ × ℂ) : ℝ := realAffineForm i z.1.re z.2.re

def arrangementFormIm (i : Fin 5) (z : ℂ × ℂ) : ℝ := realLinearPart i z.1.im z.2.im

lemma arrangementForm_re (i : Fin 5) (z : ℂ × ℂ) : (arrangementForm i z).re = arrangementFormRe i z := by
  fin_cases i <;> simp [arrangementForm, arrangementFormRe, realAffineForm]

lemma arrangementForm_im (i : Fin 5) (z : ℂ × ℂ) : (arrangementForm i z).im = arrangementFormIm i z := by
  fin_cases i <;> simp [arrangementForm, arrangementFormIm, realLinearPart]

lemma chamberSignVector_eq_one_or_neg_one (C : Fin 12) (i : Fin 5) : chamberSignVector C i = 1 ∨ chamberSignVector C i = -1 := by
  revert C i; decide

lemma intCast_mul_mem_slitPlane_iff (s : ℤ) (hs : s = 1 ∨ s = -1) (w : ℂ) :
    (s : ℂ) * w ∈ slitPlane ↔ 0 < (s : ℝ) * w.re ∨ w.im ≠ 0 := by
  rw [mem_slitPlane_iff]; rcases hs with rfl | rfl <;> simp

def ambientChamberSet (C : Fin 12) : Set (ℂ × ℂ) := {z | ∀ i, (chamberSignVector C i : ℂ) * arrangementForm i z ∈ slitPlane}

def ambientImaginaryDirectionSet (D : Fin 6) : Set (ℂ × ℂ) := {z | ∀ i, 0 < (imaginaryDirectionSign D i : ℝ) * arrangementFormIm i z}

lemma mem_ambientChamberSet_iff {C : Fin 12} {z : ℂ × ℂ} :
    z ∈ ambientChamberSet C ↔ ∀ i, 0 < (chamberSignVector C i : ℝ) * arrangementFormRe i z ∨ arrangementFormIm i z ≠ 0 := by
  simp only [ambientChamberSet, mem_ofPred_eq, intCast_mul_mem_slitPlane_iff _ (chamberSignVector_eq_one_or_neg_one C _), arrangementForm_re, arrangementForm_im]

lemma mem_imaginaryDirectionTube_iff {D : Fin 6} {p : ↥arrangementComplement} : p ∈ imaginaryDirectionTube D ↔ p.1 ∈ ambientImaginaryDirectionSet D := by
  simp only [imaginaryDirectionTube, ambientImaginaryDirectionSet, mem_ofPred_eq, arrangementForm_im]

lemma mem_arrangementComplement_iff {z : ℂ × ℂ} : z ∈ arrangementComplement ↔ ∀ i, arrangementFormRe i z ≠ 0 ∨ arrangementFormIm i z ≠ 0 := by
  simp only [arrangementComplement, mem_ofPred_eq, ← arrangementForm_re, ← arrangementForm_im]
  refine forall_congr' fun i => ?_
  rw [Ne, Complex.ext_iff]; simp only [zero_re, zero_im]; tauto

lemma ambientChamberSet_subset_arrangementComplement {C : Fin 12} : ambientChamberSet C ⊆ arrangementComplement := by
  intro z hz i h0
  have := hz i
  rw [h0, mul_zero] at this
  exact zero_notMem_slitPlane this

lemma ambientImaginaryDirectionSet_subset_ambientChamberSet {D : Fin 6} {C : Fin 12} : ambientImaginaryDirectionSet D ⊆ ambientChamberSet C := by
  intro z hz
  rw [mem_ambientChamberSet_iff]
  intro i; right; intro h0
  have := hz i; rw [h0, mul_zero] at this; exact lt_irrefl _ this

lemma ambientImaginaryDirectionSet_subset_arrangementComplement {D : Fin 6} : ambientImaginaryDirectionSet D ⊆ arrangementComplement := fun _ h => ambientChamberSet_subset_arrangementComplement (ambientImaginaryDirectionSet_subset_ambientChamberSet (C := 0) h)

lemma isOpen_ambientChamberSet (C : Fin 12) : IsOpen (ambientChamberSet C) := by
  have hc : ∀ i, Continuous fun z : ℂ × ℂ => (chamberSignVector C i : ℂ) * arrangementForm i z := by
    intro i; fin_cases i <;> simp only [arrangementForm] <;> fun_prop
  simp only [ambientChamberSet, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_slitPlane.preimage (hc i)

lemma isOpen_chamberSlitSet (C : Fin 12) : IsOpen (chamberSlitSet C) := (isOpen_ambientChamberSet C).preimage continuous_subtype_val

noncomputable def segmentPoint (z w : ℂ × ℂ) (t : ℝ) : ℂ × ℂ := z + t • (w - z)

lemma arrangementFormRe_segmentPoint (i : Fin 5) (z w : ℂ × ℂ) (t : ℝ) : arrangementFormRe i (segmentPoint z w t) = arrangementFormRe i z + t * (arrangementFormRe i w - arrangementFormRe i z) := by
  fin_cases i <;> simp [arrangementFormRe, realAffineForm, segmentPoint] <;> ring

lemma arrangementFormIm_segmentPoint (i : Fin 5) (z w : ℂ × ℂ) (t : ℝ) : arrangementFormIm i (segmentPoint z w t) = arrangementFormIm i z + t * (arrangementFormIm i w - arrangementFormIm i z) := by
  fin_cases i <;> simp [arrangementFormIm, realLinearPart, segmentPoint] <;> ring

lemma exists_chamberSignVector_mul_realAffineForm_pos (x y : ℝ) (h : ∀ i, realAffineForm i x y ≠ 0) : ∃ C, ∀ i, 0 < (chamberSignVector C i : ℝ) * realAffineForm i x y := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [realAffineForm, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h2 with h2 | h2 <;> rcases lt_or_gt_of_ne h3 with h3 | h3 <;>
    rcases lt_or_gt_of_ne h4 with h4 | h4
  · exact ⟨11, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨10, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exact ⟨9, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨8, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exact ⟨7, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exfalso; linarith
  · exact ⟨6, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exact ⟨5, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨4, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exfalso; linarith
  · exact ⟨3, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exfalso; linarith
  · exact ⟨2, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exfalso; linarith
  · exact ⟨1, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩
  · exact ⟨0, fun i => by fin_cases i <;> simp [chamberSignVector, realAffineForm] <;> linarith⟩

lemma exists_imaginaryDirectionSign_mul_realLinearPart_pos (x y : ℝ) (h : ∀ i, realLinearPart i x y ≠ 0) : ∃ D, ∀ i, 0 < (imaginaryDirectionSign D i : ℝ) * realLinearPart i x y := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [realLinearPart, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h2 with h2 | h2
  · exact ⟨4, fun i => by fin_cases i <;> simp [imaginaryDirectionSign, realLinearPart] <;> linarith⟩
  · exact ⟨3, fun i => by fin_cases i <;> simp [imaginaryDirectionSign, realLinearPart] <;> linarith⟩
  · exfalso; linarith
  · exact ⟨2, fun i => by fin_cases i <;> simp [imaginaryDirectionSign, realLinearPart] <;> linarith⟩
  · exact ⟨5, fun i => by fin_cases i <;> simp [imaginaryDirectionSign, realLinearPart] <;> linarith⟩
  · exfalso; linarith
  · exact ⟨0, fun i => by fin_cases i <;> simp [imaginaryDirectionSign, realLinearPart] <;> linarith⟩
  · exact ⟨1, fun i => by fin_cases i <;> simp [imaginaryDirectionSign, realLinearPart] <;> linarith⟩

end ChamberHolonomy
end FourManifoldQuotient
