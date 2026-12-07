import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps
import FourManifoldQuotient.CellHolonomy.HolonomyBasic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic

open Set unitInterval Metric

namespace FourManifoldQuotient
namespace GenericLocusHolonomy

noncomputable def coordChangeInv (p : ComplexTwoSpace) : ℂ × ℂ := (p.1, 1 + p.1 - 2 / p.2)

theorem mem_arrangementComplement_iff (p : ℂ × ℂ) : p ∈ arrangementComplement ↔ p.1 ≠ 0 ∧ p.2 + 1 + p.1 ≠ 0 ∧ p.2 + 1 - p.1 ≠ 0 ∧
    p.2 - 1 + p.1 ≠ 0 ∧ p.2 - 1 - p.1 ≠ 0 := by
  constructor
  · intro h
    exact ⟨by simpa [arrangementForm] using h 0, by simpa [arrangementForm] using h 1, by simpa [arrangementForm] using h 2,
      by simpa [arrangementForm] using h 3, by simpa [arrangementForm] using h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i <;> simpa [arrangementForm]

theorem coordChange_mem_genericLocus {p : ℂ × ℂ} (hp : p ∈ arrangementComplement) : coordChange p ∈ genericLocus := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := (mem_arrangementComplement_iff p).1 hp
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro h
    simp only [coordChange] at h
    rw [div_eq_iff h4] at h
    exact h2 (by linear_combination -h)
  · intro h
    simp only [coordChange] at h
    rw [mul_div_assoc', div_eq_iff h4] at h
    exact h3 (by linear_combination -h)
  · intro h
    simp only [coordChange] at h
    rw [mul_div_assoc', div_eq_iff h4] at h
    exact h1 (by linear_combination -h)

theorem coordChange_snd_ne_zero {p : ℂ × ℂ} (hp : p ∈ arrangementComplement) : (coordChange p).2 ≠ 0 := by
  obtain ⟨-, -, -, -, h4⟩ := (mem_arrangementComplement_iff p).1 hp
  simp [coordChange, h4]

theorem coordChangeInv_mem_arrangementComplement {p : ComplexTwoSpace} (hp : p ∈ genericLocus) (hs : p.2 ≠ 0) : coordChangeInv p ∈ arrangementComplement := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  rw [mem_arrangementComplement_iff]
  simp only [coordChangeInv]
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · intro h; apply h3; field_simp at h; linear_combination h / 2
  · intro h; apply h1; field_simp at h; linear_combination h / 2
  · intro h; apply h2; field_simp at h; linear_combination h / 2
  · intro h; field_simp at h
    have e : (1 + p.1) * p.2 - 2 - p.2 - p.1 * p.2 = -2 := by ring
    rw [e] at h; norm_num at h

theorem coordChange_coordChangeInv {p : ComplexTwoSpace} (hs : p.2 ≠ 0) : coordChange (coordChangeInv p) = p := by
  simp only [coordChange, coordChangeInv]
  ext
  · rfl
  · simp only
    have : 1 + p.1 - 2 / p.2 - 1 - p.1 = -2 / p.2 := by ring
    rw [this]; field_simp

theorem coordChangeInv_coordChange {p : ℂ × ℂ} (hp : p ∈ arrangementComplement) : coordChangeInv (coordChange p) = p := by
  obtain ⟨-, -, -, -, h4⟩ := (mem_arrangementComplement_iff p).1 hp
  simp only [coordChange, coordChangeInv]
  ext
  · rfl
  · simp only
    field_simp
    ring

theorem continuous_coordChange_restrict : Continuous fun p : ↥arrangementComplement => coordChange p.1 := by
  unfold coordChange
  refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
  refine continuous_const.div (by fun_prop) fun p => ?_
  exact ((mem_arrangementComplement_iff p.1).1 p.2).2.2.2.2

noncomputable def coordChangeMap : C(↥arrangementComplement, ↥genericLocus) :=
  ⟨fun p => ⟨coordChange p.1, coordChange_mem_genericLocus p.2⟩, continuous_coordChange_restrict.subtype_mk _⟩

@[simp] theorem coordChangeMap_apply (p : ↥arrangementComplement) : (coordChangeMap p).1 = coordChange p.1 := rfl

theorem eq_coordChangeMap_of_apply_eq (f : C(↥arrangementComplement, ↥genericLocus)) (hf : ∀ p, (f p).1 = coordChange p.1) : f = coordChangeMap := by
  ext p : 1
  exact Subtype.ext (hf p)

theorem one_lt_rank_real_complex : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]; norm_num

theorem isPathConnected_genericLocus : IsPathConnected genericLocus := by
  have h10 : ((1 : ℂ), (0 : ℂ)) ∈ genericLocus := by simp [genericLocus]
  refine ⟨(1, 0), h10, fun {y} hy => ?_⟩
  obtain ⟨hx, h1, h2, h3⟩ := hy
  have hH : IsPathConnected ((fun z : ℂ => (z, (0 : ℂ))) '' {0}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank one_lt_rank_real_complex 0).image (by fun_prop)
  have hHM : (fun z : ℂ => (z, (0 : ℂ))) '' {0}ᶜ ⊆ genericLocus := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [genericLocus] using hz
  have hVc : ({z : ℂ | z = 1 ∨ y.1 * z = 1 ∨ (1 + y.1) * z = 1}).Countable := by
    refine ((Set.toFinite ({1, y.1⁻¹, (1 + y.1)⁻¹} : Set ℂ)).countable).mono ?_
    rintro z (h | h | h)
    · simp [h]
    · simp [eq_inv_of_mul_eq_one_right h]
    · simp [eq_inv_of_mul_eq_one_right h]
  have hV : IsPathConnected ((fun s : ℂ => (y.1, s)) '' {z : ℂ | z = 1 ∨ y.1 * z = 1 ∨ (1 + y.1) * z = 1}ᶜ) :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank one_lt_rank_real_complex hVc).image (by fun_prop)
  have hsub : (fun s : ℂ => (y.1, s)) '' {z : ℂ | z = 1 ∨ y.1 * z = 1 ∨ (1 + y.1) * z = 1}ᶜ ⊆ genericLocus := by
    rintro _ ⟨s, hs, rfl⟩
    simp only [mem_compl_iff, mem_setOf_eq, not_or] at hs
    exact ⟨hx, hs.1, hs.2.1, hs.2.2⟩
  have j1 : JoinedIn genericLocus ((1 : ℂ), (0 : ℂ)) (y.1, 0) :=
    (hH.joinedIn _ ⟨1, by simp, rfl⟩ _ ⟨y.1, hx, rfl⟩).mono hHM
  have hy0 : (0 : ℂ) ∈ {z : ℂ | z = 1 ∨ y.1 * z = 1 ∨ (1 + y.1) * z = 1}ᶜ := by simp
  have hys : y.2 ∈ {z : ℂ | z = 1 ∨ y.1 * z = 1 ∨ (1 + y.1) * z = 1}ᶜ := by
    simp only [mem_compl_iff, mem_setOf_eq, not_or]; exact ⟨h1, h2, h3⟩
  have j2 : JoinedIn genericLocus (y.1, (0 : ℂ)) y :=
    (hV.joinedIn _ ⟨0, hy0, rfl⟩ _ ⟨y.2, hys, rfl⟩).mono hsub
  exact j1.trans j2

instance instPathConnectedSpaceGenericLocus : PathConnectedSpace ↥genericLocus :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_genericLocus

end GenericLocusHolonomy
end FourManifoldQuotient
