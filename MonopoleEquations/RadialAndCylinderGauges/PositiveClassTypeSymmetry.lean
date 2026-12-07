import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.AdmissibleExponentParity
noncomputable section
namespace MonopoleEquations
namespace AdmissiblePathConstruction
open PlanarFieldEquations

lemma negLastTwoCoords_apply (y : Fin 4 → ℝ) : negLastTwoCoords y 0 = y 0 ∧ negLastTwoCoords y 1 = y 1 ∧ negLastTwoCoords y 2 = -y 2 ∧ negLastTwoCoords y 3 = -y 3 := by
  simp [negLastTwoCoords]

lemma negLastTwoCoords_mem_positiveClassTypes {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) : negLastTwoCoords y ∈ positiveClassTypes := by
  obtain ⟨i0, i1, i2, i3⟩ := negLastTwoCoords_apply y
  obtain ⟨h | h, h1⟩ := hy
  · obtain ⟨h0, k, l, hk, hl⟩ := h
    refine ⟨Or.inl ⟨by rw [i0]; exact h0, -k, -l, ?_, ?_⟩, by rw [i1]; exact h1⟩
    · rw [i2, hk]; push_cast; ring
    · rw [i3, hl]; push_cast; ring
  · obtain ⟨h0, k, l, hk, hl⟩ := h
    refine ⟨Or.inr ⟨by rw [i0]; exact h0, -k - 1, -l - 1, ?_, ?_⟩, by rw [i1]; exact h1⟩
    · rw [i2, hk]; push_cast; ring
    · rw [i3, hl]; push_cast; ring

lemma negLastTwoCoords_negLastTwoCoords (y : Fin 4 → ℝ) : negLastTwoCoords (negLastTwoCoords y) = y := by
  funext i; fin_cases i <;> simp [negLastTwoCoords]

lemma baseType_mem_positiveClassTypes : baseType ∈ positiveClassTypes :=
  ⟨Or.inl ⟨Or.inl (by simp [baseType]), 0, 0, by simp [baseType], by simp [baseType]⟩, Or.inl (by simp [baseType])⟩

lemma negLastTwoCoords_baseType : negLastTwoCoords baseType = baseType := by
  funext i; fin_cases i <;> simp [negLastTwoCoords, baseType]

lemma mem_image_div_six_Icc_of_abs_le (C x : ℝ) (m : ℤ) (hx : x = m / 6) (hm : |x| ≤ C + 1 / 2) :
    x ∈ (fun m : ℤ => (m : ℝ) / 6) '' Set.Icc (-(⌈6 * C⌉ + 3)) (⌈6 * C⌉ + 3) := by
  have hc := Int.le_ceil (6 * C)
  rw [abs_le, hx] at hm
  refine ⟨m, ⟨?_, ?_⟩, hx.symm⟩
  · have : ((-(⌈6 * C⌉ + 3) : ℤ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  · have : (m : ℝ) ≤ ((⌈6 * C⌉ + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

lemma finite_positiveClassTypes_of_abs_le (C : ℝ) : {y ∈ positiveClassTypes | |y 2| ≤ C ∧ |y 3| ≤ C}.Finite := by
  have hT : ((fun m : ℤ => (m : ℝ) / 6) '' Set.Icc (-(⌈6 * C⌉ + 3)) (⌈6 * C⌉ + 3)).Finite :=
    (Set.finite_Icc _ _).image _
  refine (Set.Finite.pi (t := fun _ : Fin 4 => _) (fun _ => hT)).subset ?_
  rintro y ⟨hy, h2, h3⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans h2
  have hab : ∀ x : ℝ, (x = 1 / 6 ∨ x = -1 / 6 ∨ x = 1 / 2 ∨ x = -1 / 2) → ∃ m : ℤ, x = m / 6 ∧ |x| ≤ C + 1 / 2 := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num, by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨-1, by norm_num, by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨3, by norm_num, by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨-3, by norm_num, by rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨-, h0, h1⟩ := parity_and_values_of_mem_positiveClassTypes hy
  have h1' : y 1 = 1 / 6 ∨ y 1 = -1 / 6 ∨ y 1 = 1 / 2 ∨ y 1 = -1 / 2 := by
    rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  have e23 : (∃ m : ℤ, y 2 = m / 6) ∧ ∃ m : ℤ, y 3 = m / 6 := by
    obtain ⟨h | h, -⟩ := hy
    · obtain ⟨-, k, l, hk, hl⟩ := h
      exact ⟨⟨4 * k, by rw [hk]; push_cast; ring⟩, ⟨4 * l, by rw [hl]; push_cast; ring⟩⟩
    · obtain ⟨-, k, l, hk, hl⟩ := h
      exact ⟨⟨2 + 4 * k, by rw [hk]; push_cast; ring⟩, ⟨2 + 4 * l, by rw [hl]; push_cast; ring⟩⟩
  rw [Set.mem_univ_pi]
  intro i
  fin_cases i
  · obtain ⟨m, hm, ha⟩ := hab _ h0
    exact mem_image_div_six_Icc_of_abs_le C _ m hm ha
  · obtain ⟨m, hm, ha⟩ := hab _ h1'
    exact mem_image_div_six_Icc_of_abs_le C _ m hm ha
  · obtain ⟨m, hm⟩ := e23.1
    exact mem_image_div_six_Icc_of_abs_le C (y 2) m hm (by linarith)
  · obtain ⟨m, hm⟩ := e23.2
    exact mem_image_div_six_Icc_of_abs_le C (y 3) m hm (by linarith)

end AdmissiblePathConstruction
end MonopoleEquations
