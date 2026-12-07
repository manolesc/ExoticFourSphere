import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
open Finset
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ModTwoPairCancellation

theorem sum_cast_zmod_two_eq_zero_of_involution (m : (Fin 4 → ℝ) → ℕ) (s : Finset (Fin 4 → ℝ)) (i : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hmem : ∀ y ∈ s, i y ∈ s) (hinv : ∀ y ∈ s, i (i y) = y) (hpar : ∀ y ∈ s, m (i y) % 2 = m y % 2)
    (hfix : ∀ y ∈ s, i y ≠ y) : (∑ y ∈ s, (m y : ZMod 2)) = 0 := by
  refine Finset.sum_involution (fun y _ => i y) ?_ ?_ (fun y hy => hmem y hy) (fun y hy => hinv y hy)
  · intro y hy
    have h : ((m (i y) : ℕ) : ZMod 2) = (m y : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 2).2 (hpar y hy)
    rw [h]
    exact CharTwo.add_self_eq_zero _
  · intro y hy _
    exact hfix y hy

end ModTwoPairCancellation
open ModTwoPairCancellation

theorem parity_count [Fact ExponentTypesAndPathsAdmissible] : SumOddOfInvolutionParity := by
  intro m F P Re hF hP hodd heven hpar hRe0 hRe
  obtain ⟨hY, hy00, hi00, -, -, -⟩ := (Fact.out : ExponentTypesAndPathsAdmissible)
  have hm0 : m baseType ≠ 0 := by
    rintro h
    rw [h] at hodd
    exact absurd hodd (by decide)
  have hy0P : baseType ∈ P := (hP _).2 ⟨(hF _).2 ⟨hy00, hm0⟩, hRe0⟩
  classical
  set Q := P.filter (fun y => Odd (m y)) with hQ
  have hQmem : ∀ y, y ∈ Q ↔ y ∈ positiveClassTypes ∧ Odd (m y) ∧ Re y := by
    intro y
    rw [hQ, Finset.mem_filter, hP, hF]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩
      exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨⟨h1, ?_⟩, h3⟩, h2⟩
      rintro h
      rw [h] at h2
      exact absurd h2 (by decide)
  have hy0Q : baseType ∈ Q := (hQmem _).2 ⟨hy00, hodd, hRe0⟩
  have hoddi : ∀ y ∈ positiveClassTypes, Odd (m y) → Odd (m (negLastTwoCoords y)) := by
    intro y hy h
    rw [Nat.odd_iff] at h ⊢
    rw [hpar y hy, h]
  have hs : (∑ y ∈ Q.erase baseType, (m y : ZMod 2)) = 0 := by
    refine sum_cast_zmod_two_eq_zero_of_involution m _ negLastTwoCoords ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hne, hyQ⟩ := Finset.mem_erase.1 hy
      obtain ⟨h1, h2, h3⟩ := (hQmem y).1 hyQ
      obtain ⟨-, h5, h6⟩ := hY y h1
      refine Finset.mem_erase.2 ⟨?_, (hQmem _).2 ⟨h5, hoddi y h1 h2, hRe y h1 h3⟩⟩
      intro h
      apply hne
      rw [← h6, h, hi00]
    · intro y hy
      obtain ⟨h1, -, -⟩ := (hQmem y).1 (Finset.mem_of_mem_erase hy)
      exact (hY y h1).2.2
    · intro y hy
      obtain ⟨h1, -, -⟩ := (hQmem y).1 (Finset.mem_of_mem_erase hy)
      exact hpar y h1
    · intro y hy h
      obtain ⟨hne, hyQ⟩ := Finset.mem_erase.1 hy
      obtain ⟨h1, h2, -⟩ := (hQmem y).1 hyQ
      exact (Nat.not_even_iff_odd.2 h2) (heven y h1 h hne)
  have hQs : (∑ y ∈ Q, (m y : ZMod 2)) = 1 := by
    rw [← Finset.add_sum_erase Q _ hy0Q, hs, add_zero]
    exact ZMod.natCast_eq_one_iff_odd.2 hodd
  have hEv : (∑ y ∈ P.filter (fun y => ¬ Odd (m y)), (m y : ZMod 2)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro y hy
    have h := (Finset.mem_filter.1 hy).2
    exact (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h)
  have hPs : ((∑ y ∈ P, m y : ℕ) : ZMod 2) = 1 := by
    rw [Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not P (fun y => Odd (m y)), hEv, add_zero]
    exact hQs
  exact ZMod.natCast_eq_one_iff_odd.1 hPs

instance instFactSumOddOfInvolutionParity [Fact ExponentTypesAndPathsAdmissible] : Fact SumOddOfInvolutionParity := ⟨parity_count⟩

end MonopoleEquations
