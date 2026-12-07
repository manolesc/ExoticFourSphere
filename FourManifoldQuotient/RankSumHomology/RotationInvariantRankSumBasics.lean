import FourManifoldQuotient.RankSumHomology.AlternatingRankSumStatements

open scoped Manifold ContDiff Topology ContinuousMap
open Set Metric Function

namespace FourManifoldQuotient
namespace RotationInvariantAlternatingRankSum

theorem hasFiniteHomology_of_hasAlternatingRankSum {Y : Type} [TopologicalSpace Y] {c : ℤ} (h : HasAlternatingRankSum Y c) : HasFiniteHomology Y :=
  let ⟨d, hd, _⟩ := h; ⟨d, hd⟩

theorem hasAlternatingRankSum_of_homeomorph [Fact AlternatingRankSumBasicProperties] {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {c : ℤ} (h : HasAlternatingRankSum A c) : HasAlternatingRankSum B c :=
  (Fact.out : AlternatingRankSumBasicProperties).2.2.2.1 A B c e.toHomotopyEquiv h

theorem hasFiniteHomology_of_homeomorph [Fact AlternatingRankSumBasicProperties] {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (h : HasFiniteHomology A) : HasFiniteHomology B := by
  obtain ⟨c, hc⟩ := (Fact.out : AlternatingRankSumBasicProperties).1 A h
  exact hasFiniteHomology_of_hasAlternatingRankSum (hasAlternatingRankSum_of_homeomorph e hc)

theorem hasAlternatingRankSum_congr_set {X : Type} [TopologicalSpace X] {s t : Set X} (h : s = t) {c : ℤ}
    (hc : HasAlternatingRankSum ↥s c) : HasAlternatingRankSum ↥t c := by subst h; exact hc

theorem hasFiniteHomology_congr_set {X : Type} [TopologicalSpace X] {s t : Set X} (h : s = t)
    (hc : HasFiniteHomology ↥s) : HasFiniteHomology ↥t := by subst h; exact hc

theorem hasAlternatingRankSum_zero_of_eq_empty [Fact AlternatingRankSumBasicProperties] {X : Type} [TopologicalSpace X] {s : Set X} (hs : s = ∅) :
    HasAlternatingRankSum ↥s 0 := by
  subst hs; exact (Fact.out : AlternatingRankSumBasicProperties).2.2.2.2.2 _

theorem hasAlternatingRankSum_biUnion_zero [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] {X : Type} [TopologicalSpace X] {ι : Type}
    (A : ι → Set X) (hA : ∀ i, IsOpen (A i)) (hd : Pairwise (Disjoint on A))
    (h0 : ∀ i, HasFiniteHomology ↥(A i) → HasAlternatingRankSum ↥(A i) 0) (s : Finset ι) :
    (HasFiniteHomology ↥(⋃ i ∈ s, A i) ∨ ∀ i, HasFiniteHomology ↥(A i)) → HasAlternatingRankSum ↥(⋃ i ∈ s, A i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; exact hasAlternatingRankSum_zero_of_eq_empty (by simp)
  | insert j s hj ih =>
    intro hf
    rw [Finset.set_biUnion_insert] at hf ⊢
    have hB : IsOpen (⋃ i ∈ s, A i) := isOpen_biUnion fun i _ => hA i
    have hI : A j ∩ ⋃ i ∈ s, A i = ∅ := by
      rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (show j ≠ i from fun h => hj (h ▸ hi))
    have mv := (Fact.out : AlternatingRankSumOpenUnionFormula) X (A j) (⋃ i ∈ s, A i) (hA j) hB
    have key : HasFiniteHomology ↥(A j) ∧ HasAlternatingRankSum ↥(⋃ i ∈ s, A i) 0 := by
      rcases hf with hf | hf
      · obtain ⟨h1, h2⟩ := mv.2.1 hf (hasFiniteHomology_of_hasAlternatingRankSum (hasAlternatingRankSum_zero_of_eq_empty hI))
        exact ⟨h1, ih (Or.inl h2)⟩
      · exact ⟨hf j, ih (Or.inr hf)⟩
    have := mv.1 0 0 0 (h0 j key.1) key.2 (hasAlternatingRankSum_zero_of_eq_empty hI)
    simpa using this

theorem hasAlternatingRankSum_iUnion_zero [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] {X : Type} [TopologicalSpace X] {ι : Type}
    [Finite ι] (A : ι → Set X) (hA : ∀ i, IsOpen (A i)) (hd : Pairwise (Disjoint on A))
    (h0 : ∀ i, HasFiniteHomology ↥(A i) → HasAlternatingRankSum ↥(A i) 0) :
    (HasFiniteHomology ↥(⋃ i, A i) ∨ ∀ i, HasFiniteHomology ↥(A i)) → HasAlternatingRankSum ↥(⋃ i, A i) 0 := by
  have := Fintype.ofFinite ι
  have h := hasAlternatingRankSum_biUnion_zero A hA hd h0 Finset.univ
  rw [show (⋃ i ∈ (Finset.univ : Finset ι), A i) = ⋃ i, A i by simp] at h
  exact h

def firstCoordPosReal (S : Set ComplexTwoSpace) : Set ComplexTwoSpace := {p | p ∈ S ∧ p.1 = ((‖p.1‖ : ℝ) : ℂ)}

noncomputable def phase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ((‖z‖ : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

theorem coe_phase (z : ℂ) (hz : z ≠ 0) : (phase z hz : ℂ) = z / ((‖z‖ : ℝ) : ℂ) := rfl

theorem mk_norm_fst_mem_firstCoordPosReal {S : Set ComplexTwoSpace} (hS : IsRotationInvariant S) (q : ↥S) :
    (((‖q.1.1‖ : ℝ) : ℂ), q.1.2) ∈ firstCoordPosReal S := by
  have h0 := (hS q.1 q.2).1
  refine ⟨?_, ?_⟩
  · have := (hS q.1 q.2).2 (phase q.1.1 h0)⁻¹
    convert this using 2
    rw [Circle.coe_inv, coe_phase]
    have : ((‖q.1.1‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
    field_simp
  · simp

end RotationInvariantAlternatingRankSum
end FourManifoldQuotient
