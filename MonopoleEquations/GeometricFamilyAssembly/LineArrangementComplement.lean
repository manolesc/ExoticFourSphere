import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import Mathlib
open scoped ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
def lineArrangementComplement : Set (ℂ × ℂ) := {u | u.1 ≠ 0 ∧ u.2 ≠ 1 ∧ u.1 * u.2 ≠ 1 ∧ (1 + u.1) * u.2 ≠ 1}
def LineArrangementComplementIsOpenConnected : Prop := IsOpen (complexPairToRealFourSpace '' lineArrangementComplement) ∧ IsPreconnected (complexPairToRealFourSpace '' lineArrangementComplement)

theorem isOpen_lineArrangementComplement : IsOpen lineArrangementComplement := by
  unfold lineArrangementComplement
  refine (isOpen_ne_fun continuous_fst continuous_const).inter ((isOpen_ne_fun continuous_snd continuous_const).inter
    ((isOpen_ne_fun (continuous_fst.mul continuous_snd) continuous_const).inter
      (isOpen_ne_fun ((continuous_const.add continuous_fst).mul continuous_snd) continuous_const)))

theorem isPreconnected_lineArrangementComplement : IsPreconnected lineArrangementComplement := by
  have rk : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have base : IsPreconnected ((fun x : ℂ => (x, (0 : ℂ))) '' ({0}ᶜ : Set ℂ)) :=
    ((Set.countable_singleton (0 : ℂ)).isConnected_compl_of_one_lt_rank rk).isPreconnected.image _
      (by fun_prop)
  apply isPreconnected_of_forall ((1 : ℂ), (0 : ℂ))
  rintro ⟨x, s⟩ ⟨hx, h1, h2, h3⟩
  have fin : ({1, x⁻¹, (1 + x)⁻¹} \ {0} : Set ℂ).Countable := (Set.toFinite _).countable
  have fib : IsPreconnected ((fun t : ℂ => (x, t)) '' ({1, x⁻¹, (1 + x)⁻¹} \ {0} : Set ℂ)ᶜ) :=
    (fin.isConnected_compl_of_one_lt_rank rk).isPreconnected.image _ (by fun_prop)
  have key : ∀ t : ℂ, t ∈ (({1, x⁻¹, (1 + x)⁻¹} \ {0} : Set ℂ)ᶜ) ↔ (x, t) ∈ lineArrangementComplement := by
    intro t
    simp only [mem_compl_iff, mem_sdiff, mem_insert_iff, mem_singleton_iff, lineArrangementComplement, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨hx, fun e => h ⟨Or.inl e, by rw [e]; exact one_ne_zero⟩, fun e => h ⟨Or.inr (Or.inl ?_), ?_⟩,
        fun e => h ⟨Or.inr (Or.inr ?_), ?_⟩⟩
      · exact eq_inv_of_mul_eq_one_right e
      · rintro rfl; simp at e
      · exact eq_inv_of_mul_eq_one_right e
      · rintro rfl; simp at e
    · rintro ⟨-, a1, a2, a3⟩ ⟨h | h | h, h0⟩
      · exact a1 h
      · exact a2 (by rw [h]; exact mul_inv_cancel₀ hx)
      · have : (1 + x) ≠ 0 := by rintro e; rw [e, inv_zero] at h; exact h0 h
        exact a3 (by rw [h]; exact mul_inv_cancel₀ this)
  refine ⟨(fun x : ℂ => (x, (0 : ℂ))) '' ({0}ᶜ : Set ℂ) ∪
      (fun t : ℂ => (x, t)) '' ({1, x⁻¹, (1 + x)⁻¹} \ {0} : Set ℂ)ᶜ, ?_, Or.inl ⟨1, by simp, rfl⟩,
    Or.inr ⟨s, (key s).mpr ⟨hx, h1, h2, h3⟩, rfl⟩, base.union (x, 0) ⟨x, hx, rfl⟩ ⟨0, by simp, rfl⟩ fib⟩
  rintro _ (⟨y, hy, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact ⟨hy, by simp, by simp, by simp⟩
  · exact (key t).mp ht

theorem lineArrangementComplement_isOpenConnected [Fact OrthogonalComplexStructureFacts] : LineArrangementComplementIsOpenConnected := by
  obtain ⟨L, hL, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [LineArrangementComplementIsOpenConnected, ← hL]
  exact ⟨L.toHomeomorph.isOpenMap _ isOpen_lineArrangementComplement, isPreconnected_lineArrangementComplement.image _ L.continuous.continuousOn⟩
end MonopoleEquations
