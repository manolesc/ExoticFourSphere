import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CriticalPointSecondDerivative
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Module QuadraticMap

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : E →L[ℝ] E →L[ℝ] ℝ)

def toBilinForm : LinearMap.BilinForm ℝ E :=
  (ContinuousLinearMap.coeLM ℝ).comp (A : E →ₗ[ℝ] (E →L[ℝ] ℝ))

@[simp] lemma toBilinForm_apply (v w : E) : toBilinForm A v w = A v w := rfl

def toQuadraticForm : QuadraticForm ℝ E := (toBilinForm A).toQuadraticMap

@[simp] lemma toQuadraticForm_apply (v : E) : toQuadraticForm A v = A v v := rfl

lemma associated_toQuadraticForm (hsymm : ∀ v w, A v w = A w v) :
    QuadraticMap.associated (toQuadraticForm A) = toBilinForm A :=
  QuadraticMap.associated_left_inverse _ (fun v w => hsymm v w)

lemma isNegDefOn_iff_posDef_restrict (W : Submodule ℝ E) :
    IsNegDefOn A W ↔ ((-toQuadraticForm A).restrict W).PosDef := by
  simp only [IsNegDefOn, QuadraticMap.PosDef, QuadraticMap.restrict_apply, QuadraticMap.neg_apply,
    toQuadraticForm_apply, neg_pos, Subtype.forall, ne_eq, Submodule.mk_eq_zero]

section

variable [FiniteDimensional ℝ E]

theorem negativeIndex_eq_sigNeg : negativeIndex A = sigNeg (toQuadraticForm A) := by
  unfold negativeIndex
  have h := sigNeg_isGreatest (toQuadraticForm A)
  have hset : {n | ∃ W : Submodule ℝ E, IsNegDefOn A W ∧ Module.finrank ℝ W = n} =
      {r | ∃ V : Submodule ℝ E, Module.finrank ℝ V = r ∧
        ((-toQuadraticForm A).restrict V).PosDef} := by
    ext n
    simp only [Set.mem_setOf_eq, isNegDefOn_iff_posDef_restrict, and_comm]
  rw [hset]
  exact h.csSup_eq

theorem negativeIndex_isGreatest :
    IsGreatest {n | ∃ W : Submodule ℝ E, IsNegDefOn A W ∧ Module.finrank ℝ W = n} (negativeIndex A) := by
  have h := sigNeg_isGreatest (toQuadraticForm A)
  rw [negativeIndex_eq_sigNeg]
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, hV'⟩ := h.1
    exact ⟨V, (isNegDefOn_iff_posDef_restrict A V).2 hV', hV⟩
  · rintro n ⟨W, hW, rfl⟩
    exact h.2 ⟨W, rfl, (isNegDefOn_iff_posDef_restrict A W).1 hW⟩

lemma exists_isNegDefOn_finrank_eq_negativeIndex :
    ∃ W : Submodule ℝ E, IsNegDefOn A W ∧ Module.finrank ℝ W = negativeIndex A :=
  (negativeIndex_isGreatest A).1

lemma finrank_le_negativeIndex_of_isNegDefOn {W : Submodule ℝ E} (hW : IsNegDefOn A W) :
    Module.finrank ℝ W ≤ negativeIndex A :=
  (negativeIndex_isGreatest A).2 ⟨W, hW, rfl⟩

lemma negativeIndex_le_finrank : negativeIndex A ≤ Module.finrank ℝ E := by
  obtain ⟨W, -, hW⟩ := exists_isNegDefOn_finrank_eq_negativeIndex A
  exact hW ▸ W.finrank_le

theorem negativeIndex_eq_iff {k : ℕ} : negativeIndex A = k ↔
    (∃ W : Submodule ℝ E, IsNegDefOn A W ∧ Module.finrank ℝ W = k) ∧
      ∀ W : Submodule ℝ E, IsNegDefOn A W → Module.finrank ℝ W ≤ k := by
  constructor
  · rintro rfl
    exact ⟨exists_isNegDefOn_finrank_eq_negativeIndex A, fun W hW => finrank_le_negativeIndex_of_isNegDefOn A hW⟩
  · rintro ⟨⟨W, hW, hWk⟩, h⟩
    obtain ⟨W', hW', hW'k⟩ := exists_isNegDefOn_finrank_eq_negativeIndex A
    exact le_antisymm (hW'k ▸ h W' hW') (hWk ▸ finrank_le_negativeIndex_of_isNegDefOn A hW)

variable {A}

omit [FiniteDimensional ℝ E] in
lemma IsNondegenerate.separatingLeft (hA : IsNondegenerate A) (hsymm : ∀ v w, A v w = A w v) :
    (QuadraticMap.associated (toQuadraticForm A)).SeparatingLeft := by
  rw [associated_toQuadraticForm A hsymm]
  exact hA

theorem IsNondegenerate.exists_equiv_sum_smul_sq (hA : IsNondegenerate A)
    (hsymm : ∀ v w, A v w = A w v) :
    ∃ (L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) (ε : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, ε i = -1 ∨ ε i = 1) ∧ (∀ v, A v v = ∑ i, ε i * (L v i) ^ 2) ∧
        (Finset.univ.filter (fun i => ε i = -1)).card = negativeIndex A := by
  obtain ⟨w, hw, hequiv⟩ :=
    (toQuadraticForm A).equivalent_one_neg_one_weighted_sum_squared (hA.separatingLeft hsymm)
  obtain ⟨e⟩ := id hequiv
  refine ⟨e.toLinearEquiv.toContinuousLinearEquiv, w, hw, fun v => ?_, ?_⟩
  · have := e.map_app v
    rw [toQuadraticForm_apply, weightedSumSquares_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_eq_mul, LinearEquiv.coe_toContinuousLinearEquiv', _root_.sq]; rfl
  · rw [negativeIndex_eq_sigNeg, QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv,
      ← Set.ncard_coe_finset, Finset.coe_filter]
    congr 1
    ext i
    simp only [Set.mem_setOf_eq, Finset.mem_univ, true_and]
    rcases hw i with h | h <;> rw [h] <;> norm_num

lemma exists_perm_apply_iff_lt_card {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, p (σ j) ↔ (j : ℕ) < (Finset.univ.filter p).card := by
  set k := (Finset.univ.filter p).card with hk
  have h1 : Fintype.card {i // p i} = k := Fintype.card_subtype p
  have h2 : Fintype.card {i // ¬ p i} = n - k := by
    rw [Fintype.card_subtype_compl, h1, Fintype.card_fin]
  have hkn : k ≤ n := by
    rw [← h1]; exact (Fintype.card_subtype_le p).trans_eq (Fintype.card_fin n)
  let τ : Fin n ≃ Fin n :=
    ((Equiv.sumCompl p).symm.trans (((Fintype.equivFinOfCardEq h1).sumCongr
      (Fintype.equivFinOfCardEq h2)).trans finSumFinEquiv)).trans (finCongr (by omega))
  have hτ : ∀ i, p i ↔ ((τ i : Fin n) : ℕ) < k := by
    intro i
    by_cases hi : p i
    · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply,
        Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      exact iff_of_true hi (Fin.is_lt _)
    · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCongr_apply,
        Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      exact iff_of_false hi (by omega)
  exact ⟨τ.symm, fun j => by rw [hτ, Equiv.apply_symm_apply]⟩

theorem IsNondegenerate.exists_equiv_sum_smul_sq_neg_first (hA : IsNondegenerate A)
    (hsymm : ∀ v w, A v w = A w v) :
    ∃ (L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) (ε : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, ε i = -1 ∨ ε i = 1) ∧ (∀ i, ε i = -1 ↔ (i : ℕ) < negativeIndex A) ∧
        ∀ v, A v v = ∑ i, ε i * (L v i) ^ 2 := by
  obtain ⟨L, ε, hε, hAv, hcard⟩ := hA.exists_equiv_sum_smul_sq hsymm
  obtain ⟨σ, hσ⟩ := exists_perm_apply_iff_lt_card (fun i => ε i = -1)
  rw [hcard] at hσ
  refine ⟨L.trans (LinearEquiv.funCongrLeft ℝ ℝ σ).toContinuousLinearEquiv, ε ∘ σ,
    fun i => hε (σ i), hσ, fun v => ?_⟩
  rw [hAv v, ← Equiv.sum_comp σ (fun i => ε i * (L v i) ^ 2)]
  rfl

theorem IsNondegenerate.exists_equiv_sum_ite_sq (hA : IsNondegenerate A)
    (hsymm : ∀ v w, A v w = A w v) :
    ∃ L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ),
      ∀ v, A v v = ∑ i : Fin (Module.finrank ℝ E),
        (if (i : ℕ) < negativeIndex A then -1 else 1 : ℝ) * (L v i) ^ 2 := by
  obtain ⟨L, ε, hε, hlt, hAv⟩ := hA.exists_equiv_sum_smul_sq_neg_first hsymm
  refine ⟨L, fun v => ?_⟩
  rw [hAv v]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  split_ifs with h
  · exact (hlt i).2 h
  · exact (hε i).resolve_left fun h' => h ((hlt i).1 h')

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
