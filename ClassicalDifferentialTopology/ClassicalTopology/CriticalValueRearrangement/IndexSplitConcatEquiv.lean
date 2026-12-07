import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.LinearizedNormalFormFlow

open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {lam k d : ℕ}

lemma IndexSplit.lt_of_lt_left (h : lam + 1 + k = d) {i : ℕ} (hi : i < lam) : i < d := by omega
lemma IndexSplit.middle_lt (h : lam + 1 + k = d) : lam < d := by omega
lemma IndexSplit.add_lt_of_lt_right (h : lam + 1 + k = d) {j : ℕ} (hj : j < k) : lam + 1 + j < d := by omega
lemma IndexSplit.sub_lt_right_of_not_lt_of_ne (h : lam + 1 + k = d) {i : ℕ} (hi : i < d) (h1 : ¬ i < lam) (h2 : i ≠ lam) :
    i - (lam + 1) < k := by omega

def tripleConcat (h : lam + 1 + k = d) (x : (Fin lam → ℝ) × ℝ × (Fin k → ℝ)) : Fin d → ℝ := fun i =>
  if h1 : (i : ℕ) < lam then x.1 ⟨i, h1⟩
  else if h2 : (i : ℕ) = lam then x.2.1
  else x.2.2 ⟨i - (lam + 1), IndexSplit.sub_lt_right_of_not_lt_of_ne h i.2 h1 h2⟩

def tripleConcatInv (h : lam + 1 + k = d) (v : Fin d → ℝ) : (Fin lam → ℝ) × ℝ × (Fin k → ℝ) :=
  (fun j => v ⟨j, IndexSplit.lt_of_lt_left h j.2⟩, v ⟨lam, IndexSplit.middle_lt h⟩, fun j => v ⟨lam + 1 + j, IndexSplit.add_lt_of_lt_right h j.2⟩)

lemma tripleConcat_apply_of_lt (h : lam + 1 + k = d) (x : (Fin lam → ℝ) × ℝ × (Fin k → ℝ)) {i : Fin d} (hi : (i : ℕ) < lam) :
    tripleConcat h x i = x.1 ⟨i, hi⟩ := by simp [tripleConcat, hi]

lemma tripleConcat_apply_of_eq (h : lam + 1 + k = d) (x : (Fin lam → ℝ) × ℝ × (Fin k → ℝ)) {i : Fin d} (hi : (i : ℕ) = lam) :
    tripleConcat h x i = x.2.1 := by simp [tripleConcat, hi]

lemma tripleConcat_apply_of_gt (h : lam + 1 + k = d) (x : (Fin lam → ℝ) × ℝ × (Fin k → ℝ)) {i : Fin d} (hi : lam < (i : ℕ)) :
    tripleConcat h x i = x.2.2 ⟨i - (lam + 1), by have := i.2; omega⟩ := by
  have h1 : ¬ (i : ℕ) < lam := by omega
  have h2 : (i : ℕ) ≠ lam := by omega
  simp [tripleConcat, h1, h2]

lemma tripleConcatInv_tripleConcat (h : lam + 1 + k = d) (x : (Fin lam → ℝ) × ℝ × (Fin k → ℝ)) : tripleConcatInv h (tripleConcat h x) = x := by
  obtain ⟨y, u, z⟩ := x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j; simp [tripleConcatInv, tripleConcat_apply_of_lt h _ (show ((⟨j, IndexSplit.lt_of_lt_left h j.2⟩ : Fin d) : ℕ) < lam from j.2)]
  · simp [tripleConcatInv, tripleConcat_apply_of_eq h]
  · ext j
    simp only [tripleConcatInv]
    rw [tripleConcat_apply_of_gt h _ (show lam < ((⟨lam + 1 + j, IndexSplit.add_lt_of_lt_right h j.2⟩ : Fin d) : ℕ) by simp; omega)]
    exact congrArg z (Fin.ext (by simp))

lemma tripleConcat_tripleConcatInv (h : lam + 1 + k = d) (v : Fin d → ℝ) : tripleConcat h (tripleConcatInv h v) = v := by
  ext i
  by_cases h1 : (i : ℕ) < lam
  · rw [tripleConcat_apply_of_lt h _ h1]; rfl
  by_cases h2 : (i : ℕ) = lam
  · rw [tripleConcat_apply_of_eq h _ h2]; simp only [tripleConcatInv]; congr 1; ext; exact h2.symm
  · rw [tripleConcat_apply_of_gt h _ (by omega)]; simp only [tripleConcatInv]; congr 1; ext; simp; omega

def tripleConcatEquiv (h : lam + 1 + k = d) : ((Fin lam → ℝ) × ℝ × (Fin k → ℝ)) ≃L[ℝ] (Fin d → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := tripleConcat h
    invFun := tripleConcatInv h
    map_add' := fun x x' => by
      ext i
      by_cases h1 : (i : ℕ) < lam
      · simp [tripleConcat, h1]
      by_cases h2 : (i : ℕ) = lam
      · simp [tripleConcat, h2]
      · simp [tripleConcat, h1, h2]
    map_smul' := fun c x => by
      ext i
      by_cases h1 : (i : ℕ) < lam
      · simp [tripleConcat, h1]
      by_cases h2 : (i : ℕ) = lam
      · simp [tripleConcat, h2]
      · simp [tripleConcat, h1, h2]
    left_inv := tripleConcatInv_tripleConcat h
    right_inv := tripleConcat_tripleConcatInv h }

lemma tripleConcatEquiv_apply (h : lam + 1 + k = d) (x : (Fin lam → ℝ) × ℝ × (Fin k → ℝ)) : tripleConcatEquiv h x = tripleConcat h x := rfl

lemma tripleConcatEquiv_symm_apply (h : lam + 1 + k = d) (v : Fin d → ℝ) : (tripleConcatEquiv h).symm v = tripleConcatInv h v := rfl

lemma tripleConcatEquiv_apply_of_lt (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) {i : Fin d} (hi : (i : ℕ) < lam) :
    tripleConcatEquiv h (y, u, z) i = y ⟨i, hi⟩ := tripleConcat_apply_of_lt h _ hi

lemma tripleConcatEquiv_apply_of_eq (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) {i : Fin d} (hi : (i : ℕ) = lam) :
    tripleConcatEquiv h (y, u, z) i = u := tripleConcat_apply_of_eq h _ hi

lemma tripleConcatEquiv_apply_middle (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    tripleConcatEquiv h (y, u, z) ⟨lam, IndexSplit.middle_lt h⟩ = u := tripleConcat_apply_of_eq h _ rfl

lemma tripleConcatEquiv_apply_of_gt (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) {i : Fin d} (hi : lam < (i : ℕ)) :
    tripleConcatEquiv h (y, u, z) i = z ⟨i - (lam + 1), by have := i.2; omega⟩ := tripleConcat_apply_of_gt h _ hi

lemma tripleConcatEquiv_symm_apply_fst (h : lam + 1 + k = d) (v : Fin d → ℝ) (j : Fin lam) : ((tripleConcatEquiv h).symm v).1 j = v ⟨j, IndexSplit.lt_of_lt_left h j.2⟩ := rfl
lemma tripleConcatEquiv_symm_apply_snd_fst (h : lam + 1 + k = d) (v : Fin d → ℝ) : ((tripleConcatEquiv h).symm v).2.1 = v ⟨lam, IndexSplit.middle_lt h⟩ := rfl
lemma tripleConcatEquiv_symm_apply_snd_snd (h : lam + 1 + k = d) (v : Fin d → ℝ) (j : Fin k) :
    ((tripleConcatEquiv h).symm v).2.2 j = v ⟨lam + 1 + j, IndexSplit.add_lt_of_lt_right h j.2⟩ := rfl

lemma normalFormField_tripleConcatEquiv (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    normalFormField lam (tripleConcatEquiv h (y, u, z)) = tripleConcatEquiv h (-y, u, z) := by
  ext i
  simp only [normalFormField_apply, normalFormSign]
  by_cases h1 : (i : ℕ) < lam
  · simp [h1, tripleConcatEquiv_apply_of_lt h _ _ _ h1]
  by_cases h2 : (i : ℕ) = lam
  · simp [h1, tripleConcatEquiv_apply_of_eq h _ _ _ h2]
  · simp [h1, tripleConcatEquiv_apply_of_gt h _ _ _ (show lam < (i:ℕ) by omega)]

lemma normalFormField_succ_tripleConcatEquiv (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    normalFormField (lam + 1) (tripleConcatEquiv h (y, u, z)) = tripleConcatEquiv h (-y, -u, z) := by
  ext i
  simp only [normalFormField_apply, normalFormSign]
  by_cases h1 : (i : ℕ) < lam
  · simp [show (i:ℕ) < lam + 1 by omega, tripleConcatEquiv_apply_of_lt h _ _ _ h1]
  by_cases h2 : (i : ℕ) = lam
  · simp [show (i:ℕ) < lam + 1 by omega, tripleConcatEquiv_apply_of_eq h _ _ _ h2]
  · simp [show ¬ (i:ℕ) < lam + 1 by omega, tripleConcatEquiv_apply_of_gt h _ _ _ (show lam < (i:ℕ) by omega)]

lemma normalFormFlow_tripleConcatEquiv (h : lam + 1 + k = d) (t : ℝ) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    normalFormFlow lam t (tripleConcatEquiv h (y, u, z)) = tripleConcatEquiv h (Real.exp (-t) • y, Real.exp t * u, Real.exp t • z) := by
  ext i
  simp only [normalFormFlow_apply, normalFormSign]
  by_cases h1 : (i : ℕ) < lam
  · simp [h1, tripleConcatEquiv_apply_of_lt h _ _ _ h1]
  by_cases h2 : (i : ℕ) = lam
  · simp [h1, tripleConcatEquiv_apply_of_eq h _ _ _ h2]
  · simp [h1, tripleConcatEquiv_apply_of_gt h _ _ _ (show lam < (i:ℕ) by omega)]

lemma normalFormFlow_succ_tripleConcatEquiv (h : lam + 1 + k = d) (t : ℝ) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    normalFormFlow (lam + 1) t (tripleConcatEquiv h (y, u, z)) = tripleConcatEquiv h (Real.exp (-t) • y, Real.exp (-t) * u, Real.exp t • z) := by
  ext i
  simp only [normalFormFlow_apply, normalFormSign]
  by_cases h1 : (i : ℕ) < lam
  · simp [show (i:ℕ) < lam + 1 by omega, tripleConcatEquiv_apply_of_lt h _ _ _ h1]
  by_cases h2 : (i : ℕ) = lam
  · simp [show (i:ℕ) < lam + 1 by omega, tripleConcatEquiv_apply_of_eq h _ _ _ h2]
  · simp [show ¬ (i:ℕ) < lam + 1 by omega, tripleConcatEquiv_apply_of_gt h _ _ _ (show lam < (i:ℕ) by omega)]

lemma memUnstableSubspace_tripleConcatEquiv_iff (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    MemUnstableSubspace lam (tripleConcatEquiv h (y, u, z)) ↔ y = 0 := by
  constructor
  · intro hy; ext j
    have := hy ⟨j, IndexSplit.lt_of_lt_left h j.2⟩ j.2
    rwa [tripleConcatEquiv_apply_of_lt h _ _ _ (show ((⟨j, _⟩ : Fin d) : ℕ) < lam from j.2)] at this
  · rintro rfl i hi; rw [tripleConcatEquiv_apply_of_lt h _ _ _ hi]; rfl

lemma memStableSubspace_succ_tripleConcatEquiv_iff (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    MemStableSubspace (lam + 1) (tripleConcatEquiv h (y, u, z)) ↔ z = 0 := by
  constructor
  · intro hs; ext j
    have := hs ⟨lam + 1 + j, IndexSplit.add_lt_of_lt_right h j.2⟩ (by simp)
    rw [tripleConcatEquiv_apply_of_gt h _ _ _ (show lam < ((⟨lam + 1 + j, _⟩ : Fin d) : ℕ) by simp; omega)] at this
    simpa using this
  · rintro rfl i hi; rw [tripleConcatEquiv_apply_of_gt h _ _ _ (by omega)]; rfl

lemma normalFormQuadratic_tripleConcatEquiv (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    normalFormQuadratic lam (tripleConcatEquiv h (y, u, z)) = -(∑ j, y j ^ 2) + u ^ 2 + ∑ j, z j ^ 2 := by
  unfold normalFormQuadratic
  let e : Fin lam ⊕ (Fin 1 ⊕ Fin k) ≃ Fin d :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, add_assoc,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((e (Sum.inl j) : Fin d) : ℕ) < lam := by simp [e]
    rw [tripleConcatEquiv_apply_of_lt h _ _ _ hj, normalFormSign, if_pos hj]
    have : (⟨(e (Sum.inl j) : ℕ), hj⟩ : Fin lam) = j := by ext; simp [e]
    rw [this]; ring
  · congr 1
    · have hj : ((e (Sum.inr (Sum.inl 0)) : Fin d) : ℕ) = lam := by simp [e]
      rw [tripleConcatEquiv_apply_of_eq h _ _ _ hj, normalFormSign, if_neg (by omega), one_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : lam < ((e (Sum.inr (Sum.inr j)) : Fin d) : ℕ) := by simp [e]
      rw [tripleConcatEquiv_apply_of_gt h _ _ _ hj, normalFormSign, if_neg (by omega), one_mul]
      exact congrArg (fun w : ℝ => w ^ 2) (congrArg z (Fin.ext (by simp [e]; omega)))

lemma normalFormQuadratic_succ_tripleConcatEquiv (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    normalFormQuadratic (lam + 1) (tripleConcatEquiv h (y, u, z)) = -(∑ j, y j ^ 2) - u ^ 2 + ∑ j, z j ^ 2 := by
  unfold normalFormQuadratic
  let e : Fin lam ⊕ (Fin 1 ⊕ Fin k) ≃ Fin d :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, sub_eq_add_neg, add_assoc,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((e (Sum.inl j) : Fin d) : ℕ) < lam := by simp [e]
    rw [tripleConcatEquiv_apply_of_lt h _ _ _ hj, normalFormSign, if_pos (by omega)]
    have : (⟨(e (Sum.inl j) : ℕ), hj⟩ : Fin lam) = j := by ext; simp [e]
    rw [this]; ring
  · congr 1
    · have hj : ((e (Sum.inr (Sum.inl 0)) : Fin d) : ℕ) = lam := by simp [e]
      rw [tripleConcatEquiv_apply_of_eq h _ _ _ hj, normalFormSign, if_pos (by omega)]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : lam < ((e (Sum.inr (Sum.inr j)) : Fin d) : ℕ) := by simp [e]
      rw [tripleConcatEquiv_apply_of_gt h _ _ _ hj, normalFormSign, if_neg (by omega), one_mul]
      exact congrArg (fun w : ℝ => w ^ 2) (congrArg z (Fin.ext (by simp [e]; omega)))

lemma norm_tripleConcatEquiv_le_iff (h : lam + 1 + k = d) (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖tripleConcatEquiv h (y, u, z)‖ ≤ r ↔ ‖y‖ ≤ r ∧ |u| ≤ r ∧ ‖z‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  constructor
  · intro H
    refine ⟨(pi_norm_le_iff_of_nonneg hr).2 fun j => ?_, ?_, (pi_norm_le_iff_of_nonneg hr).2 fun j => ?_⟩
    · have := H ⟨j, IndexSplit.lt_of_lt_left h j.2⟩
      rwa [tripleConcatEquiv_apply_of_lt h _ _ _ (show ((⟨j, _⟩ : Fin d) : ℕ) < lam from j.2)] at this
    · have := H ⟨lam, IndexSplit.middle_lt h⟩
      rwa [tripleConcatEquiv_apply_middle, Real.norm_eq_abs] at this
    · have := H ⟨lam + 1 + j, IndexSplit.add_lt_of_lt_right h j.2⟩
      rw [tripleConcatEquiv_apply_of_gt h _ _ _ (show lam < ((⟨lam + 1 + j, _⟩ : Fin d) : ℕ) by simp; omega)] at this
      simpa using this
  · rintro ⟨hy, hu, hz⟩ i
    by_cases h1 : (i : ℕ) < lam
    · rw [tripleConcatEquiv_apply_of_lt h _ _ _ h1]; exact (norm_le_pi_norm y _).trans hy
    by_cases h2 : (i : ℕ) = lam
    · rw [tripleConcatEquiv_apply_of_eq h _ _ _ h2, Real.norm_eq_abs]; exact hu
    · rw [tripleConcatEquiv_apply_of_gt h _ _ _ (by omega)]; exact (norm_le_pi_norm z _).trans hz

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
