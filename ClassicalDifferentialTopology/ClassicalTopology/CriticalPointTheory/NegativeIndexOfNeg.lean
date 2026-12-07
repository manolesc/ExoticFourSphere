import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.QuadraticFormNegativeIndex

open Module Finset

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →L[ℝ] E →L[ℝ] ℝ}

theorem negativeIndex_neg (hA : IsNondegenerate A) (hsymm : ∀ v w, A v w = A w v) :
    negativeIndex (-A) = finrank ℝ E - negativeIndex A := by
  obtain ⟨L, ε, hε, hlt, hAv⟩ := hA.exists_equiv_sum_smul_sq_neg_first hsymm
  set k := negativeIndex A with hk
  have hkd : k ≤ finrank ℝ E := negativeIndex_le_finrank A
  let ιlo := {i : Fin (finrank ℝ E) // (i : ℕ) < k}
  let ιhi := {i : Fin (finrank ℝ E) // ¬ (i : ℕ) < k}
  have hcard_lo : Fintype.card ιlo = k := by
    rw [Fintype.card_subtype]; simp only [Fin.card_filter_val_lt, min_eq_right hkd]
  have hcard_hi : Fintype.card ιhi = finrank ℝ E - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
    simp only [Fin.card_filter_val_lt, min_eq_right hkd]
  let Plo : E →ₗ[ℝ] (ιlo → ℝ) := (LinearMap.pi fun i : ιlo => LinearMap.proj (i : Fin (finrank ℝ E))) ∘ₗ (L : E →ₗ[ℝ] (Fin (finrank ℝ E) → ℝ))
  let Phi : E →ₗ[ℝ] (ιhi → ℝ) := (LinearMap.pi fun i : ιhi => LinearMap.proj (i : Fin (finrank ℝ E))) ∘ₗ (L : E →ₗ[ℝ] (Fin (finrank ℝ E) → ℝ))
  have hPlo : ∀ v (i : ιlo), Plo v i = L v i := fun _ _ => rfl
  have hPhi : ∀ v (i : ιhi), Phi v i = L v i := fun _ _ => rfl
  have hsurj : ∀ (s : Fin (finrank ℝ E) → Prop), Function.Surjective
      ((LinearMap.pi fun i : {i // s i} => LinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ E) => ℝ) (i : Fin (finrank ℝ E))) ∘ₗ
        (L : E →ₗ[ℝ] (Fin (finrank ℝ E) → ℝ))) := by
    classical
    intro s y
    refine ⟨L.symm fun i => if h : s i then y ⟨i, h⟩ else 0, ?_⟩
    ext ⟨i, hi⟩
    simp [hi]
  have hker_lo : finrank ℝ (LinearMap.ker Plo) = finrank ℝ E - k := by
    have h1 := Plo.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hsurj _), finrank_top, finrank_fintype_fun_eq_card, hcard_lo] at h1
    omega
  have hker_hi : finrank ℝ (LinearMap.ker Phi) = k := by
    have h1 := Phi.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hsurj _), finrank_top, finrank_fintype_fun_eq_card, hcard_hi] at h1
    omega
  have hpos : ∀ v ∈ LinearMap.ker Plo, v ≠ 0 → 0 < A v v := by
    intro v hv hv0
    rw [LinearMap.mem_ker] at hv
    have hvi : ∀ i : Fin (finrank ℝ E), (i : ℕ) < k → L v i = 0 := fun i hi => by
      have := congr_fun hv ⟨i, hi⟩; simpa [hPlo] using this
    rw [hAv v]
    have hLv : L v ≠ 0 := fun h => hv0 (by simpa using congrArg L.symm h)
    obtain ⟨j, hj⟩ : ∃ j, L v j ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hLv (funext hcon)
    have hjk : ¬ (j : ℕ) < k := fun h => hj (hvi j h)
    have hterm : ∀ i, 0 ≤ ε i * (L v i) ^ 2 := fun i => by
      by_cases hi : (i : ℕ) < k
      · rw [hvi i hi]; simp
      · rw [(hε i).resolve_left fun h => hi ((hlt i).1 h)]; positivity
    refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => hterm i) (mem_univ j))
    rw [(hε j).resolve_left fun h => hjk ((hlt j).1 h), one_mul]
    positivity
  have hnonpos : ∀ v ∈ LinearMap.ker Phi, A v v ≤ 0 := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hvi : ∀ i : Fin (finrank ℝ E), ¬ (i : ℕ) < k → L v i = 0 := fun i hi => by
      have := congr_fun hv ⟨i, hi⟩; simpa [hPhi] using this
    rw [hAv v]
    refine sum_nonpos fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · rw [(hlt i).2 hi]; nlinarith [sq_nonneg (L v i)]
    · rw [hvi i hi]; simp
  rw [negativeIndex_eq_iff]
  refine ⟨⟨LinearMap.ker Plo, fun v hv hv0 => ?_, hker_lo⟩, fun W hW => ?_⟩
  · simp only [ContinuousLinearMap.neg_apply, neg_lt_zero]; exact hpos v hv hv0
  · have hdisj : W ⊓ LinearMap.ker Phi = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro v ⟨hvW, hvK⟩
      by_contra hv0
      have h1 := hW v hvW hv0
      simp only [ContinuousLinearMap.neg_apply, neg_lt_zero] at h1
      exact (hnonpos v hvK).not_gt h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker Phi)
    rw [hdisj, finrank_bot, add_zero, hker_hi] at h2
    have h3 : finrank ℝ ↥(W ⊔ LinearMap.ker Phi) ≤ finrank ℝ E := Submodule.finrank_le _
    omega

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
