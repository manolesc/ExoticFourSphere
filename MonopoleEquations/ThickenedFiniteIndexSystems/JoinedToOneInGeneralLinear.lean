import Mathlib
open Matrix
namespace MonopoleEquations.FiniteRankDeterminantSign

variable {n : Type} [Fintype n] [DecidableEq n]

def JoinedToOneInGL (A : Matrix n n ℝ) : Prop := JoinedIn {B : Matrix n n ℝ | B.det ≠ 0} 1 A

theorem JoinedToOneInGL.mul {A B : Matrix n n ℝ} (hA : JoinedToOneInGL A) (hB : JoinedToOneInGL B) : JoinedToOneInGL (A * B) := by
  have h1 : A.det ≠ 0 := hA.target_mem
  have h2 : JoinedIn {B : Matrix n n ℝ | B.det ≠ 0} (A * 1) (A * B) := by
    have := JoinedIn.map hB (f := fun X => A * X) (by fun_prop)
    refine this.mono ?_
    rintro _ ⟨X, hX, rfl⟩
    simp only [Set.mem_ofPred_eq, det_mul] at hX ⊢
    exact mul_ne_zero h1 hX
  rw [mul_one] at h2
  exact JoinedIn.trans hA h2

theorem joinedToOneInGL_of_det_segment_ne_zero {A : Matrix n n ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 + t • (A - 1)).det ≠ 0) : JoinedToOneInGL A := by
  refine JoinedIn.ofLine (f := fun t : ℝ => 1 + t • (A - 1)) (by fun_prop) (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht.1 ht.2

theorem joinedToOneInGL_transvection {i j : n} (hij : i ≠ j) (c : ℝ) : JoinedToOneInGL (transvection i j c) := by
  refine joinedToOneInGL_of_det_segment_ne_zero fun t _ _ => ?_
  have : 1 + t • (transvection i j c - 1) = transvection i j (t * c) := by
    simp [transvection]
  rw [this, det_transvection_of_ne _ _ hij]
  exact one_ne_zero

theorem joinedToOneInGL_diagonal_of_pos {D : n → ℝ} (h : ∀ k, 0 < D k) : JoinedToOneInGL (diagonal D) := by
  refine joinedToOneInGL_of_det_segment_ne_zero fun t h0 h1 => ?_
  have : 1 + t • (diagonal D - 1) = diagonal (fun k => 1 + t * (D k - 1)) := by
    ext a b
    by_cases hab : a = b <;> simp [hab, one_apply]
  rw [this, det_diagonal]
  refine (Finset.prod_pos fun k _ => ?_).ne'
  have := h k
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · nlinarith [mul_pos h0 this]

theorem joinedToOneInGL_diagonal_neg_one_pair {i j : n} (hij : i ≠ j) :
    JoinedToOneInGL (diagonal fun k => if k = i ∨ k = j then (-1 : ℝ) else 1) := by
  have h1 := (joinedToOneInGL_transvection hij 2).mul (joinedToOneInGL_transvection hij.symm (-1))
  have h2 := h1.mul h1
  have e : (transvection i j (2:ℝ) * transvection j i (-1)) *
      (transvection i j (2:ℝ) * transvection j i (-1)) =
      1 - single i i 2 - single j j 2 := by
    simp only [transvection, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, single_apply, Matrix.zero_apply]
    split_ifs <;> ring
  rw [e] at h2
  convert h2 using 1
  ext a b
  simp only [Matrix.sub_apply, single_apply, diagonal_apply, Matrix.one_apply]
  split_ifs <;> first | grind | norm_num

theorem joinedToOneInGL_diagonal_of_card_neg_of_prod_pos (m : ℕ) : ∀ D : n → ℝ, (Finset.univ.filter fun k => D k < 0).card = m →
    0 < ∏ k, D k → JoinedToOneInGL (diagonal D) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro D hm hD
  have hne : ∀ k, D k ≠ 0 := fun k => Finset.prod_ne_zero_iff.1 hD.ne' k (Finset.mem_univ k)
  by_cases h : ∀ k, 0 < D k
  · exact joinedToOneInGL_diagonal_of_pos h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi : D i < 0 := lt_of_le_of_ne hi (hne i)
  have : ∃ j, j ≠ i ∧ D j < 0 := by
    by_contra hc
    push Not at hc
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hD
    have : 0 ≤ ∏ k ∈ Finset.univ.erase i, D k :=
      Finset.prod_nonneg fun k hk => hc k (Finset.ne_of_mem_erase hk)
    nlinarith
  obtain ⟨j, hji, hj⟩ := this
  set F : n → ℝ := fun k => if k = i ∨ k = j then (-1 : ℝ) else 1 with hF
  have hFp : ∏ k, F k = 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩),
      Finset.prod_eq_one]
    · simp [hF]
    · intro k hk
      simp only [Finset.mem_erase] at hk
      simp [hF, hk.1, hk.2.1]
  have h3 : JoinedToOneInGL (diagonal fun k => D k * F k) := by
    refine ih _ ?_ _ rfl (by rw [Finset.prod_mul_distrib, hFp, mul_one]; exact hD)
    rw [← hm]
    refine Finset.card_lt_card ⟨fun k hk => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF] at hk ⊢
      split_ifs at hk with h
      · rcases h with rfl | rfl <;> assumption
      · simpa using hk
    · have := hs (x := i) (by simp [hi])
      simp [hF] at this
      linarith
  have h4 := h3.mul (joinedToOneInGL_diagonal_neg_one_pair hji.symm)
  rw [diagonal_mul_diagonal] at h4
  have e : (fun k => D k * F k * (if k = i ∨ k = j then (-1 : ℝ) else 1)) = D := by
    funext k
    simp only [hF]
    split_ifs <;> ring
  rwa [e] at h4

theorem joinedToOneInGL_of_det_pos (M : Matrix n n ℝ) (hM : 0 < M.det) : JoinedToOneInGL M := by
  refine diagonal_transvection_induction JoinedToOneInGL M (fun D hD => ?_) (fun t => ?_) (fun A B => JoinedToOneInGL.mul)
  · refine joinedToOneInGL_diagonal_of_card_neg_of_prod_pos _ D rfl ?_
    rw [← det_diagonal, hD]; exact hM
  · exact joinedToOneInGL_transvection t.hij t.c

end MonopoleEquations.FiniteRankDeterminantSign
