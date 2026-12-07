import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace TransvectionDiagonalReduction

open Matrix Matrix.TransvectionStruct

universe u v

variable {R : Type v} [EuclideanDomain R]

theorem add_neg_div_mul_eq_mod (a c : R) : a + -(a / c) * c = a % c := by
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  ring

theorem add_neg_div_mul_eq_zero_of_dvd {a c : R} (h : c ∣ a) : a + -(a / c) * c = 0 := by
  rw [add_neg_div_mul_eq_mod, EuclideanDomain.mod_eq_zero.2 h]

section

variable [DecidableEq R] {r : ℕ}

open Sum Unit

def lastColSupport (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) : Finset (Fin r) :=
  Finset.univ.filter fun i => M (inl i) (inr unit) ≠ 0

def lastRowSupport (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) : Finset (Fin r) :=
  Finset.univ.filter fun i => M (inr unit) (inl i) ≠ 0

def offCornerCount (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) : ℕ :=
  (lastColSupport M).card + (lastRowSupport M).card

theorem mem_lastColSupport {M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R} {i : Fin r} :
    i ∈ lastColSupport M ↔ M (inl i) (inr unit) ≠ 0 := by
  simp [lastColSupport]

theorem mem_lastRowSupport {M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R} {i : Fin r} :
    i ∈ lastRowSupport M ↔ M (inr unit) (inl i) ≠ 0 := by
  simp [lastRowSupport]

omit [DecidableEq R] in
theorem isTwoBlockDiagonal_of_last_col_row_eq_zero (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R)
    (hcol : ∀ i, M (inl i) (inr unit) = 0) (hrow : ∀ i, M (inr unit) (inl i) = 0) :
    IsTwoBlockDiagonal M := by
  constructor
  · ext i j
    obtain rfl : j = unit := Subsingleton.elim _ _
    simp [toBlocks₁₂, hcol i]
  · ext i j
    obtain rfl : i = unit := Subsingleton.elim _ _
    simp [toBlocks₂₁, hrow j]

theorem lastColSupport_transvection_mul (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r)
    (hdvd : M (inr unit) (inr unit) ∣ M (inl i) (inr unit)) :
    lastColSupport (transvection (inl i) (inr unit)
        (-(M (inl i) (inr unit) / M (inr unit) (inr unit))) * M) = (lastColSupport M).erase i := by
  ext j
  simp only [mem_lastColSupport, Finset.mem_erase]
  by_cases h : j = i
  · subst h
    rw [transvection_mul_apply_same, add_neg_div_mul_eq_zero_of_dvd hdvd]
    simp
  · have h' : (inl j : Fin r ⊕ Unit) ≠ inl i := by simpa using h
    rw [transvection_mul_apply_of_ne _ _ _ _ h']
    simp [h]

theorem lastRowSupport_transvection_mul (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r)
    (c : R) : lastRowSupport (transvection (inl i) (inr unit) c * M) = lastRowSupport M := by
  ext j
  have h' : (inr unit : Fin r ⊕ Unit) ≠ inl i := by simp
  simp only [mem_lastRowSupport, transvection_mul_apply_of_ne _ _ _ _ h']

omit [DecidableEq R] in
theorem transvection_mul_corner (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r) (c : R) :
    (transvection (inl i) (inr unit) c * M) (inr unit) (inr unit) = M (inr unit) (inr unit) := by
  have h' : (inr unit : Fin r ⊕ Unit) ≠ inl i := by simp
  rw [transvection_mul_apply_of_ne _ _ _ _ h']

theorem offCornerCount_transvection_mul_lt (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r)
    (hi : M (inl i) (inr unit) ≠ 0) (hdvd : M (inr unit) (inr unit) ∣ M (inl i) (inr unit)) :
    offCornerCount (transvection (inl i) (inr unit)
        (-(M (inl i) (inr unit) / M (inr unit) (inr unit))) * M) < offCornerCount M := by
  unfold offCornerCount
  rw [lastColSupport_transvection_mul M i hdvd, lastRowSupport_transvection_mul]
  have hmem : i ∈ lastColSupport M := mem_lastColSupport.2 hi
  have := Finset.card_erase_lt_of_mem hmem
  omega

theorem lastRowSupport_mul_transvection (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r)
    (hdvd : M (inr unit) (inr unit) ∣ M (inr unit) (inl i)) :
    lastRowSupport (M * transvection (inr unit) (inl i)
        (-(M (inr unit) (inl i) / M (inr unit) (inr unit)))) = (lastRowSupport M).erase i := by
  ext j
  simp only [mem_lastRowSupport, Finset.mem_erase]
  by_cases h : j = i
  · subst h
    rw [mul_transvection_apply_same, add_neg_div_mul_eq_zero_of_dvd hdvd]
    simp
  · have h' : (inl j : Fin r ⊕ Unit) ≠ inl i := by simpa using h
    rw [mul_transvection_apply_of_ne _ _ _ _ h']
    simp [h]

theorem lastColSupport_mul_transvection (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r)
    (c : R) : lastColSupport (M * transvection (inr unit) (inl i) c) = lastColSupport M := by
  ext j
  have h' : (inr unit : Fin r ⊕ Unit) ≠ inl i := by simp
  simp only [mem_lastColSupport, mul_transvection_apply_of_ne _ _ _ _ h']

omit [DecidableEq R] in
theorem mul_transvection_corner (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r) (c : R) :
    (M * transvection (inr unit) (inl i) c) (inr unit) (inr unit) = M (inr unit) (inr unit) := by
  have h' : (inr unit : Fin r ⊕ Unit) ≠ inl i := by simp
  rw [mul_transvection_apply_of_ne _ _ _ _ h']

theorem offCornerCount_mul_transvection_lt (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r)
    (hi : M (inr unit) (inl i) ≠ 0) (hdvd : M (inr unit) (inr unit) ∣ M (inr unit) (inl i)) :
    offCornerCount (M * transvection (inr unit) (inl i)
        (-(M (inr unit) (inl i) / M (inr unit) (inr unit)))) < offCornerCount M := by
  unfold offCornerCount
  rw [lastRowSupport_mul_transvection M i hdvd, lastColSupport_mul_transvection]
  have hmem : i ∈ lastRowSupport M := mem_lastRowSupport.2 hi
  have := Finset.card_erase_lt_of_mem hmem
  omega

def lastColReduceTransvections (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r) :
    List (TransvectionStruct (Fin r ⊕ Unit) R) :=
  [⟨inr unit, inl i, by simp, 1⟩, ⟨inl i, inr unit, by simp, -1⟩, ⟨inr unit, inl i, by simp, 1⟩,
    ⟨inl i, inr unit, by simp, -(M (inl i) (inr unit) / M (inr unit) (inr unit))⟩]

omit [DecidableEq R] in
theorem lastColReduceTransvections_mul_corner (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r) :
    (((lastColReduceTransvections M i).map toMatrix).prod * M) (inr unit) (inr unit) =
      M (inl i) (inr unit) % M (inr unit) (inr unit) := by
  rw [← add_neg_div_mul_eq_mod]
  simp [lastColReduceTransvections, Matrix.mul_assoc]
  ring

def lastRowReduceTransvections (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r) :
    List (TransvectionStruct (Fin r ⊕ Unit) R) :=
  [⟨inr unit, inl i, by simp, -(M (inr unit) (inl i) / M (inr unit) (inr unit))⟩,
    ⟨inl i, inr unit, by simp, 1⟩, ⟨inr unit, inl i, by simp, -1⟩, ⟨inl i, inr unit, by simp, 1⟩]

omit [DecidableEq R] in
theorem mul_lastRowReduceTransvections_corner (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) (i : Fin r) :
    (M * ((lastRowReduceTransvections M i).map toMatrix).prod) (inr unit) (inr unit) =
      M (inr unit) (inl i) % M (inr unit) (inr unit) := by
  rw [← add_neg_div_mul_eq_mod]
  simp [lastRowReduceTransvections, ← Matrix.mul_assoc]
  ring

theorem exists_isTwoBlockDiagonal_of_corner_ne_zero (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R)
    (hM : M (inr unit) (inr unit) ≠ 0) :
    ∃ L L' : List (TransvectionStruct (Fin r ⊕ Unit) R),
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod) := by
  suffices H : ∀ (p : R × ℕ) (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R),
      (M (inr unit) (inr unit), offCornerCount M) = p → M (inr unit) (inr unit) ≠ 0 →
      ∃ L L' : List (TransvectionStruct (Fin r ⊕ Unit) R),
        IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod) from
    H _ M rfl hM
  intro p
  refine WellFounded.induction ((EuclideanDomain.r_wellFounded (R := R)).prod_lex wellFounded_lt)
    (C := fun p : R × ℕ => ∀ M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R,
      (M (inr unit) (inr unit), offCornerCount M) = p → M (inr unit) (inr unit) ≠ 0 →
      ∃ L L' : List (TransvectionStruct (Fin r ⊕ Unit) R),
        IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod)) p ?_
  intro p IH M hp hM
  subst hp
  by_cases hcol : ∃ i, ¬M (inr unit) (inr unit) ∣ M (inl i) (inr unit)
  · obtain ⟨i, hi⟩ := hcol
    set N := ((lastColReduceTransvections M i).map toMatrix).prod * M with hN
    have hNc : N (inr unit) (inr unit) = M (inl i) (inr unit) % M (inr unit) (inr unit) :=
      lastColReduceTransvections_mul_corner M i
    have hN0 : N (inr unit) (inr unit) ≠ 0 := by
      rw [hNc]; exact mt EuclideanDomain.mod_eq_zero.1 hi
    obtain ⟨L, L', h⟩ := IH (N (inr unit) (inr unit), offCornerCount N)
      (Prod.Lex.left _ _ (by rw [hNc]; exact EuclideanDomain.mod_lt _ hM)) N rfl hN0
    refine ⟨L ++ lastColReduceTransvections M i, L', ?_⟩
    simpa [hN, Matrix.mul_assoc] using h
  by_cases hrow : ∃ i, ¬M (inr unit) (inr unit) ∣ M (inr unit) (inl i)
  · obtain ⟨i, hi⟩ := hrow
    set N := M * ((lastRowReduceTransvections M i).map toMatrix).prod with hN
    have hNc : N (inr unit) (inr unit) = M (inr unit) (inl i) % M (inr unit) (inr unit) :=
      mul_lastRowReduceTransvections_corner M i
    have hN0 : N (inr unit) (inr unit) ≠ 0 := by
      rw [hNc]; exact mt EuclideanDomain.mod_eq_zero.1 hi
    obtain ⟨L, L', h⟩ := IH (N (inr unit) (inr unit), offCornerCount N)
      (Prod.Lex.left _ _ (by rw [hNc]; exact EuclideanDomain.mod_lt _ hM)) N rfl hN0
    refine ⟨L, lastRowReduceTransvections M i ++ L', ?_⟩
    simpa [hN, Matrix.mul_assoc] using h
  push Not at hcol hrow
  by_cases hcol' : ∃ i, M (inl i) (inr unit) ≠ 0
  · obtain ⟨i, hi⟩ := hcol'
    set N := transvection (inl i) (inr unit) (-(M (inl i) (inr unit) / M (inr unit) (inr unit))) * M
      with hN
    have hNc : N (inr unit) (inr unit) = M (inr unit) (inr unit) := transvection_mul_corner M i _
    have hlt : offCornerCount N < offCornerCount M := offCornerCount_transvection_mul_lt M i hi (hcol i)
    obtain ⟨L, L', h⟩ := IH (N (inr unit) (inr unit), offCornerCount N)
      (by rw [hNc]; exact Prod.Lex.right _ hlt) N rfl (by rw [hNc]; exact hM)
    refine ⟨L ++ [⟨inl i, inr unit, by simp, -(M (inl i) (inr unit) / M (inr unit) (inr unit))⟩],
      L', ?_⟩
    simpa [hN, Matrix.mul_assoc] using h
  by_cases hrow' : ∃ i, M (inr unit) (inl i) ≠ 0
  · obtain ⟨i, hi⟩ := hrow'
    set N := M * transvection (inr unit) (inl i) (-(M (inr unit) (inl i) / M (inr unit) (inr unit)))
      with hN
    have hNc : N (inr unit) (inr unit) = M (inr unit) (inr unit) := mul_transvection_corner M i _
    have hlt : offCornerCount N < offCornerCount M := offCornerCount_mul_transvection_lt M i hi (hrow i)
    obtain ⟨L, L', h⟩ := IH (N (inr unit) (inr unit), offCornerCount N)
      (by rw [hNc]; exact Prod.Lex.right _ hlt) N rfl (by rw [hNc]; exact hM)
    refine ⟨L, ⟨inr unit, inl i, by simp, -(M (inr unit) (inl i) / M (inr unit) (inr unit))⟩ :: L',
      ?_⟩
    simpa [hN, Matrix.mul_assoc] using h
  push Not at hcol' hrow'
  exact ⟨[], [], by simpa using isTwoBlockDiagonal_of_last_col_row_eq_zero M hcol' hrow'⟩

theorem exists_isTwoBlockDiagonal_list_transvec_mul_mul_list_transvec
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) :
    ∃ L L' : List (TransvectionStruct (Fin r ⊕ Unit) R),
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod) := by
  by_cases hc : M (inr unit) (inr unit) = 0
  · by_cases hcol : ∃ i, M (inl i) (inr unit) ≠ 0
    · obtain ⟨i, hi⟩ := hcol
      have hN : (transvection (inr unit) (inl i) (1 : R) * M) (inr unit) (inr unit) ≠ 0 := by
        rw [transvection_mul_apply_same, hc, zero_add, one_mul]
        exact hi
      obtain ⟨L, L', h⟩ := exists_isTwoBlockDiagonal_of_corner_ne_zero _ hN
      refine ⟨L ++ [⟨inr unit, inl i, by simp, 1⟩], L', ?_⟩
      simpa [Matrix.mul_assoc] using h
    by_cases hrow : ∃ i, M (inr unit) (inl i) ≠ 0
    · obtain ⟨i, hi⟩ := hrow
      have hN : (M * transvection (inl i) (inr unit) (1 : R)) (inr unit) (inr unit) ≠ 0 := by
        rw [mul_transvection_apply_same, hc, zero_add, one_mul]
        exact hi
      obtain ⟨L, L', h⟩ := exists_isTwoBlockDiagonal_of_corner_ne_zero _ hN
      refine ⟨L, ⟨inl i, inr unit, by simp, 1⟩ :: L', ?_⟩
      simpa [Matrix.mul_assoc] using h
    push Not at hcol hrow
    exact ⟨[], [], by simpa using isTwoBlockDiagonal_of_last_col_row_eq_zero M hcol hrow⟩
  · exact exists_isTwoBlockDiagonal_of_corner_ne_zero M hc

theorem exists_list_transvec_mul_mul_list_transvec_eq_diagonal_induction
    (IH :
      ∀ M : Matrix (Fin r) (Fin r) R,
        ∃ (L₀ L₀' : List (TransvectionStruct (Fin r) R)) (D₀ : Fin r → R),
          (L₀.map toMatrix).prod * M * (L₀'.map toMatrix).prod = diagonal D₀)
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) R) :
    ∃ (L L' : List (TransvectionStruct (Fin r ⊕ Unit) R)) (D : Fin r ⊕ Unit → R),
      (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D := by
  obtain ⟨L₁, L₁', hM⟩ := exists_isTwoBlockDiagonal_list_transvec_mul_mul_list_transvec M
  set M' := (L₁.map toMatrix).prod * M * (L₁'.map toMatrix).prod with hM'
  obtain ⟨L₀, L₀', D₀, H₀⟩ := IH (toBlocks₁₁ M')
  have hblk : M' = fromBlocks (toBlocks₁₁ M') 0 0 (diagonal fun _ : Unit => M' (inr unit) (inr unit)) := by
    conv_lhs => rw [← fromBlocks_toBlocks M']
    rw [hM.1, hM.2]
    congr 1
  refine ⟨L₀.map (sumInl Unit) ++ L₁, L₁' ++ L₀'.map (sumInl Unit),
    Sum.elim D₀ fun _ => M' (inr unit) (inr unit), ?_⟩
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_map,
    List.map_map]
  calc _ = (L₀.map (toMatrix ∘ sumInl Unit)).prod * M' * (L₀'.map (toMatrix ∘ sumInl Unit)).prod := by
        rw [hM']
        simp only [Matrix.mul_assoc]
    _ = _ := by
      conv_lhs => rw [hblk]
      rw [sumInl_toMatrix_prod_mul, mul_sumInl_toMatrix_prod, H₀, fromBlocks_diagonal]

variable {n p : Type*} [DecidableEq n] [DecidableEq p] [Fintype n] [Fintype p]

omit [DecidableEq R] in
theorem reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal (M : Matrix p p R)
    (e : p ≃ n)
    (H :
      ∃ (L L' : List (TransvectionStruct n R)) (D : n → R),
        (L.map toMatrix).prod * Matrix.reindexAlgEquiv R _ e M * (L'.map toMatrix).prod =
          diagonal D) :
    ∃ (L L' : List (TransvectionStruct p R)) (D : p → R),
      (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D := by
  obtain ⟨L₀, L₀', D₀, h⟩ := H
  refine ⟨L₀.map (reindexEquiv e.symm), L₀'.map (reindexEquiv e.symm), D₀ ∘ e, ?_⟩
  have hM : Matrix.reindexAlgEquiv R R e.symm (Matrix.reindexAlgEquiv R R e M) = M := by
    ext i j
    simp [coe_reindexAlgEquiv]
  have hD : Matrix.reindexAlgEquiv R R e.symm (diagonal D₀) = diagonal (D₀ ∘ e) := by
    ext i j
    simp [coe_reindexAlgEquiv, diagonal_apply]
  have h' := congrArg (Matrix.reindexAlgEquiv R R e.symm) h
  rw [map_mul, map_mul, ← toMatrix_reindexEquiv_prod, ← toMatrix_reindexEquiv_prod, hM, hD] at h'
  rw [List.map_map, List.map_map]
  exact h'

theorem exists_list_transvec_mul_mul_list_transvec_eq_diagonal_type_zero (n : Type) [Fintype n]
    [DecidableEq n] (M : Matrix n n R) :
    ∃ (L L' : List (TransvectionStruct n R)) (D : n → R),
      (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D := by
  induction hn : Fintype.card n generalizing n M with
  | zero =>
    haveI : IsEmpty n := Fintype.card_eq_zero_iff.1 hn
    refine ⟨[], [], fun _ => 1, ?_⟩
    ext i j
    exact IsEmpty.elim inferInstance i
  | succ r IH =>
    have e : n ≃ Fin r ⊕ Unit :=
      Fintype.equivOfCardEq (by rw [hn, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit])
    apply reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal M e
    apply exists_list_transvec_mul_mul_list_transvec_eq_diagonal_induction
    intro N
    exact IH (Fin r) N (Fintype.card_fin r)

end

section

open Sum Unit

variable {n : Type u} [Fintype n] [DecidableEq n]

theorem exists_list_transvec_mul_mul_list_transvec_eq_diagonal (M : Matrix n n R) :
    ∃ (L L' : List (TransvectionStruct n R)) (D : n → R),
      (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D := by
  classical
  have e : n ≃ Fin (Fintype.card n) := Fintype.equivOfCardEq (by rw [Fintype.card_fin])
  apply reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal M e
  apply exists_list_transvec_mul_mul_list_transvec_eq_diagonal_type_zero

theorem exists_list_transvec_mul_diagonal_mul_list_transvec (M : Matrix n n R) :
    ∃ (L L' : List (TransvectionStruct n R)) (D : n → R),
      M = (L.map toMatrix).prod * diagonal D * (L'.map toMatrix).prod := by
  obtain ⟨L, L', D, h⟩ := exists_list_transvec_mul_mul_list_transvec_eq_diagonal M
  refine ⟨L.reverse.map TransvectionStruct.inv, L'.reverse.map TransvectionStruct.inv, D, ?_⟩
  rw [← h, List.map_map, List.map_map]
  calc M = (L.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod * (L.map toMatrix).prod * M *
        ((L'.map toMatrix).prod * (L'.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod) := by
        rw [reverse_inv_prod_mul_prod, prod_mul_reverse_inv_prod, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem diagonal_transvection_induction (P : Matrix n n R → Prop) (M : Matrix n n R)
    (hdiag : ∀ D : n → R, det (diagonal D) = det M → P (diagonal D))
    (htransvec : ∀ t : TransvectionStruct n R, P t.toMatrix) (hmul : ∀ A B, P A → P B → P (A * B)) :
    P M := by
  obtain ⟨L, L', D, h⟩ := exists_list_transvec_mul_diagonal_mul_list_transvec M
  have PD : P (diagonal D) := hdiag D (by
    rw [h, det_mul, det_mul, det_toMatrix_prod, det_toMatrix_prod, one_mul, mul_one])
  suffices H : ∀ (L₁ L₂ : List (TransvectionStruct n R)) (E : Matrix n n R), P E →
      P ((L₁.map toMatrix).prod * E * (L₂.map toMatrix).prod) by
    rw [h]
    exact H L L' _ PD
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂
    simp only [List.map_nil, List.prod_nil, Matrix.one_mul]
    induction L₂ with
    | nil =>
      intro E hE
      simpa using hE
    | cons t L₂ IH =>
      intro E hE
      rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
      exact IH _ (hmul _ _ hE (htransvec t))
  | cons t L₁ IH =>
    intro L₂ E hE
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, Matrix.mul_assoc]
    exact hmul _ _ (htransvec t) (by rw [← Matrix.mul_assoc]; exact IH L₂ E hE)

end

section

variable {k : ℕ}

theorem Int.diagonal_transvection_induction (P : Matrix (Fin k) (Fin k) ℤ → Prop)
    (C : Matrix (Fin k) (Fin k) ℤ) (hdiag : ∀ D : Fin k → ℤ, P (diagonal D))
    (htransvec : ∀ t : TransvectionStruct (Fin k) ℤ, P t.toMatrix)
    (hmul : ∀ A B, P A → P B → P (A * B)) : P C :=
  TransvectionDiagonalReduction.diagonal_transvection_induction P C (fun D _ => hdiag D) htransvec hmul

end

end TransvectionDiagonalReduction

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
