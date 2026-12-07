import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
namespace MonopoleEquations
namespace BilinearOrthonormalFamily
variable {E : Type} [AddCommGroup E] [Module ℝ E] {K : Submodule ℝ E} {β : E → E → ℝ}

abbrev IsSymmBilinearOn (K : Submodule ℝ E) (β : E → E → ℝ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, β u v = β v u ∧ ∀ w ∈ K, ∀ c : ℝ, β (u + c • v) w = β u w + c * β v w

lemma zero_left (H : IsSymmBilinearOn K β) {w : E} (hw : w ∈ K) : β 0 w = 0 := by
  have := (H 0 K.zero_mem 0 K.zero_mem).2 w hw 1
  simp only [smul_zero, add_zero, one_mul] at this
  linarith

lemma smul_left (H : IsSymmBilinearOn K β) {v w : E} (hv : v ∈ K) (hw : w ∈ K) (c : ℝ) :
    β (c • v) w = c * β v w := by
  have := (H 0 K.zero_mem v hv).2 w hw c
  rw [zero_add, zero_left H hw, zero_add] at this
  exact this

lemma sum_smul_left (H : IsSymmBilinearOn K β) {J : Type} (s : Finset J) (c : J → ℝ) (w : J → E)
    (hwK : ∀ j, w j ∈ K) {x : E} (hx : x ∈ K) :
    β (∑ j ∈ s, c j • w j) x = ∑ j ∈ s, c j * β (w j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_left H hx]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ∑ j ∈ s, c j • w j ∈ K := K.sum_mem fun j _ => K.smul_mem _ (hwK j)
    have := (H _ hs (w a) (hwK a)).2 x hx (c a)
    rw [add_comm, this, ih]
    ring

lemma linearIndependent_of_abs_sub_le (H : IsSymmBilinearOn K β) {J : Type} [Fintype J] [DecidableEq J] (w : J → E) (η : ℝ)
    (hw : ∀ j, w j ∈ K) (hg : ∀ i j, |β (w i) (w j) - if i = j then 1 else 0| ≤ η)
    (hη : η * Fintype.card J < 1) : LinearIndependent ℝ w := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  by_contra hne
  push Not at hne
  obtain ⟨i1, hi1⟩ := hne
  have : Nonempty J := ⟨i1⟩
  obtain ⟨i0, hmax⟩ := Finite.exists_max (fun i => |g i|)
  have hpos : 0 < |g i0| := lt_of_lt_of_le (abs_pos.2 hi1) (hmax i1)
  have e : ∑ j, g j * β (w j) (w i0) = 0 := by
    rw [← sum_smul_left H Finset.univ g w hw (hw i0), hsum, zero_left H (hw i0)]
  have e2 : g i0 = - ∑ j, g j * (β (w j) (w i0) - if j = i0 then 1 else 0) := by
    simp [mul_sub, Finset.sum_sub_distrib, e]
  have b : |g i0| ≤ Fintype.card J * (|g i0| * η) := by
    calc |g i0| = |∑ j, g j * (β (w j) (w i0) - if j = i0 then 1 else 0)| := by
          conv_lhs => rw [e2, abs_neg]
      _ ≤ ∑ j, |g j * (β (w j) (w i0) - if j = i0 then 1 else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J, |g i0| * η := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hmax j) (hg j i0) (abs_nonneg _) (abs_nonneg _)
      _ = Fintype.card J * (|g i0| * η) := by simp
  nlinarith

lemma span_or_exists_orthonormal_succ (H : IsSymmBilinearOn K β) (P : ∀ u ∈ K, 0 ≤ β u u ∧ (β u u = 0 → u = 0)) (k : ℕ) (w : Fin k → E)
    (hw : ∀ j, w j ∈ K) (ho : ∀ i j, β (w i) (w j) = if i = j then 1 else 0) :
    (∀ u ∈ K, ∃ c : Fin k → ℝ, u = ∑ i, c i • w i) ∨
      ∃ w' : Fin (k + 1) → E, (∀ j, w' j ∈ K) ∧
        ∀ i j, β (w' i) (w' j) = if i = j then 1 else 0 := by
  by_cases h : ∀ u ∈ K, ∃ c : Fin k → ℝ, u = ∑ i, c i • w i
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨u, hu, hc⟩ := h
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, β u (w i) • w i := ⟨_, rfl⟩
  have hSK : S ∈ K := hS ▸ K.sum_mem fun j _ => K.smul_mem _ (hw j)
  obtain ⟨v, hv⟩ : ∃ v, v = u + (-1 : ℝ) • S := ⟨_, rfl⟩
  have hvK : v ∈ K := hv ▸ K.add_mem hu (K.smul_mem _ hSK)
  have hv0 : ∀ j, β v (w j) = 0 := by
    intro j
    rw [hv, (H u hu S hSK).2 (w j) (hw j) (-1), hS, sum_smul_left H _ _ _ hw (hw j)]
    simp [ho]
  have hvne : v ≠ 0 := by
    intro h0
    apply hc (fun i => β u (w i))
    rw [← hS]
    rw [h0] at hv
    have : u - S = 0 := by
      have e : u - S = u + (-1 : ℝ) • S := by simp [sub_eq_add_neg]
      rw [e, ← hv]
    exact sub_eq_zero.1 this
  have hpos : 0 < β v v := lt_of_le_of_ne (P v hvK).1 fun e => hvne ((P v hvK).2 e.symm)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (√(β v v))⁻¹ := ⟨_, rfl⟩
  have ha2 : a * a * β v v = 1 := by
    have h1 : √(β v v) * √(β v v) = β v v := Real.mul_self_sqrt hpos.le
    have h2 : √(β v v) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    rw [ha]
    field_simp
    nlinarith
  have hv'K : a • v ∈ K := K.smul_mem _ hvK
  have h1 : β (a • v) (a • v) = 1 := by
    rw [smul_left H hvK hv'K, (H v hvK _ hv'K).1, smul_left H hvK hvK, ← mul_assoc, ha2]
  have h2 : ∀ j, β (a • v) (w j) = 0 := fun j => by
    rw [smul_left H hvK (hw j), hv0, mul_zero]
  have h3 : ∀ j, β (w j) (a • v) = 0 := fun j => by
    rw [(H _ (hw j) _ hv'K).1, h2]
  refine ⟨Fin.snoc (α := fun _ => E) w (a • v), ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hv'K
    · simpa using hw i
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using h1
    · simpa [(Fin.castSucc_lt_last j).ne'] using h2 j
    · simpa [(Fin.castSucc_lt_last i).ne] using h3 i
    · simpa using ho i j

lemma exists_orthonormal_of_le_finrank (H : IsSymmBilinearOn K β) (P : ∀ u ∈ K, 0 ≤ β u u ∧ (β u u = 0 → u = 0)) (k : ℕ)
    (hk : k ≤ Module.finrank ℝ K) :
    ∃ w : Fin k → E, (∀ j, w j ∈ K) ∧ ∀ i j, β (w i) (w j) = if i = j then 1 else 0 := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨w, hw, ho⟩ := ih (by omega)
    rcases span_or_exists_orthonormal_succ H P k w hw ho with h | h
    · exfalso
      have hle : K ≤ Submodule.span ℝ (Set.range w) := by
        intro u hu
        obtain ⟨c, rfl⟩ := h u hu
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range w)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
      have h1 := Submodule.finrank_mono hle
      have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) ≤ Fintype.card (Fin k) :=
        finrank_range_le_card w
      simp only [Fintype.card_fin] at h2
      omega
    · exact h

end BilinearOrthonormalFamily

theorem symmetricFormOrthonormalFamilies_holds : SymmetricFormOrthonormalFamilies := by
  intro E _ _ K β H
  refine ⟨fun J _ _ w η hw hg hη => BilinearOrthonormalFamily.linearIndependent_of_abs_sub_le H w η hw hg hη, fun P => ?_⟩
  exact ⟨BilinearOrthonormalFamily.exists_orthonormal_of_le_finrank H P _ le_rfl, fun k w hw ho => BilinearOrthonormalFamily.span_or_exists_orthonormal_succ H P k w hw ho⟩

instance instFactSymmBilinearFormProperty : Fact SymmetricFormOrthonormalFamilies := ⟨symmetricFormOrthonormalFamilies_holds⟩

end MonopoleEquations
