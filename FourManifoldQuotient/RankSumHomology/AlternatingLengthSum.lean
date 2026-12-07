import FourManifoldQuotient.RankSumHomology.IntegerModuleLength

namespace FourManifoldQuotient
namespace DoubleCoverTransfer
open Module LinearMap

section
attribute [-instance] AddCommGroup.toIntModule

theorem intLength_of_subsingleton (M : Type) [AddCommGroup M] [Subsingleton M] : HasFiniteIntLength M ∧ intLengthToInt M = 0 := by
  letI := AddCommGroup.toIntModule M
  have h : intLength M = 0 := by rw [← moduleLength_eq_intLength M ‹_›]; exact Module.length_eq_zero
  unfold HasFiniteIntLength intLengthToInt; rw [h]; simp

theorem intLength_submodule_congr {M : Type} [AddCommGroup M] {iM : Module ℤ M} {S S' : Submodule ℤ M}
    (h : S = S') : (HasFiniteIntLength S ↔ HasFiniteIntLength S') ∧ intLengthToInt S = intLengthToInt S' :=
  ⟨hasFiniteIntLength_congr (LinearEquiv.ofEq _ _ h), intLengthToInt_congr (LinearEquiv.ofEq _ _ h)⟩

theorem intLength_of_eq_top {M : Type} [AddCommGroup M] {iM : Module ℤ M} {S : Submodule ℤ M}
    (h : S = ⊤) : (HasFiniteIntLength S ↔ HasFiniteIntLength M) ∧ intLengthToInt S = intLengthToInt M := by
  have e := (LinearEquiv.ofEq _ _ h).trans (Submodule.topEquiv)
  exact ⟨hasFiniteIntLength_congr e, intLengthToInt_congr e⟩

noncomputable def alternatingLengthSum (A : ℕ → Type) [∀ k, AddCommGroup (A k)] (N : ℕ) : ℤ :=
  (Finset.range N).sum fun k => (-1 : ℤ) ^ k * intLengthToInt (A k)

theorem alternatingLengthSum_of_longExact (A B C : ℕ → Type) [∀ k, AddCommGroup (A k)] {iA : ∀ k, Module ℤ (A k)}
    [∀ k, AddCommGroup (B k)] {iB : ∀ k, Module ℤ (B k)}
    [∀ k, AddCommGroup (C k)] {iC : ∀ k, Module ℤ (C k)}
    (f : ∀ k, A k →ₗ[ℤ] B k) (g : ∀ k, B k →ₗ[ℤ] C k) (d : ∀ k, C (k + 1) →ₗ[ℤ] A k) (N : ℕ)
    (hfg : ∀ k, k < N → range (f k) = ker (g k))
    (hdf : ∀ k, k < N → range (d k) = ker (f k))
    (hgd : ∀ k, k + 1 < N → range (g (k + 1)) = ker (d k))
    (hg0 : 0 < N → Function.Surjective (g 0))
    (finA : ∀ k, k < N → HasFiniteIntLength (A k)) (finB : ∀ k, k < N → HasFiniteIntLength (B k))
    (finC : ∀ k, k ≤ N → HasFiniteIntLength (C k)) (hCN : intLengthToInt (C N) = 0) :
    alternatingLengthSum A N - alternatingLengthSum B N + alternatingLengthSum C N = 0 := by
  let e : ℕ → ℤ := fun k => match k with
    | 0 => 0
    | j + 1 => intLengthToInt (range (d j))
  have key : ∀ k, k < N → intLengthToInt (A k) - intLengthToInt (B k) + intLengthToInt (C k) = e k + e (k + 1) := by
    intro k hk
    have hA : intLengthToInt (A k) = intLengthToInt (range (f k)) + intLengthToInt (range (d k)) := by
      have h := (hasFiniteIntLength_and_intLengthToInt_ker_range (f k)).2 (finA k hk)
      rw [← (intLength_submodule_congr (hdf k hk)).2] at h
      linarith
    have hB : intLengthToInt (B k) = intLengthToInt (range (f k)) + intLengthToInt (range (g k)) := by
      have h := (hasFiniteIntLength_and_intLengthToInt_ker_range (g k)).2 (finB k hk)
      rw [← (intLength_submodule_congr (hfg k hk)).2] at h
      linarith
    have hC : intLengthToInt (C k) = intLengthToInt (range (g k)) + e k := by
      cases k with
      | zero =>
        have h := (intLength_of_eq_top (LinearMap.range_eq_top.2 (hg0 hk))).2
        simp only [e]; linarith
      | succ j =>
        have h := (hasFiniteIntLength_and_intLengthToInt_ker_range (d j)).2 (finC (j + 1) hk.le)
        rw [← (intLength_submodule_congr (hgd j hk)).2] at h
        simp only [e]; linarith
    simp only [e] at hC ⊢
    linarith
  have hsum : alternatingLengthSum A N - alternatingLengthSum B N + alternatingLengthSum C N =
      (Finset.range N).sum (fun k => (-1 : ℤ) ^ k * e k - (-1 : ℤ) ^ (k + 1) * e (k + 1)) := by
    simp only [alternatingLengthSum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [pow_succ, ← mul_sub, ← mul_add, key k (Finset.mem_range.1 hk)]
    ring
  rw [hsum, Finset.sum_range_sub']
  cases N with
  | zero => simp [e]
  | succ j =>
    have h := (hasFiniteIntLength_and_intLengthToInt_ker_range (d j)).2 (finC (j + 1) le_rfl)
    have h1 : 0 ≤ intLengthToInt (ker (d j)) := intLengthToInt_nonneg
    have h2 : 0 ≤ intLengthToInt (range (d j)) := intLengthToInt_nonneg
    have h0 : intLengthToInt (range (d j)) = 0 := by linarith
    simp [e, h0]

theorem alternatingLengthSum_modTwo_eq_sum_finrank (Hc Hd : ℕ → Type) [∀ k, AddCommGroup (Hc k)] {iC : ∀ k, Module ℤ (Hc k)}
    [∀ k, AddCommGroup (Hd k)] {iD : ∀ k, Module ℤ (Hd k)}
    (r : ∀ k, Hc k →ₗ[ℤ] Hd k) (δ : ∀ k, Hd (k + 1) →ₗ[ℤ] Hc k)
    (h1 : ∀ k, range (mulTwo (Hc k)) = ker (r k))
    (h2 : ∀ k, range (r (k + 1)) = ker (δ k))
    (h3 : ∀ k, range (δ k) = ker (mulTwo (Hc k)))
    (h0 : Function.Surjective (r 0))
    (hfin : ∀ k, Module.Finite ℤ (Hc k)) (d : ℕ) (hz : ∀ k, d < k → Subsingleton (Hc k)) :
    (∀ k, HasFiniteIntLength (Hd k)) ∧ (∀ k, d + 1 < k → intLengthToInt (Hd k) = 0) ∧
      ∀ N, d + 1 < N → alternatingLengthSum Hd N =
        (Finset.range N).sum fun k => (-1 : ℤ) ^ k * (finrank ℤ (Hc k) : ℤ) := by
  have hK := fun k => intLength_quotient_mulTwo_eq_finrank_add_ker (Hc k)
  have hr : ∀ k, HasFiniteIntLength (range (r k)) ∧ intLengthToInt (range (r k)) = intLengthToInt (Hc k ⧸ range (mulTwo (Hc k))) := by
    intro k
    have e := (Submodule.quotEquivOfEq _ _ (h1 k)).trans (r k).quotKerEquivRange
    exact ⟨(hasFiniteIntLength_congr e).1 (hK k).2.1, (intLengthToInt_congr e).symm⟩
  have hD0 : HasFiniteIntLength (Hd 0) ∧ intLengthToInt (Hd 0) = intLengthToInt (Hc 0 ⧸ range (mulTwo (Hc 0))) := by
    have h := intLength_of_eq_top (LinearMap.range_eq_top.2 h0)
    exact ⟨h.1.1 (hr 0).1, by rw [← h.2, (hr 0).2]⟩
  have hlen_succ : ∀ j, HasFiniteIntLength (Hd (j + 1)) ∧ intLengthToInt (Hd (j + 1)) = intLengthToInt (Hc (j + 1) ⧸ range (mulTwo (Hc (j + 1)))) +
      intLengthToInt (ker (mulTwo (Hc j))) := by
    intro j
    · have h := hasFiniteIntLength_and_intLengthToInt_ker_range (δ j)
      have ea := intLength_submodule_congr (h2 j)
      have eb := intLength_submodule_congr (h3 j)
      have hfl : HasFiniteIntLength (Hd (j + 1)) := h.1.2 ⟨ea.1.1 (hr (j + 1)).1, eb.1.2 (hK j).1⟩
      refine ⟨hfl, ?_⟩
      rw [h.2 hfl, ← ea.2, (hr (j + 1)).2, eb.2]
  have hsub0 : ∀ k, d < k → intLengthToInt (ker (mulTwo (Hc k))) = 0 ∧ (finrank ℤ (Hc k) : ℤ) = 0 := by
    intro k hk
    haveI := hz k hk
    exact ⟨(intLength_of_subsingleton _).2, by simp [Module.finrank_zero_of_subsingleton]⟩
  refine ⟨fun k => ?_, fun k hk => ?_, fun N hN => ?_⟩
  · cases k with
    | zero => exact hD0.1
    | succ j => exact (hlen_succ j).1
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [(hlen_succ j).2, (hK (j + 1)).2.2, (hsub0 (j + 1) (by omega)).1, (hsub0 (j + 1) (by omega)).2,
      (hsub0 j (by omega)).1]
    simp
  · have ind : ∀ n, alternatingLengthSum Hd (n + 1) =
        (Finset.range (n + 1)).sum (fun k => (-1 : ℤ) ^ k * (finrank ℤ (Hc k) : ℤ)) +
          (-1 : ℤ) ^ n * intLengthToInt (ker (mulTwo (Hc n))) := by
      intro n
      induction n with
      | zero =>
        simp only [alternatingLengthSum, zero_add, Finset.sum_range_one, pow_zero, one_mul]
        rw [hD0.2, (hK 0).2.2]
      | succ n ih =>
        rw [alternatingLengthSum, Finset.sum_range_succ, ← alternatingLengthSum, ih, Finset.sum_range_succ (n := n + 1),
          (hlen_succ n).2, (hK (n + 1)).2.2]
        ring
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [ind n, (hsub0 n (by omega)).1]; ring

end
end DoubleCoverTransfer
end FourManifoldQuotient
