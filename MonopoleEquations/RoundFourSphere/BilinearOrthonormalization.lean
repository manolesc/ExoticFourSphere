import Mathlib
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BilinearOrthonormalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def orthonormalize (b : E →L[ℝ] E →L[ℝ] ℝ) (v : ℕ → E) : ℕ → E
  | k =>
    let u := v k - ∑ j : Fin k, b (v k) (orthonormalize b v j) • orthonormalize b v j
    (√(b u u))⁻¹ • u
decreasing_by exact j.2

noncomputable def orthonormalizeUnnormalized (b : E →L[ℝ] E →L[ℝ] ℝ) (v : ℕ → E) (k : ℕ) : E :=
  v k - ∑ j : Fin k, b (v k) (orthonormalize b v j) • orthonormalize b v j

theorem orthonormalize_eq (b : E →L[ℝ] E →L[ℝ] ℝ) (v : ℕ → E) (k : ℕ) :
    orthonormalize b v k = (√(b (orthonormalizeUnnormalized b v k) (orthonormalizeUnnormalized b v k)))⁻¹ • orthonormalizeUnnormalized b v k := by
  rw [orthonormalize]; rfl

theorem orthonormalize_mem (b : E →L[ℝ] E →L[ℝ] ℝ) (v : ℕ → E) (S : Submodule ℝ E) (hv : ∀ k, v k ∈ S) :
    ∀ k, orthonormalize b v k ∈ S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [orthonormalize_eq]
    refine S.smul_mem _ (S.sub_mem (hv k) (S.sum_mem fun j _ => S.smul_mem _ (ih j j.2)))

theorem apply_orthonormalizeUnnormalized (b : E →L[ℝ] E →L[ℝ] ℝ) (v : ℕ → E) (k : ℕ) (w : E) :
    b (orthonormalizeUnnormalized b v k) w = b (v k) w - ∑ j : Fin k, b (v k) (orthonormalize b v j) * b (orthonormalize b v j) w := by
  simp [orthonormalizeUnnormalized, map_sub, map_sum, map_smul]

theorem orthonormalize_orthogonal_of_lt_and_self_eq_one (b : E →L[ℝ] E →L[ℝ] ℝ) (hb : ∀ u w, b u w = b w u) (v : ℕ → E) (n : ℕ)
    (hpos : ∀ k < n, 0 < b (orthonormalizeUnnormalized b v k) (orthonormalizeUnnormalized b v k)) :
    ∀ k < n, (∀ j < k, b (orthonormalize b v k) (orthonormalize b v j) = 0) ∧ b (orthonormalize b v k) (orthonormalize b v k) = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hδ : ∀ i < k, ∀ j < k, b (orthonormalize b v i) (orthonormalize b v j) = if i = j then 1 else 0 := by
      intro i hi j hj
      rcases lt_trichotomy i j with h | rfl | h
      · rw [hb, (ih j hj (by omega)).1 i h, if_neg (by omega)]
      · rw [(ih i hi (by omega)).2, if_pos rfl]
      · rw [(ih i hi (by omega)).1 j h, if_neg (by omega)]
    have hp := hpos k hk
    set p := b (orthonormalizeUnnormalized b v k) (orthonormalizeUnnormalized b v k)
    have hs : (√p) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    refine ⟨fun j hj => ?_, ?_⟩
    · have h1 : b (orthonormalizeUnnormalized b v k) (orthonormalize b v j) = 0 := by
        rw [apply_orthonormalizeUnnormalized]
        have : ∑ i : Fin k, b (v k) (orthonormalize b v i) * b (orthonormalize b v i) (orthonormalize b v j) = b (v k) (orthonormalize b v j) := by
          rw [Finset.sum_eq_single ⟨j, hj⟩]
          · rw [hδ j hj j hj, if_pos rfl, mul_one]
          · intro i _ hi
            rw [hδ i i.2 j hj, if_neg, mul_zero]
            intro h; exact hi (Fin.ext h)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [this, sub_self]
      rw [orthonormalize_eq b v k, map_smul, ContinuousLinearMap.smul_apply, h1, smul_zero]
    · have e : ∀ c : ℝ, b (c • orthonormalizeUnnormalized b v k) (c • orthonormalizeUnnormalized b v k) = c * (c * p) := by
        intro c; simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, p]
      rw [orthonormalize_eq b v k, e]
      have : (√p)⁻¹ * ((√p)⁻¹ * p) = p / (√p * √p) := by field_simp
      rw [this, Real.mul_self_sqrt hp.le, div_self hp.ne']

theorem apply_orthonormalize_eq_ite (b : E →L[ℝ] E →L[ℝ] ℝ) (hb : ∀ u w, b u w = b w u) (v : ℕ → E) (n : ℕ)
    (hpos : ∀ k < n, 0 < b (orthonormalizeUnnormalized b v k) (orthonormalizeUnnormalized b v k)) :
    ∀ i < n, ∀ j < n, b (orthonormalize b v i) (orthonormalize b v j) = if i = j then 1 else 0 := by
  have h := orthonormalize_orthogonal_of_lt_and_self_eq_one b hb v n hpos
  intro i hi j hj
  rcases lt_trichotomy i j with h' | rfl | h'
  · rw [hb, (h j hj).1 i h', if_neg (by omega)]
  · rw [(h i hi).2, if_pos rfl]
  · rw [(h i hi).1 j h', if_neg (by omega)]

theorem mem_span_orthonormalize (b : E →L[ℝ] E →L[ℝ] ℝ) (v : ℕ → E) (n : ℕ)
    (hpos : ∀ k < n, 0 < b (orthonormalizeUnnormalized b v k) (orthonormalizeUnnormalized b v k)) :
    ∀ k < n, v k ∈ Submodule.span ℝ (range fun i : Fin n => orthonormalize b v i) := by
  intro k hk
  set S := Submodule.span ℝ (range fun i : Fin n => orthonormalize b v i)
  have hmem : ∀ i < n, orthonormalize b v i ∈ S := fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hp := hpos k hk
  have hs : (√(b (orthonormalizeUnnormalized b v k) (orthonormalizeUnnormalized b v k))) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hu : orthonormalizeUnnormalized b v k = √(b (orthonormalizeUnnormalized b v k) (orthonormalizeUnnormalized b v k)) • orthonormalize b v k := by
    rw [orthonormalize_eq, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have : v k = orthonormalizeUnnormalized b v k + ∑ j : Fin k, b (v k) (orthonormalize b v j) • orthonormalize b v j := by
    simp [orthonormalizeUnnormalized]
  rw [this, hu]
  exact S.add_mem (S.smul_mem _ (hmem k hk))
    (S.sum_mem fun j _ => S.smul_mem _ (hmem j (by omega)))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffAt_orthonormalize_of_orthonormal (b : E →L[ℝ] E →L[ℝ] ℝ) (V : X → ℕ → E) (n : ℕ) (x₀ : X)
    (hV : ∀ k < n, ContDiffAt ℝ 1 (fun x => V x k) x₀)
    (h0 : ∀ i < n, ∀ j < n, b (V x₀ i) (V x₀ j) = if i = j then 1 else 0) :
    ∀ k < n, ContDiffAt ℝ 1 (fun x => orthonormalize b (V x) k) x₀ ∧ orthonormalize b (V x₀) k = V x₀ k ∧
      orthonormalizeUnnormalized b (V x₀) k = V x₀ k ∧ ContDiffAt ℝ 1 (fun x => orthonormalizeUnnormalized b (V x) k) x₀ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hgu0 : orthonormalizeUnnormalized b (V x₀) k = V x₀ k := by
      rw [orthonormalizeUnnormalized]
      have : ∑ j : Fin k, b (V x₀ k) (orthonormalize b (V x₀) j) • orthonormalize b (V x₀) j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [(ih j j.2 (by omega)).2.1, h0 k hk j (by omega), if_neg (by omega), zero_smul]
      rw [this, sub_zero]
    have hu : ContDiffAt ℝ 1 (fun x => orthonormalizeUnnormalized b (V x) k) x₀ := by
      simp only [orthonormalizeUnnormalized]
      refine (hV k hk).sub (ContDiffAt.sum fun j _ => ?_)
      have hj := (ih j j.2 (by omega)).1
      exact ((b.contDiff.contDiffAt.comp x₀ (hV k hk)).clm_apply hj).smul hj
    have hp : b (orthonormalizeUnnormalized b (V x₀) k) (orthonormalizeUnnormalized b (V x₀) k) = 1 := by
      rw [hgu0, h0 k hk k hk, if_pos rfl]
    have hq : ContDiffAt ℝ 1 (fun x => b (orthonormalizeUnnormalized b (V x) k) (orthonormalizeUnnormalized b (V x) k)) x₀ :=
      (b.contDiff.contDiffAt.comp x₀ hu).clm_apply hu
    refine ⟨?_, ?_, hgu0, hu⟩
    · simp only [orthonormalize_eq]
      refine ((hq.sqrt (by rw [hp]; norm_num)).inv ?_).smul hu
      simp [hp]
    · rw [orthonormalize_eq, hp, hgu0]; simp

end BilinearOrthonormalization
end MonopoleEquations
