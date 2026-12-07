import MonopoleEquations.BubblingCompactness.CovariantJetNormSqComparison
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace PointwiseCovariantJetEstimates

theorem exists_mul_pow_mul_pow_le (k : ℕ) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t T h : ℝ, 0 ≤ t → t ≤ T → T ^ (2 * k + 6) ≤ t ^ (2 * k + 6) + h →
      M * (t ^ (k + 2) * T ^ (k + 4)) ≤ ε * h + C * t ^ (2 * k + 6) := by
  set θ := min 1 (ε / (M + 1)) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (div_pos hε (by linarith))
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hMθ : M * θ ≤ ε := by
    have h1 : θ ≤ ε / (M + 1) := min_le_right _ _
    have h2 : M * (ε / (M + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hM).trans h2
  refine ⟨M + M / θ ^ (k + 4), by positivity, fun t T h ht htT hTh => ?_⟩
  have hT : 0 ≤ T := ht.trans htT
  have hh : 0 ≤ h := by nlinarith [pow_le_pow_left₀ ht htT (2 * k + 6)]
  have hX : 0 ≤ M / θ ^ (k + 4) * t ^ (2 * k + 6) := by positivity
  have hsplit : (M + M / θ ^ (k + 4)) * t ^ (2 * k + 6) =
      M * t ^ (2 * k + 6) + M / θ ^ (k + 4) * t ^ (2 * k + 6) := by ring
  rcases le_or_gt t (θ * T) with h1 | h1
  · have e1 : t ^ (k + 2) ≤ θ * T ^ (k + 2) := by
      calc t ^ (k + 2) ≤ (θ * T) ^ (k + 2) := pow_le_pow_left₀ ht h1 _
        _ = θ ^ (k + 2) * T ^ (k + 2) := mul_pow _ _ _
        _ ≤ θ * T ^ (k + 2) := mul_le_mul_of_nonneg_right
            (pow_le_of_le_one hθ0.le hθ1 (by omega)) (pow_nonneg hT _)
    have e2 : t ^ (k + 2) * T ^ (k + 4) ≤ θ * (t ^ (2 * k + 6) + h) := by
      calc _ ≤ θ * T ^ (k + 2) * T ^ (k + 4) := mul_le_mul_of_nonneg_right e1 (pow_nonneg hT _)
        _ = θ * T ^ (2 * k + 6) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hTh hθ0.le
    have e3 : M * θ ≤ M := mul_le_of_le_one_right hM hθ1
    have e4 := mul_le_mul_of_nonneg_left e2 hM
    have e5 := mul_le_mul_of_nonneg_right e3 (pow_nonneg ht (2 * k + 6))
    have e6 := mul_le_mul_of_nonneg_right hMθ hh
    nlinarith
  · have e1 : T ≤ t / θ := by rw [le_div_iff₀ hθ0]; linarith [mul_comm θ T]
    have e2 : T ^ (k + 4) ≤ t ^ (k + 4) / θ ^ (k + 4) := by
      rw [← div_pow]; exact pow_le_pow_left₀ hT e1 _
    have e3 : M * (t ^ (k + 2) * T ^ (k + 4)) ≤ M * (t ^ (k + 2) * (t ^ (k + 4) / θ ^ (k + 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (pow_nonneg ht _)) hM
    have e4 : M * (t ^ (k + 2) * (t ^ (k + 4) / θ ^ (k + 4))) =
        M / θ ^ (k + 4) * t ^ (2 * k + 6) := by
      field_simp; ring
    nlinarith [mul_nonneg hε.le hh, mul_nonneg hM (pow_nonneg ht (2 * k + 6))]

theorem exists_nonneg_forall_of_mono {α : Type*} [Fintype α] (p : α → ℝ → Prop)
    (mono : ∀ a c c', c ≤ c' → p a c → p a c') (h : ∀ a, ∃ c, p a c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, p a C := by
  choose c hc using h
  refine ⟨∑ a, |c a|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun a => mono a _ _ ?_ (hc a)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |c a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a))

theorem neg_le_sum_inner_of_norm_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {m : ℕ}
    (v w : (Fin m → Fin 4) → W) {a b : ℝ} (ha : 0 ≤ a) (hv : ∀ I, ‖v I‖ ≤ a)
    (hw : ∀ I, ‖w I‖ ≤ b) : -(4 ^ m * (a * b)) ≤ ∑ I, ⟪v I, w I⟫ := by
  have h : ∀ I, -(a * b) ≤ ⟪v I, w I⟫ := fun I => by
    have h1 := abs_real_inner_le_norm (v I) (w I)
    have h2 : ‖v I‖ * ‖w I‖ ≤ a * b := mul_le_mul (hv I) (hw I) (norm_nonneg _) ha
    linarith [neg_abs_le (⟪v I, w I⟫)]
  calc -(4 ^ m * (a * b)) = ∑ _I : Fin m → Fin 4, -(a * b) := by simp
    _ ≤ _ := Finset.sum_le_sum fun I _ => h I

theorem exists_ge_pow_le_pow_add (t h : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) (n : ℕ) (hn : n ≠ 0) :
    ∃ T, t ≤ T ∧ h ≤ T ^ n ∧ T ^ n ≤ t ^ n + h := by
  have e : (h ^ ((n : ℝ)⁻¹)) ^ n = h := Real.rpow_inv_natCast_pow hh hn
  refine ⟨max t (h ^ ((n : ℝ)⁻¹)), le_max_left _ _, ?_, ?_⟩
  · calc h = _ := e.symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  · rcases le_total t (h ^ ((n : ℝ)⁻¹)) with h1 | h1
    · rw [max_eq_right h1, e]; linarith [pow_nonneg ht n]
    · rw [max_eq_left h1]; linarith

end PointwiseCovariantJetEstimates
end MonopoleEquations
