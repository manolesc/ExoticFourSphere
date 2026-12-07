import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
noncomputable section
namespace MonopoleEquations
namespace ScaleBilinearBounds
open InnerProductScale
variable {S S' S'' R R' R'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [AddCommGroup R] [Module ℝ R] [AddCommGroup R'] [Module ℝ R']
  [AddCommGroup R''] [Module ℝ R'']

theorem scaleNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_mono (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (Real.sqrt_le_sqrt (σ.inner_self_le_succ j u))

theorem levelNorm_eq_norm (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.levelNorm k u = ‖(show σ.Level k from u)‖ := rfl

theorem levelNorm_add_le (σ : InnerProductScale S) (k : ℕ) (u v : S) : σ.levelNorm k (u + v) ≤ σ.levelNorm k u + σ.levelNorm k v :=
  norm_add_le (show σ.Level k from u) (show σ.Level k from v)

theorem levelNorm_smul (σ : InnerProductScale S) (k : ℕ) (c : ℝ) (u : S) : σ.levelNorm k (c • u) = |c| * σ.levelNorm k u :=
  norm_smul (α := ℝ) (β := σ.Level k) c u

theorem levelNorm_zero (σ : InnerProductScale S) (k : ℕ) : σ.levelNorm k (0 : S) = 0 := by
  simp [InnerProductScale.levelNorm]

theorem exists_nonneg_bound_of_isBoundedLinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P) :
    ∃ C, 0 ≤ C ∧ ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, fun u => (hC u).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (scaleNorm_nonneg σ j u)

theorem exists_nonneg_bound_of_isBoundedBilinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) :
    ∃ C, 0 ≤ C ∧ ∀ u v, σ''.levelNorm k (Q u v) ≤ C * σ.levelNorm i u * σ'.levelNorm j v := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, fun u v => (hC u v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (scaleNorm_nonneg σ i u)) (scaleNorm_nonneg σ' j v)

theorem isBoundedBilinear_zero (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ) :
    σ.IsBoundedBilinear σ' σ'' i j k 0 :=
  ⟨0, fun u v => by simp [levelNorm_zero]⟩

theorem isBoundedBilinear_flip {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) : σ'.IsBoundedBilinear σ σ'' j i k Q.flip := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun v u => ?_⟩
  have := hC u v
  simp only [LinearMap.flip_apply]
  linarith [mul_right_comm C (σ.levelNorm i u) (σ'.levelNorm j v)]

theorem isBoundedLinear_apply_of_isBoundedBilinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) : σ'.IsBoundedLinear σ'' j k (Q u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * σ.levelNorm i u, hC u⟩

theorem isBoundedBilinear_mono {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k i' j' k' : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (hi : i ≤ i') (hj : j ≤ j')
    (hk : k' ≤ k) : σ.IsBoundedBilinear σ' σ'' i' j' k' Q := by
  obtain ⟨C, h0, hC⟩ := exists_nonneg_bound_of_isBoundedBilinear h
  refine ⟨C, fun u v => ((levelNorm_mono σ'' hk _).trans (hC u v)).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (levelNorm_mono σ hi u) h0) (levelNorm_mono σ' hj v)
    (scaleNorm_nonneg σ' j v) (mul_nonneg h0 (scaleNorm_nonneg σ i' u))

theorem isBoundedBilinear_add_smul {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q Q' : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (h' : σ.IsBoundedBilinear σ' σ'' i j k Q')
    (c : ℝ) : σ.IsBoundedBilinear σ' σ'' i j k (Q + c • Q') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + |c| * C', fun u v => ?_⟩
  have e : (Q + c • Q') u v = Q u v + c • Q' u v := by simp
  rw [e]
  have h1 := levelNorm_add_le σ'' k (Q u v) (c • Q' u v)
  rw [levelNorm_smul] at h1
  have h2 := mul_le_mul_of_nonneg_left (hC' u v) (abs_nonneg c)
  have h3 := hC u v
  calc _ ≤ _ := h1
    _ ≤ C * σ.levelNorm i u * σ'.levelNorm j v + |c| * (C' * σ.levelNorm i u * σ'.levelNorm j v) := add_le_add h3 h2
    _ = _ := by ring

theorem isBoundedBilinear_comp {τ : InnerProductScale R} {τ' : InnerProductScale R'} {τ'' : InnerProductScale R''} {σ : InnerProductScale S} {σ' : InnerProductScale S'}
    {σ'' : InnerProductScale S''} {i j k : ℕ} {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} {a : R →ₗ[ℝ] S} {b : R' →ₗ[ℝ] S'}
    {c : S'' →ₗ[ℝ] R''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (ha : τ.IsBoundedLinear σ i i a) (hb : τ'.IsBoundedLinear σ' j j b)
    (hc : σ''.IsBoundedLinear τ'' k k c) : τ.IsBoundedBilinear τ' τ'' i j k ((Q.compl₁₂ a b).compr₂ c) := by
  obtain ⟨C, h0, hC⟩ := exists_nonneg_bound_of_isBoundedBilinear h
  obtain ⟨A, a0, hA⟩ := exists_nonneg_bound_of_isBoundedLinear ha
  obtain ⟨B, b0, hB⟩ := exists_nonneg_bound_of_isBoundedLinear hb
  obtain ⟨D, d0, hD⟩ := exists_nonneg_bound_of_isBoundedLinear hc
  refine ⟨D * C * A * B, fun u v => ?_⟩
  have e : ((Q.compl₁₂ a b).compr₂ c) u v = c (Q (a u) (b v)) := by simp
  rw [e]
  have h1 := hC (a u) (b v)
  have h2 : C * σ.levelNorm i (a u) * σ'.levelNorm j (b v) ≤ C * (A * τ.levelNorm i u) * (B * τ'.levelNorm j v) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hA u) h0) (hB v) (scaleNorm_nonneg σ' j _)
      (mul_nonneg h0 (mul_nonneg a0 (scaleNorm_nonneg τ i u)))
  calc _ ≤ _ := hD _
    _ ≤ D * (C * (A * τ.levelNorm i u) * (B * τ'.levelNorm j v)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) d0
    _ = _ := by ring

theorem isTameBilinear_zero (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') : σ.IsTameBilinear σ' σ'' 0 :=
  fun _ _ _ _ => ⟨isBoundedBilinear_zero _ _ _ _ _ _, isBoundedBilinear_zero _ _ _ _ _ _⟩

theorem isTameBilinear_flip {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''}
    (h : σ.IsTameBilinear σ' σ'' Q) : σ'.IsTameBilinear σ σ'' Q.flip :=
  fun m j hm hj => ⟨isBoundedBilinear_flip (h m j hm hj).2, isBoundedBilinear_flip (h m j hm hj).1⟩

theorem isOrderZero_apply_of_isTameBilinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''}
    (h : σ.IsTameBilinear σ' σ'' Q) (u : S) : σ'.IsBoundedOfDegreeZero σ'' (Q u) :=
  fun k => isBoundedLinear_apply_of_isBoundedBilinear (h (max 7 k) k (le_max_left _ _) (le_max_right _ _)).1 u

theorem isTameBilinear_add_smul {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {Q Q' : S →ₗ[ℝ] S' →ₗ[ℝ] S''}
    (h : σ.IsTameBilinear σ' σ'' Q) (h' : σ.IsTameBilinear σ' σ'' Q') (c : ℝ) : σ.IsTameBilinear σ' σ'' (Q + c • Q') :=
  fun m j hm hj => ⟨isBoundedBilinear_add_smul (h m j hm hj).1 (h' m j hm hj).1 c,
    isBoundedBilinear_add_smul (h m j hm hj).2 (h' m j hm hj).2 c⟩

theorem isTameBilinear_comp {τ : InnerProductScale R} {τ' : InnerProductScale R'} {τ'' : InnerProductScale R''} {σ : InnerProductScale S} {σ' : InnerProductScale S'}
    {σ'' : InnerProductScale S''} {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} {a : R →ₗ[ℝ] S} {b : R' →ₗ[ℝ] S'}
    {c : S'' →ₗ[ℝ] R''} (h : σ.IsTameBilinear σ' σ'' Q) (ha : τ.IsBoundedOfDegreeZero σ a) (hb : τ'.IsBoundedOfDegreeZero σ' b)
    (hc : σ''.IsBoundedOfDegreeZero τ'' c) : τ.IsTameBilinear τ' τ'' ((Q.compl₁₂ a b).compr₂ c) :=
  fun m j hm hj => ⟨isBoundedBilinear_comp (h m j hm hj).1 (ha m) (hb j) (hc j),
    isBoundedBilinear_comp (h m j hm hj).2 (ha j) (hb m) (hc j)⟩

end ScaleBilinearBounds
open ScaleBilinearBounds

theorem boundedBilinearLaws : BoundedBilinearLaws := by
  intro S _ _ σ S' _ _ σ' S'' _ _ σ''
  refine ⟨isTameBilinear_zero σ σ' σ'', fun Q => ⟨fun i j k h => ⟨isBoundedBilinear_flip h, isBoundedLinear_apply_of_isBoundedBilinear h,
    fun i' j' k' hi hj hk => isBoundedBilinear_mono h hi hj hk, fun Q' c h' => isBoundedBilinear_add_smul h h' c⟩,
    fun h => ⟨isTameBilinear_flip h, isOrderZero_apply_of_isTameBilinear h, isOrderZero_apply_of_isTameBilinear (isTameBilinear_flip h), fun Q' c h' => isTameBilinear_add_smul h h' c, ?_⟩⟩⟩
  intro R _ _ τ R' _ _ τ' R'' _ _ τ'' a b c ha hb hc
  exact isTameBilinear_comp h ha hb hc

instance instFactBoundedBilinearLaws : Fact BoundedBilinearLaws := ⟨boundedBilinearLaws⟩

end MonopoleEquations
