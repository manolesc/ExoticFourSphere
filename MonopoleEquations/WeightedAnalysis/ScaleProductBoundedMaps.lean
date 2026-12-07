import MonopoleEquations.WeightedAnalysis.ScaleProductNorms
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaleProduct
open InnerProductScale
variable {S S' R R' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup R] [Module ℝ R] [AddCommGroup R'] [Module ℝ R']

theorem mul_add_mul_le_abs_add_mul {a b N C1 C2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haN : a ≤ N) (hbN : b ≤ N) :
    C1 * a + C2 * b ≤ (|C1| + |C2|) * N := by
  have h1 : C1 * a ≤ |C1| * N :=
    (mul_le_mul_of_nonneg_right (le_abs_self C1) ha).trans (mul_le_mul_of_nonneg_left haN (abs_nonneg _))
  have h2 : C2 * b ≤ |C2| * N :=
    (mul_le_mul_of_nonneg_right (le_abs_self C2) hb).trans (mul_le_mul_of_nonneg_left hbN (abs_nonneg _))
  linarith

theorem eq_inl_fst_add_inr_snd (u : S × S') : u = (u.1, 0) + (0, u.2) := by simp

theorem prod_orthogonalSplitting (σ : InnerProductScale S) (τ : InnerProductScale S') :
    OrthogonalSplitting (σ.orthogonalProd τ) σ τ (LinearMap.fst ℝ S S') (LinearMap.snd ℝ S S') (LinearMap.inl ℝ S S')
      (LinearMap.inr ℝ S S') where
  isOrderZeroWithAdjoint_left := ⟨fun u v => by simp [prod_inner], fun k => ⟨1, fun u => by simp [prod_levelNorm_inl]⟩,
    fun k => ⟨1, fun u => by simpa using levelNorm_fst_le_prod σ τ k u⟩⟩
  isOrderZeroWithAdjoint_right := ⟨fun u v => by simp [prod_inner], fun k => ⟨1, fun u => by simp [prod_levelNorm_inr]⟩,
    fun k => ⟨1, fun u => by simpa using levelNorm_snd_le_prod σ τ k u⟩⟩
  incl_proj_add_incl_proj u := by simp
  proj_left_incl_left u := by simp
  proj_right_incl_right u := by simp
  proj_left_incl_right u := by simp
  proj_right_incl_left u := by simp

theorem isBoundedLinear_prod_of_inl_inr (σ : InnerProductScale S) (τ : InnerProductScale S') (ρ : InnerProductScale R) (j k : ℕ) (P : (S × S') →ₗ[ℝ] R)
    (h1 : σ.IsBoundedLinear ρ j k (P ∘ₗ LinearMap.inl ℝ S S')) (h2 : τ.IsBoundedLinear ρ j k (P ∘ₗ LinearMap.inr ℝ S S')) :
    (σ.orthogonalProd τ).IsBoundedLinear ρ j k P := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨|C1| + |C2|, fun u => ?_⟩
  have e : P u = P (u.1, 0) + P (0, u.2) := by rw [← map_add, ← eq_inl_fst_add_inr_snd]
  have a := hC1 u.1
  have b := hC2 u.2
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply] at a b
  rw [e]
  refine (levelNorm_add_le ρ k _ _).trans ((add_le_add a b).trans ?_)
  exact mul_add_mul_le_abs_add_mul (levelNorm_nonneg _ _ _) (levelNorm_nonneg _ _ _) (levelNorm_fst_le_prod σ τ j u) (levelNorm_snd_le_prod σ τ j u)

theorem isBoundedLinear_into_prod_of_fst_snd (σ : InnerProductScale S) (τ : InnerProductScale S') (ρ : InnerProductScale R) (j k : ℕ) (P : R →ₗ[ℝ] S × S')
    (h1 : ρ.IsBoundedLinear σ j k (LinearMap.fst ℝ S S' ∘ₗ P)) (h2 : ρ.IsBoundedLinear τ j k (LinearMap.snd ℝ S S' ∘ₗ P)) :
    ρ.IsBoundedLinear (σ.orthogonalProd τ) j k P := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨|C1| + |C2|, fun u => ?_⟩
  have a := hC1 u
  have b := hC2 u
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply] at a b
  refine (prod_levelNorm_le_add σ τ k _).trans ((add_le_add a b).trans ?_)
  exact mul_add_mul_le_abs_add_mul (levelNorm_nonneg _ _ _) (levelNorm_nonneg _ _ _) le_rfl le_rfl

theorem isBoundedBilinear_prod_left (σ : InnerProductScale S) (τ : InnerProductScale S') (ρ : InnerProductScale R) (ρ' : InnerProductScale R') (i j k : ℕ)
    (Q : (S × S') →ₗ[ℝ] R →ₗ[ℝ] R')
    (h1 : σ.IsBoundedBilinear ρ ρ' i j k (Q ∘ₗ LinearMap.inl ℝ S S'))
    (h2 : τ.IsBoundedBilinear ρ ρ' i j k (Q ∘ₗ LinearMap.inr ℝ S S')) :
    (σ.orthogonalProd τ).IsBoundedBilinear ρ ρ' i j k Q := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨|C1| + |C2|, fun u v => ?_⟩
  have e : Q u v = Q (u.1, 0) v + Q (0, u.2) v := by rw [← LinearMap.add_apply, ← map_add, ← eq_inl_fst_add_inr_snd]
  have a := hC1 u.1 v
  have b := hC2 u.2 v
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply] at a b
  rw [e]
  refine (levelNorm_add_le ρ' k _ _).trans ((add_le_add a b).trans ?_)
  have c := mul_add_mul_le_abs_add_mul (C1 := C1) (C2 := C2) (levelNorm_nonneg _ _ _) (levelNorm_nonneg _ _ _)
    (levelNorm_fst_le_prod σ τ i u) (levelNorm_snd_le_prod σ τ i u)
  have := mul_le_mul_of_nonneg_right c (levelNorm_nonneg ρ j v)
  linarith

theorem isBoundedBilinear_prod_mid (σ : InnerProductScale S) (τ : InnerProductScale S') (ρ : InnerProductScale R) (ρ' : InnerProductScale R') (i j k : ℕ)
    (Q : R →ₗ[ℝ] (S × S') →ₗ[ℝ] R')
    (h1 : σ.IsBoundedBilinear ρ ρ' j i k (Q.flip ∘ₗ LinearMap.inl ℝ S S'))
    (h2 : τ.IsBoundedBilinear ρ ρ' j i k (Q.flip ∘ₗ LinearMap.inr ℝ S S')) :
    ρ.IsBoundedBilinear (σ.orthogonalProd τ) ρ' i j k Q := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨|C1| + |C2|, fun v u => ?_⟩
  have e : Q v u = Q v (u.1, 0) + Q v (0, u.2) := by rw [← map_add, ← eq_inl_fst_add_inr_snd]
  have a := hC1 u.1 v
  have b := hC2 u.2 v
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.flip_apply] at a b
  rw [e]
  refine (levelNorm_add_le ρ' k _ _).trans ((add_le_add a b).trans ?_)
  have c := mul_add_mul_le_abs_add_mul (C1 := C1) (C2 := C2) (levelNorm_nonneg _ _ _) (levelNorm_nonneg _ _ _)
    (levelNorm_fst_le_prod σ τ j u) (levelNorm_snd_le_prod σ τ j u)
  have := mul_le_mul_of_nonneg_right c (levelNorm_nonneg ρ i v)
  nlinarith [levelNorm_nonneg ρ i v]

theorem isBoundedBilinear_prod_right (σ : InnerProductScale S) (τ : InnerProductScale S') (ρ : InnerProductScale R) (ρ' : InnerProductScale R') (i j k : ℕ)
    (Q : R →ₗ[ℝ] R' →ₗ[ℝ] S × S')
    (h1 : ρ.IsBoundedBilinear ρ' σ i j k (Q.compr₂ (LinearMap.fst ℝ S S')))
    (h2 : ρ.IsBoundedBilinear ρ' τ i j k (Q.compr₂ (LinearMap.snd ℝ S S'))) :
    ρ.IsBoundedBilinear ρ' (σ.orthogonalProd τ) i j k Q := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨|C1| + |C2|, fun v w => ?_⟩
  have a := hC1 v w
  have b := hC2 v w
  simp only [LinearMap.compr₂_apply, LinearMap.fst_apply, LinearMap.snd_apply] at a b
  refine (prod_levelNorm_le_add σ τ k _).trans ((add_le_add a b).trans ?_)
  have c := mul_add_mul_le_abs_add_mul (C1 := C1) (C2 := C2) (levelNorm_nonneg ρ i v) (levelNorm_nonneg ρ i v) le_rfl le_rfl
  have := mul_le_mul_of_nonneg_right c (levelNorm_nonneg ρ' j w)
  nlinarith [levelNorm_nonneg ρ' j w]

end ScaleProduct
end MonopoleEquations
