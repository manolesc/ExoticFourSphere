import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
import MonopoleEquations.NeckSplicingLimits.StabilizedOrthogonalComplement
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace StabilizedOperatorSplitting
open InnerProductScale

variable {Sp Sq : Type} [AddCommGroup Sp] [Module ℝ Sp] [AddCommGroup Sq] [Module ℝ Sq]

def productForm (σ' : InnerProductScale Sq) (N : ℕ) : (Sq × StandardInnerSpace N × StandardInnerSpace N) →ₗ[ℝ] (Sq × StandardInnerSpace N × StandardInnerSpace N) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => σ'.innerForm 0 x.1 y.1 + ⟪x.2.1, y.2.1⟫ + ⟪x.2.2, y.2.2⟫)
    (by intros; simp [inner_add_left]; ring) (by intros; simp [inner_smul_left]; ring)
    (by intros; simp [inner_add_right]; ring) (by intros; simp [inner_smul_right]; ring)

theorem productForm_apply (σ' : InnerProductScale Sq) (N : ℕ) (x y : Sq × StandardInnerSpace N × StandardInnerSpace N) :
    productForm σ' N x y = σ'.innerForm 0 x.1 y.1 + ⟪x.2.1, y.2.1⟫ + ⟪x.2.2, y.2.2⟫ := rfl

def productScale (σ' : InnerProductScale Sq) (N : ℕ) : InnerProductScale (Sq × StandardInnerSpace N × StandardInnerSpace N) where
  innerForm _ := productForm σ' N
  inner_symm _ u v := by simp only [productForm_apply, σ'.inner_symm 0 u.1, real_inner_comm]
  inner_zero_self_nonneg u := by
    rw [productForm_apply]
    exact add_nonneg (add_nonneg (σ'.inner_zero_self_nonneg _) real_inner_self_nonneg) real_inner_self_nonneg
  eq_zero_of_inner_self_eq_zero u h := by
    rw [productForm_apply] at h
    have h1 := σ'.inner_zero_self_nonneg u.1
    have h2 : 0 ≤ ⟪u.2.1, u.2.1⟫ := real_inner_self_nonneg
    have h3 : 0 ≤ ⟪u.2.2, u.2.2⟫ := real_inner_self_nonneg
    have e1 : σ'.innerForm 0 u.1 u.1 = 0 := by linarith
    have e2 : ⟪u.2.1, u.2.1⟫ = 0 := by linarith
    have e3 : ⟪u.2.2, u.2.2⟫ = 0 := by linarith
    rw [real_inner_self_eq_norm_sq] at e2 e3
    have := σ'.eq_zero_of_inner_self_eq_zero _ e1
    ext1
    · exact this
    · ext1
      · simpa using e2
      · simpa using e3
  inner_self_le_succ _ _ := le_rfl

def productLevelEquiv (σ' : InnerProductScale Sq) (N : ℕ) : (Sq × StandardInnerSpace N × StandardInnerSpace N) ≃ₗ[ℝ] (productScale σ' N).Level 0 := LinearEquiv.refl ℝ _

theorem inner_productLevelEquiv (σ' : InnerProductScale Sq) (N : ℕ) (x y : Sq × StandardInnerSpace N × StandardInnerSpace N) :
    ⟪productLevelEquiv σ' N x, productLevelEquiv σ' N y⟫ = σ'.innerForm 0 x.1 y.1 + ⟪x.2.1, y.2.1⟫ + ⟪x.2.2, y.2.2⟫ := rfl

def stabilizedOperator (σ : InnerProductScale Sp) (Dp : Sp →ₗ[ℝ] Sq) {N : ℕ} (w₁ w₂ : Fin N → Sp) : Sp →ₗ[ℝ] Sq × StandardInnerSpace N × StandardInnerSpace N where
  toFun u := (Dp u, WithLp.toLp 2 (fun i => -σ.innerForm 0 u (w₁ i)), WithLp.toLp 2 (fun i => -σ.innerForm 0 u (w₂ i)))
  map_add' u w := by
    ext1
    · simp
    · ext1 <;> ext i <;> simp <;> ring
  map_smul' c u := by
    ext1
    · simp
    · ext1 <;> ext i <;> simp

def stabilizedAdjointOperator (Dm : Sq →ₗ[ℝ] Sp) {N : ℕ} (w₁ w₂ : Fin N → Sp) (y : Sq × StandardInnerSpace N × StandardInnerSpace N) : Sp :=
  Dm y.1 - ∑ i, y.2.1 i • w₁ i - ∑ i, y.2.2 i • w₂ i

theorem exists_eq_add_of_isCompl_range {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {D : A →ₗ[ℝ] B} {K : Submodule ℝ B} (h : IsCompl (LinearMap.range D) K) (y : B) :
    ∃ u, ∃ k ∈ K, y = D u + k := by
  have hy : y ∈ LinearMap.range D ⊔ K := by rw [h.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ⟨u, rfl⟩, k, hk, e⟩ := Submodule.mem_sup.1 hy
  exact ⟨u, k, hk, e.symm⟩

theorem inner_stabilizedOperator_eq_stabilizedAdjointOperator (σ : InnerProductScale Sp) (σ' : InnerProductScale Sq) (Dp : Sp →ₗ[ℝ] Sq) (Dm : Sq →ₗ[ℝ] Sp)
    (adj : ∀ u v, σ'.innerForm 0 (Dp u) v = σ.innerForm 0 u (Dm v)) {N : ℕ} (w₁ w₂ : Fin N → Sp)
    (u : Sp) (y : Sq × StandardInnerSpace N × StandardInnerSpace N) :
    ⟪productLevelEquiv σ' N (stabilizedOperator σ Dp w₁ w₂ u), productLevelEquiv σ' N y⟫ = σ.innerForm 0 u (stabilizedAdjointOperator Dm w₁ w₂ y) := by
  rw [inner_productLevelEquiv]
  simp only [stabilizedOperator, stabilizedAdjointOperator, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_sum, map_smul, smul_eq_mul, adj,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_assoc]
  congr 1
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp

end StabilizedOperatorSplitting
end MonopoleEquations
