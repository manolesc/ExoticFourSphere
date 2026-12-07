import MonopoleEquations.WeightedAnalysis.ScaleProductBoundedMaps
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaleProduct
open InnerProductScale
variable {S S' R : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup R] [Module ℝ R]

theorem isSmoothFirstOrderPath_prod (hP : OperatorPathLaws) (σ : InnerProductScale S) (τ : InnerProductScale S') (ρ : InnerProductScale R) (P : ℝ → (S × S') →ₗ[ℝ] R)
    (h1 : σ.IsSmoothFirstOrderPath ρ (fun t => P t ∘ₗ LinearMap.inl ℝ S S'))
    (h2 : τ.IsSmoothFirstOrderPath ρ (fun t => P t ∘ₗ LinearMap.inr ℝ S S')) : (σ.orthogonalProd τ).IsSmoothFirstOrderPath ρ P := by
  have sp := prod_orthogonalSplitting σ τ
  have f0 : (σ.orthogonalProd τ).IsSmoothZerothOrderPath σ (fun _ => LinearMap.fst ℝ S S') :=
    ((hP (S × S') (σ.orthogonalProd τ) S σ).2.2.2.2.1 (LinearMap.fst ℝ S S')).1 sp.isOrderZeroWithAdjoint_left.adjoint_bounded |>.2
  have s0 : (σ.orthogonalProd τ).IsSmoothZerothOrderPath τ (fun _ => LinearMap.snd ℝ S S') :=
    ((hP (S × S') (σ.orthogonalProd τ) S' τ).2.2.2.2.1 (LinearMap.snd ℝ S S')).1 sp.isOrderZeroWithAdjoint_right.adjoint_bounded |>.2
  have a := ((hP (S × S') (σ.orthogonalProd τ) S σ).2.2.2.2.2.2 R ρ).1 (fun _ => LinearMap.fst ℝ S S')
    (fun t => P t ∘ₗ LinearMap.inl ℝ S S') |>.2.2 f0 h1
  have b := ((hP (S × S') (σ.orthogonalProd τ) S' τ).2.2.2.2.2.2 R ρ).1 (fun _ => LinearMap.snd ℝ S S')
    (fun t => P t ∘ₗ LinearMap.inr ℝ S S') |>.2.2 s0 h2
  have c := ((hP (S × S') (σ.orthogonalProd τ) R ρ).2.2.2.2.2.1 _ _).2.2.1 a b
  have e : (fun t => (P t ∘ₗ LinearMap.inl ℝ S S') ∘ₗ LinearMap.fst ℝ S S' +
      (P t ∘ₗ LinearMap.inr ℝ S S') ∘ₗ LinearMap.snd ℝ S S') = P := by
    funext t; apply LinearMap.ext; intro u
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [← map_add, ← eq_inl_fst_add_inr_snd]
  rwa [e] at c

theorem isTameBilinear_prod_left {R' : Type} [AddCommGroup R'] [Module ℝ R'] (σ : InnerProductScale S) (τ : InnerProductScale S')
    (ρ : InnerProductScale R) (ρ' : InnerProductScale R') (Q : (S × S') →ₗ[ℝ] R →ₗ[ℝ] R')
    (h1 : σ.IsTameBilinear ρ ρ' (Q ∘ₗ LinearMap.inl ℝ S S')) (h2 : τ.IsTameBilinear ρ ρ' (Q ∘ₗ LinearMap.inr ℝ S S')) :
    (σ.orthogonalProd τ).IsTameBilinear ρ ρ' Q := fun m j hm hj =>
  ⟨isBoundedBilinear_prod_left σ τ ρ ρ' m j j Q (h1 m j hm hj).1 (h2 m j hm hj).1,
    isBoundedBilinear_prod_left σ τ ρ ρ' j m j Q (h1 m j hm hj).2 (h2 m j hm hj).2⟩

theorem isTameBilinear_prod_mid {R' : Type} [AddCommGroup R'] [Module ℝ R'] (σ : InnerProductScale S) (τ : InnerProductScale S')
    (ρ : InnerProductScale R) (ρ' : InnerProductScale R') (Q : R →ₗ[ℝ] (S × S') →ₗ[ℝ] R')
    (h1 : σ.IsTameBilinear ρ ρ' (Q.flip ∘ₗ LinearMap.inl ℝ S S'))
    (h2 : τ.IsTameBilinear ρ ρ' (Q.flip ∘ₗ LinearMap.inr ℝ S S')) :
    ρ.IsTameBilinear (σ.orthogonalProd τ) ρ' Q := fun m j hm hj =>
  ⟨isBoundedBilinear_prod_mid σ τ ρ ρ' m j j Q (h1 m j hm hj).2 (h2 m j hm hj).2,
    isBoundedBilinear_prod_mid σ τ ρ ρ' j m j Q (h1 m j hm hj).1 (h2 m j hm hj).1⟩

theorem isTameBilinear_prod_right {R' : Type} [AddCommGroup R'] [Module ℝ R'] (σ : InnerProductScale S) (τ : InnerProductScale S')
    (ρ : InnerProductScale R) (ρ' : InnerProductScale R') (Q : R →ₗ[ℝ] R' →ₗ[ℝ] S × S')
    (h1 : ρ.IsTameBilinear ρ' σ (Q.compr₂ (LinearMap.fst ℝ S S')))
    (h2 : ρ.IsTameBilinear ρ' τ (Q.compr₂ (LinearMap.snd ℝ S S'))) :
    ρ.IsTameBilinear ρ' (σ.orthogonalProd τ) Q := fun m j hm hj =>
  ⟨isBoundedBilinear_prod_right σ τ ρ ρ' m j j Q (h1 m j hm hj).1 (h2 m j hm hj).1,
    isBoundedBilinear_prod_right σ τ ρ ρ' j m j Q (h1 m j hm hj).2 (h2 m j hm hj).2⟩

end ScaleProduct
open ScaleProduct

theorem prodScaleLaws [Fact OperatorPathLaws] : ProdScaleLaws := by
  intro S _ _ σ S' _ _ τ
  refine ⟨prod_inner σ τ, fun k u => ⟨levelNorm_fst_le_prod σ τ k u, levelNorm_snd_le_prod σ τ k u, prod_levelNorm_le_add σ τ k u⟩,
    prod_isAdmissible σ τ, prod_orthogonalSplitting σ τ, ?_⟩
  intro R _ _ ρ j k
  exact ⟨isBoundedLinear_prod_of_inl_inr σ τ ρ j k, isBoundedLinear_into_prod_of_fst_snd σ τ ρ j k, isSmoothFirstOrderPath_prod (Fact.out : OperatorPathLaws) σ τ ρ,
    fun R' _ _ ρ' => ⟨isTameBilinear_prod_left σ τ ρ ρ', isTameBilinear_prod_mid σ τ ρ ρ', isTameBilinear_prod_right σ τ ρ ρ'⟩⟩

instance instFactProdScaleLaws [Fact OperatorPathLaws] : Fact ProdScaleLaws := ⟨prodScaleLaws⟩

end MonopoleEquations
