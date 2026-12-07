import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
noncomputable section
namespace MonopoleEquations.AlgebraScaleTameBounds
open InnerProductScale

section
variable {S S' T T' R R' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T'] [AddCommGroup R] [Module ℝ R]
  [AddCommGroup R'] [Module ℝ R']

theorem isTameBilinear_flip [Fact BoundedBilinearLaws] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale R}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] R} (h : σ.IsTameBilinear σ' σ'' Q) : σ'.IsTameBilinear σ σ'' Q.flip :=
  ((((Fact.out : BoundedBilinearLaws) S σ S' σ' R σ'').2 Q).2 h).1
theorem isTameBilinear_zero [Fact BoundedBilinearLaws] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale R) : σ.IsTameBilinear σ' σ'' 0 :=
  ((Fact.out : BoundedBilinearLaws) S σ S' σ' R σ'').1
theorem isBoundedLinear_zero [Fact OperatorPathLaws] (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) : σ.IsBoundedLinear σ' j k 0 :=
  ((Fact.out : OperatorPathLaws) S σ S' σ').1 j k

theorem isAdmissible_prod [Fact ProdScaleLaws] {σ : InnerProductScale S} {τ : InnerProductScale S'} (h1 : σ.IsAdmissible) (h2 : τ.IsAdmissible) :
    (σ.orthogonalProd τ).IsAdmissible :=
  ((Fact.out : ProdScaleLaws) S σ S' τ).2.2.1 h1 h2
theorem isBoundedLinear_prod_dom [Fact ProdScaleLaws] {σ : InnerProductScale S} {τ : InnerProductScale S'} {ρ : InnerProductScale R} {j k : ℕ}
    {P : (S × S') →ₗ[ℝ] R} (h1 : σ.IsBoundedLinear ρ j k (P ∘ₗ LinearMap.inl ℝ S S'))
    (h2 : τ.IsBoundedLinear ρ j k (P ∘ₗ LinearMap.inr ℝ S S')) : (σ.orthogonalProd τ).IsBoundedLinear ρ j k P :=
  (((Fact.out : ProdScaleLaws) S σ S' τ).2.2.2.2 R ρ j k).1 P h1 h2
theorem isBoundedLinear_prod_cod [Fact ProdScaleLaws] {σ : InnerProductScale S} {τ : InnerProductScale S'} {ρ : InnerProductScale R} {j k : ℕ}
    {P : R →ₗ[ℝ] S × S'} (h1 : ρ.IsBoundedLinear σ j k (LinearMap.fst ℝ S S' ∘ₗ P))
    (h2 : ρ.IsBoundedLinear τ j k (LinearMap.snd ℝ S S' ∘ₗ P)) : ρ.IsBoundedLinear (σ.orthogonalProd τ) j k P :=
  (((Fact.out : ProdScaleLaws) S σ S' τ).2.2.2.2 R ρ j k).2.1 P h1 h2
theorem isTameBilinear_prod_left [Fact ProdScaleLaws] {σ : InnerProductScale S} {τ : InnerProductScale S'} {ρ : InnerProductScale R} {ρ' : InnerProductScale R'}
    {Q : (S × S') →ₗ[ℝ] R →ₗ[ℝ] R'} (h1 : σ.IsTameBilinear ρ ρ' (Q ∘ₗ LinearMap.inl ℝ S S'))
    (h2 : τ.IsTameBilinear ρ ρ' (Q ∘ₗ LinearMap.inr ℝ S S')) : (σ.orthogonalProd τ).IsTameBilinear ρ ρ' Q :=
  ((((Fact.out : ProdScaleLaws) S σ S' τ).2.2.2.2 R ρ 0 0).2.2.2 R' ρ').1 Q h1 h2
theorem isTameBilinear_prod_right [Fact ProdScaleLaws] {σ : InnerProductScale S} {τ : InnerProductScale S'} {ρ : InnerProductScale R} {ρ' : InnerProductScale R'}
    {Q : R →ₗ[ℝ] (S × S') →ₗ[ℝ] R'} (h1 : σ.IsTameBilinear ρ ρ' (Q.flip ∘ₗ LinearMap.inl ℝ S S'))
    (h2 : τ.IsTameBilinear ρ ρ' (Q.flip ∘ₗ LinearMap.inr ℝ S S')) : ρ.IsTameBilinear (σ.orthogonalProd τ) ρ' Q :=
  ((((Fact.out : ProdScaleLaws) S σ S' τ).2.2.2.2 R ρ 0 0).2.2.2 R' ρ').2.1 Q h1 h2
theorem isTameBilinear_prod_cod [Fact ProdScaleLaws] {σ : InnerProductScale S} {τ : InnerProductScale S'} {ρ : InnerProductScale R} {ρ' : InnerProductScale R'}
    {Q : R →ₗ[ℝ] R' →ₗ[ℝ] S × S'} (h1 : ρ.IsTameBilinear ρ' σ (Q.compr₂ (LinearMap.fst ℝ S S')))
    (h2 : ρ.IsTameBilinear ρ' τ (Q.compr₂ (LinearMap.snd ℝ S S'))) : ρ.IsTameBilinear ρ' (σ.orthogonalProd τ) Q :=
  ((((Fact.out : ProdScaleLaws) S σ S' τ).2.2.2.2 R ρ 0 0).2.2.2 R' ρ').2.2 Q h1 h2

theorem isTameBilinear_prod_prod [Fact ProdScaleLaws] [Fact BoundedBilinearLaws] {σ1 : InnerProductScale S} {τ1 : InnerProductScale S'} {σ2 : InnerProductScale T}
    {τ2 : InnerProductScale T'} {ρ : InnerProductScale R} (Q : (S × S') →ₗ[ℝ] (T × T') →ₗ[ℝ] R)
    (hll : σ1.IsTameBilinear σ2 ρ (Q.compl₁₂ (LinearMap.inl ℝ S S') (LinearMap.inl ℝ T T')))
    (hlr : σ1.IsTameBilinear τ2 ρ (Q.compl₁₂ (LinearMap.inl ℝ S S') (LinearMap.inr ℝ T T')))
    (hrl : τ1.IsTameBilinear σ2 ρ (Q.compl₁₂ (LinearMap.inr ℝ S S') (LinearMap.inl ℝ T T')))
    (hrr : τ1.IsTameBilinear τ2 ρ (Q.compl₁₂ (LinearMap.inr ℝ S S') (LinearMap.inr ℝ T T'))) :
    (σ1.orthogonalProd τ1).IsTameBilinear (σ2.orthogonalProd τ2) ρ Q := by
  apply isTameBilinear_prod_left
  · apply isTameBilinear_prod_right
    · have e : (Q ∘ₗ LinearMap.inl ℝ S S').flip ∘ₗ LinearMap.inl ℝ T T' =
          (Q.compl₁₂ (LinearMap.inl ℝ S S') (LinearMap.inl ℝ T T')).flip :=
        LinearMap.ext fun a => LinearMap.ext fun b => rfl
      rw [e]; exact isTameBilinear_flip hll
    · have e : (Q ∘ₗ LinearMap.inl ℝ S S').flip ∘ₗ LinearMap.inr ℝ T T' =
          (Q.compl₁₂ (LinearMap.inl ℝ S S') (LinearMap.inr ℝ T T')).flip :=
        LinearMap.ext fun a => LinearMap.ext fun b => rfl
      rw [e]; exact isTameBilinear_flip hlr
  · apply isTameBilinear_prod_right
    · have e : (Q ∘ₗ LinearMap.inr ℝ S S').flip ∘ₗ LinearMap.inl ℝ T T' =
          (Q.compl₁₂ (LinearMap.inr ℝ S S') (LinearMap.inl ℝ T T')).flip :=
        LinearMap.ext fun a => LinearMap.ext fun b => rfl
      rw [e]; exact isTameBilinear_flip hrl
    · have e : (Q ∘ₗ LinearMap.inr ℝ S S').flip ∘ₗ LinearMap.inr ℝ T T' =
          (Q.compl₁₂ (LinearMap.inr ℝ S S') (LinearMap.inr ℝ T T')).flip :=
        LinearMap.ext fun a => LinearMap.ext fun b => rfl
      rw [e]; exact isTameBilinear_flip hrr

theorem isBoundedLinear_prod_prod [Fact ProdScaleLaws] {σ : InnerProductScale S} {τ : InnerProductScale S'} {σ' : InnerProductScale T} {τ' : InnerProductScale T'} {j k : ℕ}
    (P : (S × S') →ₗ[ℝ] (T × T'))
    (h1 : σ.IsBoundedLinear σ' j k (LinearMap.fst ℝ T T' ∘ₗ P ∘ₗ LinearMap.inl ℝ S S'))
    (h2 : σ.IsBoundedLinear τ' j k (LinearMap.snd ℝ T T' ∘ₗ P ∘ₗ LinearMap.inl ℝ S S'))
    (h3 : τ.IsBoundedLinear σ' j k (LinearMap.fst ℝ T T' ∘ₗ P ∘ₗ LinearMap.inr ℝ S S'))
    (h4 : τ.IsBoundedLinear τ' j k (LinearMap.snd ℝ T T' ∘ₗ P ∘ₗ LinearMap.inr ℝ S S')) :
    (σ.orthogonalProd τ).IsBoundedLinear (σ'.orthogonalProd τ') j k P :=
  isBoundedLinear_prod_dom (isBoundedLinear_prod_cod h1 h2) (isBoundedLinear_prod_cod h3 h4)
end

section
variable {S S' R : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup R] [Module ℝ R]
variable {Z Z' : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z'] [FiniteDimensional ℝ Z']

theorem isAdmissible_ofInnerProductSpace [Fact InnerProductSpaceScaleLaws] : (InnerProductScale.ofInnerProductSpace Z).IsAdmissible := ((Fact.out : InnerProductSpaceScaleLaws) Z).1
theorem isBoundedLinear_ofInnerProductSpace [Fact InnerProductSpaceScaleLaws] (σ : InnerProductScale S) (N : Z →ₗ[ℝ] S) (j k : ℕ) : (InnerProductScale.ofInnerProductSpace Z).IsBoundedLinear σ j k N :=
  (((Fact.out : InnerProductSpaceScaleLaws) Z).2.2 S σ).1 N j k
theorem isTameBilinear_ofInnerProductSpace_left [Fact InnerProductSpaceScaleLaws] {σ : InnerProductScale S} {σ' : InnerProductScale S'} (Q : Z →ₗ[ℝ] S →ₗ[ℝ] S')
    (h : ∀ z, σ.IsBoundedOfDegreeZero σ' (Q z)) : (InnerProductScale.ofInnerProductSpace Z).IsTameBilinear σ σ' Q :=
  ((((Fact.out : InnerProductSpaceScaleLaws) Z).2.2 S σ).2.2 S' σ' Q).2 h
theorem isTameBilinear_ofInnerProductSpace_ofInnerProductSpace [Fact InnerProductSpaceScaleLaws] (σ'' : InnerProductScale R) (Q : Z →ₗ[ℝ] Z' →ₗ[ℝ] R) :
    (InnerProductScale.ofInnerProductSpace Z).IsTameBilinear (InnerProductScale.ofInnerProductSpace Z') σ'' Q :=
  isTameBilinear_ofInnerProductSpace_left Q fun z k => isBoundedLinear_ofInnerProductSpace σ'' (Q z) k k
theorem isTameBilinear_ofInnerProductSpace_right [Fact InnerProductSpaceScaleLaws] [Fact BoundedBilinearLaws] {σ : InnerProductScale S} {σ' : InnerProductScale S'} (Q : S →ₗ[ℝ] Z →ₗ[ℝ] S')
    (h : ∀ z, σ.IsBoundedOfDegreeZero σ' (Q.flip z)) : σ.IsTameBilinear (InnerProductScale.ofInnerProductSpace Z) σ' Q := by
  have := isTameBilinear_flip (isTameBilinear_ofInnerProductSpace_left Q.flip h)
  rwa [LinearMap.flip_flip] at this
end
end MonopoleEquations.AlgebraScaleTameBounds
