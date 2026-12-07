import MonopoleEquations.WeightedAnalysis.ScaledGaugeSliceSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningData
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InnerProductScale
variable {S S' S'' S₁ S₂ : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₂] [Module ℝ S₂]

def orthogonalProd (σ : InnerProductScale S) (τ : InnerProductScale S') : InnerProductScale (S × S') where
  innerForm k := (σ.innerForm k).compl₁₂ (LinearMap.fst ℝ S S') (LinearMap.fst ℝ S S') +
    (τ.innerForm k).compl₁₂ (LinearMap.snd ℝ S S') (LinearMap.snd ℝ S S')
  inner_symm k u v := by simp [σ.inner_symm k u.1 v.1, τ.inner_symm k u.2 v.2]
  inner_zero_self_nonneg u := by simpa using add_nonneg (σ.inner_zero_self_nonneg u.1) (τ.inner_zero_self_nonneg u.2)
  eq_zero_of_inner_self_eq_zero u h := by
    have h' : σ.innerForm 0 u.1 u.1 + τ.innerForm 0 u.2 u.2 = 0 := by simpa using h
    have h1 := σ.inner_zero_self_nonneg u.1
    have h2 := τ.inner_zero_self_nonneg u.2
    exact Prod.ext (σ.eq_zero_of_inner_self_eq_zero _ (by linarith)) (τ.eq_zero_of_inner_self_eq_zero _ (by linarith))
  inner_self_le_succ k u := by simpa using add_le_add (σ.inner_self_le_succ k u.1) (τ.inner_self_le_succ k u.2)

def ofInnerProductSpace (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] : InnerProductScale Z where
  innerForm _ := innerₗ Z
  inner_symm _ u v := by simp [real_inner_comm]
  inner_zero_self_nonneg u := by simp
  eq_zero_of_inner_self_eq_zero u h := by simpa using h
  inner_self_le_succ _ _ := le_rfl

def IsBoundedOfDegreeZero (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') : Prop := ∀ k, σ.IsBoundedLinear σ' k k P

def IsOrderOne (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') : Prop := ∀ k, σ.IsBoundedLinear σ' (k + 1) k P

def IsSmoothBilinearPath (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (Q : ℝ → S →ₗ[ℝ] S' →ₗ[ℝ] S'') : Prop :=
  (∀ t, σ.IsTameBilinear σ' σ'' (Q t)) ∧ ∀ m j, 7 ≤ m → j ≤ m → ContDiff ℝ ∞ fun t => σ.bilinearExtension σ' σ'' m j j (Q t)

structure OrthogonalSplitting (σ : InnerProductScale S) (σ₁ : InnerProductScale S₁) (σ₂ : InnerProductScale S₂) (p₁ : S →ₗ[ℝ] S₁) (p₂ : S →ₗ[ℝ] S₂)
    (i₁ : S₁ →ₗ[ℝ] S) (i₂ : S₂ →ₗ[ℝ] S) : Prop where
  isOrderZeroWithAdjoint_left : IsOrderZeroWithAdjoint σ₁ σ i₁ p₁
  isOrderZeroWithAdjoint_right : IsOrderZeroWithAdjoint σ₂ σ i₂ p₂
  incl_proj_add_incl_proj : ∀ u, i₁ (p₁ u) + i₂ (p₂ u) = u
  proj_left_incl_left : ∀ u, p₁ (i₁ u) = u
  proj_right_incl_right : ∀ u, p₂ (i₂ u) = u
  proj_left_incl_right : ∀ u, p₁ (i₂ u) = 0
  proj_right_incl_left : ∀ u, p₂ (i₁ u) = 0
end InnerProductScale
open InnerProductScale

def BoundedBilinearLaws : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (S'' : Type) [AddCommGroup S''] [Module ℝ S''] (σ'' : InnerProductScale S''),
  σ.IsTameBilinear σ' σ'' 0 ∧ ∀ Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'',
  (∀ i j k, σ.IsBoundedBilinear σ' σ'' i j k Q → σ'.IsBoundedBilinear σ σ'' j i k Q.flip ∧ (∀ u, σ'.IsBoundedLinear σ'' j k (Q u)) ∧
    (∀ i' j' k', i ≤ i' → j ≤ j' → k' ≤ k → σ.IsBoundedBilinear σ' σ'' i' j' k' Q) ∧
    ∀ (Q' : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (c : ℝ), σ.IsBoundedBilinear σ' σ'' i j k Q' → σ.IsBoundedBilinear σ' σ'' i j k (Q + c • Q')) ∧
  (σ.IsTameBilinear σ' σ'' Q → σ'.IsTameBilinear σ σ'' Q.flip ∧ (∀ u, σ'.IsBoundedOfDegreeZero σ'' (Q u)) ∧ (∀ v, σ.IsBoundedOfDegreeZero σ'' (Q.flip v)) ∧
    (∀ (Q' : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (c : ℝ), σ.IsTameBilinear σ' σ'' Q' → σ.IsTameBilinear σ' σ'' (Q + c • Q')) ∧
    ∀ (R : Type) [AddCommGroup R] [Module ℝ R] (τ : InnerProductScale R),
    ∀ (R' : Type) [AddCommGroup R'] [Module ℝ R'] (τ' : InnerProductScale R'),
    ∀ (R'' : Type) [AddCommGroup R''] [Module ℝ R''] (τ'' : InnerProductScale R''),
    ∀ (a : R →ₗ[ℝ] S) (b : R' →ₗ[ℝ] S') (c : S'' →ₗ[ℝ] R''),
      τ.IsBoundedOfDegreeZero σ a → τ'.IsBoundedOfDegreeZero σ' b → σ''.IsBoundedOfDegreeZero τ'' c → τ.IsTameBilinear τ' τ'' ((Q.compl₁₂ a b).compr₂ c))

def OperatorPathLaws : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  (∀ j k, σ.IsBoundedLinear σ' j k 0) ∧ σ.IsBoundedOfDegreeZero σ LinearMap.id ∧
  (∀ (P P' : S →ₗ[ℝ] S') (c : ℝ), (σ.IsBoundedOfDegreeZero σ' P → σ.IsBoundedOfDegreeZero σ' P' → σ.IsBoundedOfDegreeZero σ' (P + c • P') ∧ σ.IsBoundedOfDegreeZero σ' (P - P')) ∧
    (σ.IsOrderOne σ' P → σ.IsOrderOne σ' P' → σ.IsOrderOne σ' (P + c • P') ∧ σ.IsOrderOne σ' (P - P'))) ∧
  (∀ (P : S →ₗ[ℝ] S') j k j' k', σ.IsBoundedLinear σ' j k P → j ≤ j' → k' ≤ k → σ.IsBoundedLinear σ' j' k' P) ∧
  (∀ P : S →ₗ[ℝ] S', (σ.IsBoundedOfDegreeZero σ' P → σ.IsOrderOne σ' P ∧ σ.IsSmoothZerothOrderPath σ' fun _ => P) ∧ (σ.IsOrderOne σ' P → σ.IsSmoothFirstOrderPath σ' fun _ => P)) ∧
  (∀ P P' : ℝ → S →ₗ[ℝ] S', (σ.IsSmoothZerothOrderPath σ' P → σ.IsSmoothFirstOrderPath σ' P) ∧
    (σ.IsSmoothZerothOrderPath σ' P → σ.IsSmoothZerothOrderPath σ' P' → σ.IsSmoothZerothOrderPath σ' fun t => P t + P' t) ∧
    (σ.IsSmoothFirstOrderPath σ' P → σ.IsSmoothFirstOrderPath σ' P' → σ.IsSmoothFirstOrderPath σ' fun t => P t + P' t) ∧
    ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c → (σ.IsSmoothZerothOrderPath σ' P → σ.IsSmoothZerothOrderPath σ' fun t => c t • P t) ∧
      (σ.IsSmoothFirstOrderPath σ' P → σ.IsSmoothFirstOrderPath σ' fun t => c t • P t)) ∧
  ∀ (S'' : Type) [AddCommGroup S''] [Module ℝ S''] (σ'' : InnerProductScale S''),
    (∀ (P : ℝ → S →ₗ[ℝ] S') (R : ℝ → S' →ₗ[ℝ] S''),
    (σ.IsSmoothZerothOrderPath σ' P → σ'.IsSmoothZerothOrderPath σ'' R → σ.IsSmoothZerothOrderPath σ'' fun t => R t ∘ₗ P t) ∧
    (σ.IsSmoothFirstOrderPath σ' P → σ'.IsSmoothZerothOrderPath σ'' R → σ.IsSmoothFirstOrderPath σ'' fun t => R t ∘ₗ P t) ∧
    (σ.IsSmoothZerothOrderPath σ' P → σ'.IsSmoothFirstOrderPath σ'' R → σ.IsSmoothFirstOrderPath σ'' fun t => R t ∘ₗ P t)) ∧
    (∀ (P : S →ₗ[ℝ] S') (R : S' →ₗ[ℝ] S''), (σ.IsBoundedOfDegreeZero σ' P → σ'.IsBoundedOfDegreeZero σ'' R → σ.IsBoundedOfDegreeZero σ'' (R ∘ₗ P)) ∧
      (σ.IsOrderOne σ' P → σ'.IsBoundedOfDegreeZero σ'' R → σ.IsOrderOne σ'' (R ∘ₗ P)) ∧ (σ.IsBoundedOfDegreeZero σ' P → σ'.IsOrderOne σ'' R → σ.IsOrderOne σ'' (R ∘ₗ P))) ∧
    (∀ Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'', σ.IsTameBilinear σ' σ'' Q → σ.IsSmoothBilinearPath σ' σ'' fun _ => Q) ∧
    ∀ Q Q' : ℝ → S →ₗ[ℝ] S' →ₗ[ℝ] S'', σ.IsSmoothBilinearPath σ' σ'' Q → σ.IsSmoothBilinearPath σ' σ'' Q' →
      σ.IsSmoothBilinearPath σ' σ'' fun t => Q t + Q' t

def ProdScaleLaws : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (τ : InnerProductScale S'),
  (∀ k u v, (σ.orthogonalProd τ).innerForm k u v = σ.innerForm k u.1 v.1 + τ.innerForm k u.2 v.2) ∧
  (∀ k u, σ.levelNorm k u.1 ≤ (σ.orthogonalProd τ).levelNorm k u ∧ τ.levelNorm k u.2 ≤ (σ.orthogonalProd τ).levelNorm k u ∧
    (σ.orthogonalProd τ).levelNorm k u ≤ σ.levelNorm k u.1 + τ.levelNorm k u.2) ∧
  (σ.IsAdmissible → τ.IsAdmissible → (σ.orthogonalProd τ).IsAdmissible) ∧
  OrthogonalSplitting (σ.orthogonalProd τ) σ τ (LinearMap.fst ℝ S S') (LinearMap.snd ℝ S S') (LinearMap.inl ℝ S S')
    (LinearMap.inr ℝ S S') ∧
  ∀ (R : Type) [AddCommGroup R] [Module ℝ R] (ρ : InnerProductScale R), ∀ j k : ℕ,
    (∀ P : (S × S') →ₗ[ℝ] R, σ.IsBoundedLinear ρ j k (P ∘ₗ LinearMap.inl ℝ S S') → τ.IsBoundedLinear ρ j k (P ∘ₗ LinearMap.inr ℝ S S') →
      (σ.orthogonalProd τ).IsBoundedLinear ρ j k P) ∧
    (∀ P : R →ₗ[ℝ] S × S', ρ.IsBoundedLinear σ j k (LinearMap.fst ℝ S S' ∘ₗ P) → ρ.IsBoundedLinear τ j k (LinearMap.snd ℝ S S' ∘ₗ P) →
      ρ.IsBoundedLinear (σ.orthogonalProd τ) j k P) ∧
    (∀ P : ℝ → (S × S') →ₗ[ℝ] R, σ.IsSmoothFirstOrderPath ρ (fun t => P t ∘ₗ LinearMap.inl ℝ S S') →
      τ.IsSmoothFirstOrderPath ρ (fun t => P t ∘ₗ LinearMap.inr ℝ S S') → (σ.orthogonalProd τ).IsSmoothFirstOrderPath ρ P) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module ℝ R'] (ρ' : InnerProductScale R'),
      (∀ Q : (S × S') →ₗ[ℝ] R →ₗ[ℝ] R', σ.IsTameBilinear ρ ρ' (Q ∘ₗ LinearMap.inl ℝ S S') →
        τ.IsTameBilinear ρ ρ' (Q ∘ₗ LinearMap.inr ℝ S S') → (σ.orthogonalProd τ).IsTameBilinear ρ ρ' Q) ∧
      (∀ Q : R →ₗ[ℝ] (S × S') →ₗ[ℝ] R', σ.IsTameBilinear ρ ρ' (Q.flip ∘ₗ LinearMap.inl ℝ S S') →
        τ.IsTameBilinear ρ ρ' (Q.flip ∘ₗ LinearMap.inr ℝ S S') → ρ.IsTameBilinear (σ.orthogonalProd τ) ρ' Q) ∧
      ∀ Q : R →ₗ[ℝ] R' →ₗ[ℝ] S × S', ρ.IsTameBilinear ρ' σ (Q.compr₂ (LinearMap.fst ℝ S S')) →
        ρ.IsTameBilinear ρ' τ (Q.compr₂ (LinearMap.snd ℝ S S')) → ρ.IsTameBilinear ρ' (σ.orthogonalProd τ) Q

def InnerProductSpaceScaleLaws : Prop := ∀ (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z],
  (InnerProductScale.ofInnerProductSpace Z).IsAdmissible ∧ (∀ k z, (InnerProductScale.ofInnerProductSpace Z).levelNorm k z = ‖z‖) ∧
  ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  (∀ (N : Z →ₗ[ℝ] S) j k, (InnerProductScale.ofInnerProductSpace Z).IsBoundedLinear σ j k N) ∧
  (∀ N : ℝ → Z →ₗ[ℝ] S, (∀ z k, ContDiff ℝ ∞ fun t => σ.toCompletedLevel k (N t z)) →
    (InnerProductScale.ofInnerProductSpace Z).IsSmoothZerothOrderPath σ N ∧ (InnerProductScale.ofInnerProductSpace Z).IsSmoothFirstOrderPath σ N) ∧
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'), ∀ Q : Z →ₗ[ℝ] S →ₗ[ℝ] S',
    (∀ i j k, (∀ z, σ.IsBoundedLinear σ' j k (Q z)) → (InnerProductScale.ofInnerProductSpace Z).IsBoundedBilinear σ σ' i j k Q) ∧
    ((∀ z, σ.IsBoundedOfDegreeZero σ' (Q z)) → (InnerProductScale.ofInnerProductSpace Z).IsTameBilinear σ σ' Q)

def RegularityIndexComp : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (S'' : Type) [AddCommGroup S''] [Module ℝ S''] (σ'' : InnerProductScale S''),
  ∀ (P : S →ₗ[ℝ] S') (R : S' →ₗ[ℝ] S''),
  σ.IsAdmissible → σ'.IsAdmissible → σ''.IsAdmissible → HasEllipticRegularity σ σ' 1 P → HasEllipticRegularity σ' σ'' 1 R →
  HasEllipticRegularity σ σ'' 2 (R ∘ₗ P) ∧ algebraicIndex (R ∘ₗ P) = algebraicIndex R + algebraicIndex P

def RegularityIndexBlockDiagonal : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S₁ : Type) [AddCommGroup S₁] [Module ℝ S₁] (σ₁ : InnerProductScale S₁),
  ∀ (S₂ : Type) [AddCommGroup S₂] [Module ℝ S₂] (σ₂ : InnerProductScale S₂),
  ∀ (R : Type) [AddCommGroup R] [Module ℝ R] (τ : InnerProductScale R),
  ∀ (R₁ : Type) [AddCommGroup R₁] [Module ℝ R₁] (τ₁ : InnerProductScale R₁),
  ∀ (R₂ : Type) [AddCommGroup R₂] [Module ℝ R₂] (τ₂ : InnerProductScale R₂),
  ∀ p₁ p₂ i₁ i₂ q₁ q₂ j₁ j₂ (d : ℕ) (A : S₁ →ₗ[ℝ] R₁) (B : S₂ →ₗ[ℝ] R₂),
  σ.IsAdmissible → σ₁.IsAdmissible → σ₂.IsAdmissible → τ.IsAdmissible → τ₁.IsAdmissible → τ₂.IsAdmissible →
  OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂ → OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂ →
  (HasEllipticRegularity σ τ d (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) ↔ HasEllipticRegularity σ₁ τ₁ d A ∧ HasEllipticRegularity σ₂ τ₂ d B) ∧
  (HasEllipticRegularity σ₁ τ₁ d A → HasEllipticRegularity σ₂ τ₂ d B → algebraicIndex (j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂) = algebraicIndex A + algebraicIndex B)

def EllipticProductBlockIndex : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (σW : InnerProductScale W),
  ∀ (Y : Type) [AddCommGroup Y] [Module ℝ Y] (σY : InnerProductScale Y),
  ∀ (M : Type) [AddCommGroup M] [Module ℝ M] (σM : InnerProductScale M),
  ∀ (W' : Type) [AddCommGroup W'] [Module ℝ W'] (σW' : InnerProductScale W'),
  ∀ (Y' : Type) [AddCommGroup Y'] [Module ℝ Y'] (σY' : InnerProductScale Y'),
  ∀ (L : Type) [AddCommGroup L] [Module ℝ L] (σL : InnerProductScale L),
  ∀ (T : S →ₗ[ℝ] W) (Ts : W →ₗ[ℝ] S) (T' : W' →ₗ[ℝ] S) (Ts' : S →ₗ[ℝ] W') pY pM iY iM qY qL jY jL,
  σ.IsAdmissible → σW.IsAdmissible → σY.IsAdmissible → σM.IsAdmissible → σW'.IsAdmissible → σY'.IsAdmissible → σL.IsAdmissible →
  IsElliptic σ σW T Ts → IsElliptic σW' σ T' Ts' → OrthogonalSplitting σW σY σM pY pM iY iM → OrthogonalSplitting σW' σY' σL qY qL jY jL →
  σL.IsOrderOne σY (pY ∘ₗ T ∘ₗ T' ∘ₗ jL) → σY'.IsOrderOne σM (pM ∘ₗ T ∘ₗ T' ∘ₗ jY) →
  σY.IsOrderOne σL (qL ∘ₗ Ts' ∘ₗ Ts ∘ₗ iY) → σM.IsOrderOne σY' (qY ∘ₗ Ts' ∘ₗ Ts ∘ₗ iM) →
  HasEllipticRegularity σL σM 2 (pM ∘ₗ T ∘ₗ T' ∘ₗ jL) ∧ FiniteDimensional ℝ (LinearMap.ker (qL ∘ₗ Ts' ∘ₗ Ts ∘ₗ iM)) ∧
    algebraicIndex (pM ∘ₗ T ∘ₗ T' ∘ₗ jL) = (Module.finrank ℝ (LinearMap.ker (pM ∘ₗ T ∘ₗ T' ∘ₗ jL)) : ℤ) -
      Module.finrank ℝ (LinearMap.ker (qL ∘ₗ Ts' ∘ₗ Ts ∘ₗ iM))

def RegularityIndexFiniteDimExtension : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z],
  ∀ (d : ℕ) (Q : (Z × S) →ₗ[ℝ] S'), σ.IsAdmissible → σ'.IsAdmissible →
  HasEllipticRegularity σ σ' d (Q ∘ₗ LinearMap.inr ℝ Z S) →
  HasEllipticRegularity ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ) σ' d Q ∧ algebraicIndex Q = algebraicIndex (Q ∘ₗ LinearMap.inr ℝ Z S) + Module.finrank ℝ Z ∧
  (Function.Injective Q → -(Module.finrank ℝ Z : ℤ) ≤ algebraicIndex (Q ∘ₗ LinearMap.inr ℝ Z S) → algebraicIndex Q = 0)

def RegularitySplitTarget : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (σW : InnerProductScale W),
  ∀ (Y : Type) [AddCommGroup Y] [Module ℝ Y] (σY : InnerProductScale Y),
  ∀ (M : Type) [AddCommGroup M] [Module ℝ M] (σM : InnerProductScale M),
  ∀ (T : S →ₗ[ℝ] W) pY pM iY iM,
  σ.IsAdmissible → σW.IsAdmissible → σY.IsAdmissible → σM.IsAdmissible → OrthogonalSplitting σW σY σM pY pM iY iM → HasEllipticRegularity σ σW 1 T → ∀ k,
  (IsFiniteIndex ((σ.continuousExtension σY (k + 1) k (pY ∘ₗ T)).prod (σ.continuousExtension σM (k + 1) k (pM ∘ₗ T))) ∧
    index ((σ.continuousExtension σY (k + 1) k (pY ∘ₗ T)).prod (σ.continuousExtension σM (k + 1) k (pM ∘ₗ T))) = algebraicIndex T) ∧
  (∀ (x : σ.CompletedLevel (k + 1)) (y : σY.CompletedLevel (k + 1)) (z : σM.CompletedLevel (k + 1)),
    σ.continuousExtension σY (k + 1) k (pY ∘ₗ T) x = σY.inclusion (k + 1) k y → σ.continuousExtension σM (k + 1) k (pM ∘ₗ T) x = σM.inclusion (k + 1) k z →
    ∃ w : σ.CompletedLevel (k + 2), σ.inclusion (k + 2) (k + 1) w = x) ∧
  ∃ e : σW.CompletedLevel k ≃L[ℝ] (σY.CompletedLevel k × σM.CompletedLevel k), (∀ x, e x = (σW.continuousExtension σY k k pY x, σW.continuousExtension σM k k pM x)) ∧
    (∀ y z, e.symm (y, z) = σY.continuousExtension σW k k iY y + σM.continuousExtension σW k k iM z) ∧
    ∀ T' : S →ₗ[ℝ] W, σ.IsBoundedLinear σW (k + 1) k T' → (e : _ →L[ℝ] _) ∘L σ.continuousExtension σW (k + 1) k T' =
      (σ.continuousExtension σY (k + 1) k (pY ∘ₗ T')).prod (σ.continuousExtension σM (k + 1) k (pM ∘ₗ T'))

def IndexHomotopyAndSymmetry : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'), σ.IsAdmissible → σ'.IsAdmissible →
  (∀ T B : S →ₗ[ℝ] S', σ.IsOrderOne σ' B → (∀ s ∈ Icc (0 : ℝ) 1, HasEllipticRegularity σ σ' 1 (T + s • B)) → algebraicIndex (T + B) = algebraicIndex T) ∧
  ∀ (P K' : S →ₗ[ℝ] S') (Ps K : S' →ₗ[ℝ] S), IsElliptic σ σ' P Ps → Function.Injective K → Function.Injective K' →
    (∀ v, Ps v = 0 → P (K v) = 0) → (∀ u, P u = 0 → Ps (K' u) = 0) → algebraicIndex P = 0

def OrientationActionSignHomotopyInvariant : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (R : ℝ → E →L[ℝ] F) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F),
  ContinuousOn R (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, IsFiniteIndex (R s) ∧ IsFiniteRankLimit (conjugate a b (R s) - R s)) →
  orientationActionSign (R 1) a b = orientationActionSign (R 0) a b
end MonopoleEquations
