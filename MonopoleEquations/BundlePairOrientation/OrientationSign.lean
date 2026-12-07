import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace InnerProductScale
variable {S S' S₁ S₁' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₁'] [Module ℝ S₁']
def IsOrderZero (σ : InnerProductScale S) (σ' : InnerProductScale S') (K : S →ₗ[ℝ] S') : Prop := ∀ k, σ.IsBoundedLinear σ' k k K
def IsOrderZeroEquiv (σ : InnerProductScale S) (τ : InnerProductScale S₁) (a : S ≃ₗ[ℝ] S₁) : Prop :=
  σ.IsOrderZero τ a.toLinearMap ∧ τ.IsOrderZero σ a.symm.toLinearMap
def IsExtension (σ : InnerProductScale S) (k : ℕ) (a : S ≃ₗ[ℝ] S) (T : σ.CompletedLevel k ≃L[ℝ] σ.CompletedLevel k) : Prop :=
  ∀ u, T (σ.toCompletedLevel k u) = σ.toCompletedLevel k (a u)
open Classical in
def equivExtension (σ : InnerProductScale S) (k : ℕ) (a : S ≃ₗ[ℝ] S) : σ.CompletedLevel k ≃L[ℝ] σ.CompletedLevel k :=
  if h : ∃ T, σ.IsExtension k a T then h.choose else .refl ℝ _
structure PreservesModOrderZero (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (a : S ≃ₗ[ℝ] S) (b : S' ≃ₗ[ℝ] S') : Prop where
  left_isOrderZeroEquiv : σ.IsOrderZeroEquiv σ a
  right_isOrderZeroEquiv : σ'.IsOrderZeroEquiv σ' b
  commutator_isOrderZero : σ.IsOrderZero σ' (b.toLinearMap ∘ₗ P - P ∘ₗ a.toLinearMap)
def orientationSign (σ : InnerProductScale S) (σ' : InnerProductScale S') (k : ℕ) (P : S →ₗ[ℝ] S') (a : S ≃ₗ[ℝ] S) (b : S' ≃ₗ[ℝ] S') : ℤ :=
  orientationActionSign (σ.continuousExtension σ' (k + 1) k P) (σ.equivExtension (k + 1) a) (σ'.equivExtension k b)
def prod (σ : InnerProductScale S) (τ : InnerProductScale S₁) : InnerProductScale (S × S₁) where
  innerForm k := (σ.innerForm k).compl₁₂ (LinearMap.fst ℝ S S₁) (LinearMap.fst ℝ S S₁) +
    (τ.innerForm k).compl₁₂ (LinearMap.snd ℝ S S₁) (LinearMap.snd ℝ S S₁)
  inner_symm k u v := by simp [σ.inner_symm k u.1, τ.inner_symm k u.2]
  inner_zero_self_nonneg u := by simpa using add_nonneg (σ.inner_zero_self_nonneg u.1) (τ.inner_zero_self_nonneg u.2)
  eq_zero_of_inner_self_eq_zero u h := by
    have h' : σ.innerForm 0 u.1 u.1 + τ.innerForm 0 u.2 u.2 = 0 := by simpa using h
    have h1 := σ.inner_zero_self_nonneg u.1
    have h2 := τ.inner_zero_self_nonneg u.2
    exact Prod.ext (σ.eq_zero_of_inner_self_eq_zero _ (by linarith)) (τ.eq_zero_of_inner_self_eq_zero _ (by linarith))
  inner_self_le_succ k u := by simpa using add_le_add (σ.inner_self_le_succ k u.1) (τ.inner_self_le_succ k u.2)
structure IsEllipticOrderOne (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') : Prop where
  isAdmissible_left : σ.IsAdmissible
  isAdmissible_right : σ'.IsAdmissible
  hasEllipticRegularity : HasEllipticRegularity σ σ' 1 P
end InnerProductScale
open InnerProductScale

def OrientationSignExtension : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  (∀ (a : S ≃ₗ[ℝ] S) (k : ℕ), σ.IsOrderZeroEquiv σ a → σ.IsExtension k a (σ.equivExtension k a) ∧ ∀ T, σ.IsExtension k a T → T = σ.equivExtension k a) ∧
  (∀ (a : S ≃ₗ[ℝ] S') (k : ℕ), σ.IsOrderZeroEquiv σ' a → ∃ T : σ.CompletedLevel k ≃L[ℝ] σ'.CompletedLevel k, ∀ u, T (σ.toCompletedLevel k u) = σ'.toCompletedLevel k (a u)) ∧
  ∀ (P : S →ₗ[ℝ] S') a b (k : ℕ), IsEllipticOrderOne σ σ' P → PreservesModOrderZero σ σ' P a b →
    IsFiniteRankLimit (conjugate (σ.equivExtension (k + 1) a) (σ'.equivExtension k b) (σ.continuousExtension σ' (k + 1) k P) - σ.continuousExtension σ' (k + 1) k P) ∧
    ∀ α β, σ.IsExtension (k + 1) a α → σ'.IsExtension k b β → orientationActionSign (σ.continuousExtension σ' (k + 1) k P) α β = orientationSign σ σ' k P a b
def OrientationSignMultiplicative : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'), ∀ (P : S →ₗ[ℝ] S') (k : ℕ), IsEllipticOrderOne σ σ' P →
  (PreservesModOrderZero σ σ' P (.refl ℝ S) (.refl ℝ S') ∧ orientationSign σ σ' k P (.refl ℝ S) (.refl ℝ S') = 1) ∧
  (PreservesModOrderZero σ σ' P (.neg ℝ) (.neg ℝ) ∧ orientationSign σ σ' k P (.neg ℝ) (.neg ℝ) = if Even (algebraicIndex P) then 1 else -1) ∧
  ∀ a b, PreservesModOrderZero σ σ' P a b → (orientationSign σ σ' k P a b = 1 ∨ orientationSign σ σ' k P a b = -1) ∧
    (PreservesModOrderZero σ σ' P a.symm b.symm ∧ orientationSign σ σ' k P a.symm b.symm = orientationSign σ σ' k P a b) ∧
    ∀ a' b', PreservesModOrderZero σ σ' P a' b' → PreservesModOrderZero σ σ' P (a.trans a') (b.trans b') ∧
      orientationSign σ σ' k P (a.trans a') (b.trans b') = orientationSign σ σ' k P a b * orientationSign σ σ' k P a' b'
def OrientationSignTransport : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (S₁ : Type) [AddCommGroup S₁] [Module ℝ S₁] (τ : InnerProductScale S₁),
  ∀ (S₁' : Type) [AddCommGroup S₁'] [Module ℝ S₁'] (τ' : InnerProductScale S₁'),
  ∀ (P : S →ₗ[ℝ] S') (P₁ : S₁ →ₗ[ℝ] S₁')
  (s : S ≃ₗ[ℝ] S₁) (r : S' ≃ₗ[ℝ] S₁'), IsEllipticOrderOne σ σ' P → σ.IsOrderZeroEquiv τ s → σ'.IsOrderZeroEquiv τ' r →
  σ.IsOrderZero τ' (r.toLinearMap ∘ₗ P - P₁ ∘ₗ s.toLinearMap) → IsEllipticOrderOne τ τ' P₁ ∧ algebraicIndex P₁ = algebraicIndex P ∧
  ∀ a b (k : ℕ), PreservesModOrderZero σ σ' P a b →
    PreservesModOrderZero τ τ' P₁ (s.symm.trans (a.trans s)) (r.symm.trans (b.trans r)) ∧
    orientationSign τ τ' k P₁ (s.symm.trans (a.trans s)) (r.symm.trans (b.trans r)) = orientationSign σ σ' k P a b
def OrientationSignProd : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (S₁ : Type) [AddCommGroup S₁] [Module ℝ S₁] (τ : InnerProductScale S₁),
  ∀ (S₁' : Type) [AddCommGroup S₁'] [Module ℝ S₁'] (τ' : InnerProductScale S₁'),
  ∀ (P : S →ₗ[ℝ] S') (P₁ : S₁ →ₗ[ℝ] S₁'),
  IsEllipticOrderOne σ σ' P → IsEllipticOrderOne τ τ' P₁ → IsEllipticOrderOne (σ.prod τ) (σ'.prod τ') (P.prodMap P₁) ∧
  algebraicIndex (P.prodMap P₁) = algebraicIndex P + algebraicIndex P₁ ∧
  ∀ a b a₁ b₁ (k : ℕ), PreservesModOrderZero σ σ' P a b → PreservesModOrderZero τ τ' P₁ a₁ b₁ →
    PreservesModOrderZero (σ.prod τ) (σ'.prod τ') (P.prodMap P₁) (a.prodCongr a₁) (b.prodCongr b₁) ∧
    orientationSign (σ.prod τ) (σ'.prod τ') k (P.prodMap P₁) (a.prodCongr a₁) (b.prodCongr b₁) =
      orientationSign σ σ' k P a b * orientationSign τ τ' k P₁ a₁ b₁
def OrientationSignEqOneOfComplex : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (P : S →ₗ[ℝ] S') (J a : S ≃ₗ[ℝ] S) (J' b : S' ≃ₗ[ℝ] S') (k : ℕ),
  IsEllipticOrderOne σ σ' P → PreservesModOrderZero σ σ' P J J' → PreservesModOrderZero σ σ' P a b → (∀ u, J (J u) = -u) → (∀ u, J' (J' u) = -u) →
  (∀ u, a (J u) = J (a u)) → (∀ u, b (J' u) = J' (b u)) → orientationSign σ σ' k P a b = 1
end MonopoleEquations
