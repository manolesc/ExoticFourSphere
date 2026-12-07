import MonopoleEquations.BundlePairOrientation.OrientationSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
open InnerProductScale

namespace OrderZeroEquivExtension
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem isExtension_unique (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (a : S ≃ₗ[ℝ] S) (k : ℕ) {T T' : σ.CompletedLevel k ≃L[ℝ] σ.CompletedLevel k}
    (hT : σ.IsExtension k a T) (hT' : σ.IsExtension k a T') : T = T' := by
  obtain ⟨-, -, hd, -⟩ := hE S σ S σ k k
  refine ContinuousLinearEquiv.ext (hd.equalizer T.continuous T'.continuous (funext fun u => ?_))
  show T (σ.toCompletedLevel k u) = T' (σ.toCompletedLevel k u)
  rw [hT u, hT' u]

theorem exists_extension_of_isOrderZeroEquiv (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (a : S ≃ₗ[ℝ] S')
    (ha : σ.IsOrderZeroEquiv σ' a) (k : ℕ) : ∃ T : σ.CompletedLevel k ≃L[ℝ] σ'.CompletedLevel k, ∀ u, T (σ.toCompletedLevel k u) = σ'.toCompletedLevel k (a u) := by
  obtain ⟨-, -, hd, -, -, -, -, hext, -⟩ := hE S σ S' σ' k k
  obtain ⟨-, -, hd', -, -, -, -, hext', -⟩ := hE S' σ' S σ k k
  set A := σ.continuousExtension σ' k k a.toLinearMap with hAdef
  set B := σ'.continuousExtension σ k k a.symm.toLinearMap with hBdef
  have hA : ∀ u, A (σ.toCompletedLevel k u) = σ'.toCompletedLevel k (a u) := fun u => hext _ (ha.1 k) u
  have hB : ∀ v, B (σ'.toCompletedLevel k v) = σ.toCompletedLevel k (a.symm v) := fun v => hext' _ (ha.2 k) v
  have h1 : ∀ x, B (A x) = x := by
    have := hd.equalizer (B.comp A).continuous continuous_id (funext fun u => by
      show B (A (σ.toCompletedLevel k u)) = σ.toCompletedLevel k u
      rw [hA, hB, LinearEquiv.symm_apply_apply])
    exact fun x => congrFun this x
  have h2 : ∀ y, A (B y) = y := by
    have := hd'.equalizer (A.comp B).continuous continuous_id (funext fun v => by
      show A (B (σ'.toCompletedLevel k v)) = σ'.toCompletedLevel k v
      rw [hB, hA, LinearEquiv.apply_symm_apply])
    exact fun y => congrFun this y
  exact ⟨ContinuousLinearEquiv.equivOfInverse A B h1 h2, hA⟩

theorem isExtension_equivExtension (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (a : S ≃ₗ[ℝ] S) (ha : σ.IsOrderZeroEquiv σ a) (k : ℕ) :
    σ.IsExtension k a (σ.equivExtension k a) := by
  have hex : ∃ T, σ.IsExtension k a T := exists_extension_of_isOrderZeroEquiv hE σ σ a ha k
  rw [equivExtension, dif_pos hex]
  exact hex.choose_spec

theorem isFiniteRankLimit_conjugate_extension_sub_self (hE : ContinuousExtensionProperties) (hH : HypoellipticLowerOrderPerturbation) (hC : ApproximableIsClosedIdeal) (σ : InnerProductScale S) (σ' : InnerProductScale S')
    (P : S →ₗ[ℝ] S') (a : S ≃ₗ[ℝ] S) (b : S' ≃ₗ[ℝ] S') (k : ℕ) (hP : IsEllipticOrderOne σ σ' P)
    (hAd : PreservesModOrderZero σ σ' P a b) (α : σ.CompletedLevel (k + 1) ≃L[ℝ] σ.CompletedLevel (k + 1)) (β : σ'.CompletedLevel k ≃L[ℝ] σ'.CompletedLevel k)
    (hα : σ.IsExtension (k + 1) a α) (hβ : σ'.IsExtension k b β) :
    IsFiniteRankLimit (conjugate α β (σ.continuousExtension σ' (k + 1) k P) - σ.continuousExtension σ' (k + 1) k P) := by
  set K : S →ₗ[ℝ] S' := b.toLinearMap ∘ₗ P - P ∘ₗ a.toLinearMap with hK
  obtain ⟨-, -, -, -, -, -, -, hext, -, huniq, -⟩ := hE S σ S' σ' (k + 1) k
  have hKb : ∀ j, σ.IsBoundedLinear σ' (j + 0) j K := fun j => hAd.commutator_isOrderZero j
  have hcpt : IsFiniteRankLimit (σ.continuousExtension σ' (k + 1) k K) := (hH S σ S' σ' 0 P K hP.isAdmissible_left hP.isAdmissible_right hP.hasEllipticRegularity hKb).2.2 k
  have hPk : ∀ u, σ.continuousExtension σ' (k + 1) k P (σ.toCompletedLevel (k + 1) u) = σ'.toCompletedLevel k (P u) := hext P (hP.hasEllipticRegularity.isBoundedLinear k)
  set Pk := σ.continuousExtension σ' (k + 1) k P with hPkdef
  have heq : σ.continuousExtension σ' (k + 1) k K =
      (β : σ'.CompletedLevel k →L[ℝ] σ'.CompletedLevel k) ∘L Pk - Pk ∘L (α : σ.CompletedLevel (k + 1) →L[ℝ] σ.CompletedLevel (k + 1)) := by
    refine (huniq K _ fun u => ?_).2
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hPk, hα u, hβ (P u), hK, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub]
  have hdec : conjugate α β Pk - Pk = (σ.continuousExtension σ' (k + 1) k K) ∘L (α.symm : σ.CompletedLevel (k + 1) →L[ℝ] σ.CompletedLevel (k + 1)) := by
    rw [heq]
    ext x
    simp [conjugate]
  obtain ⟨-, -, -, -, -, hright, -⟩ := hC (σ.CompletedLevel (k + 1)) (σ.CompletedLevel (k + 1)) (σ'.CompletedLevel k)
  rw [hdec]
  exact hright _ _ hcpt

end OrderZeroEquivExtension

open OrderZeroEquivExtension in
theorem orientationSignExtension_holds [Fact ContinuousExtensionProperties] [Fact HypoellipticLowerOrderPerturbation] [Fact ApproximableIsClosedIdeal] : OrientationSignExtension := by
  intro S _ _ σ S' _ _ σ'
  have hE : ContinuousExtensionProperties := Fact.out
  have hH : HypoellipticLowerOrderPerturbation := Fact.out
  have hC : ApproximableIsClosedIdeal := Fact.out
  refine ⟨fun a k ha => ⟨isExtension_equivExtension hE σ a ha k, fun T hT => isExtension_unique hE σ a k hT (isExtension_equivExtension hE σ a ha k)⟩,
    fun a k ha => exists_extension_of_isOrderZeroEquiv hE σ σ' a ha k, fun P a b k hP hAd => ?_⟩
  have hα := isExtension_equivExtension hE σ a hAd.left_isOrderZeroEquiv (k + 1)
  have hβ := isExtension_equivExtension hE σ' b hAd.right_isOrderZeroEquiv k
  refine ⟨isFiniteRankLimit_conjugate_extension_sub_self hE hH hC σ σ' P a b k hP hAd _ _ hα hβ, fun α β hα' hβ' => ?_⟩
  rw [isExtension_unique hE σ a (k + 1) hα' hα, isExtension_unique hE σ' b k hβ' hβ]
  rfl

instance instFactOrientationSignExtension [Fact ContinuousExtensionProperties] [Fact HypoellipticLowerOrderPerturbation]
    [Fact ApproximableIsClosedIdeal] : Fact OrientationSignExtension := ⟨orientationSignExtension_holds⟩

end MonopoleEquations
