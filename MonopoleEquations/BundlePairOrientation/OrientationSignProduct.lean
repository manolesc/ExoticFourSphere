import MonopoleEquations.BundlePairOrientation.ProductEllipticRegularity
open scoped Topology
noncomputable section
namespace MonopoleEquations
open InnerProductScale

namespace OrientationSignProduct

theorem isFiniteRankLimit_prodMap (hC : ApproximableIsClosedIdeal) {E E₁ F F₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [CompleteSpace F₁] (K : E →L[ℝ] F) (K₁ : E₁ →L[ℝ] F₁) (hK : IsFiniteRankLimit K)
    (hK₁ : IsFiniteRankLimit K₁) : IsFiniteRankLimit (K.prodMap K₁) := by
  have h1 := (hC (E × E₁) E F).2.2.2.2.2.1 K (ContinuousLinearMap.fst ℝ E E₁) hK
  have h2 := (hC (E × E₁) E₁ F₁).2.2.2.2.2.1 K₁ (ContinuousLinearMap.snd ℝ E E₁) hK₁
  have h3 := (hC (E × E₁) F F₁).2.2.2.2.2.2.1 _ _ h1 h2
  convert h3 using 1
  ext x <;> simp

theorem conjugate_prodMap_sub {E E₁ F F₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] (B : E →L[ℝ] F) (B₁ : E₁ →L[ℝ] F₁)
    (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (a₁ : E₁ ≃L[ℝ] E₁) (b₁ : F₁ ≃L[ℝ] F₁) :
    conjugate (a.prodCongr a₁) (b.prodCongr b₁) (B.prodMap B₁) - B.prodMap B₁ =
      (conjugate a b B - B).prodMap (conjugate a₁ b₁ B₁ - B₁) := by
  ext x <;> simp [conjugate]

end OrientationSignProduct
open OrientationSignProduct

variable {S S₁ S' S₁' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]
  [AddCommGroup S'] [Module ℝ S'] [AddCommGroup S₁'] [Module ℝ S₁']

theorem OrientationSignProduct.orientationSign_prod (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (hI : IndexCalculus) (hH : HypoellipticConsequences)
    (hC : ApproximableIsClosedIdeal) (hSE : OrientationSignExtension) (hAA : OrientationActionSignCalculus) (σ : InnerProductScale S) (τ : InnerProductScale S₁)
    (σ' : InnerProductScale S') (τ' : InnerProductScale S₁') (P : S →ₗ[ℝ] S') (Q : S₁ →ₗ[ℝ] S₁')
    (hP : IsEllipticOrderOne σ σ' P) (hQ : IsEllipticOrderOne τ τ' Q) (a : S ≃ₗ[ℝ] S) (b : S' ≃ₗ[ℝ] S') (a₁ : S₁ ≃ₗ[ℝ] S₁)
    (b₁ : S₁' ≃ₗ[ℝ] S₁') (k : ℕ) (h : PreservesModOrderZero σ σ' P a b) (h₁ : PreservesModOrderZero τ τ' Q a₁ b₁) :
    orientationSign (σ.prod τ) (σ'.prod τ') k (P.prodMap Q) (a.prodCongr a₁) (b.prodCongr b₁) =
      orientationSign σ σ' k P a b * orientationSign τ τ' k Q a₁ b₁ := by
  have hPQ := (isEllipticOrderOne_prodMap_and_algebraicIndex hE hX hI hH σ τ σ' τ' P Q hP hQ).1
  have hAd := preservesModOrderZero_prodMap σ τ σ' τ' P Q a b a₁ b₁ h h₁
  set e := completedLevelProdEquiv hE hX σ τ (k + 1)
  set e' := completedLevelProdEquiv hE hX σ' τ' k
  set Pk := σ.continuousExtension σ' (k + 1) k P
  set Qk := τ.continuousExtension τ' (k + 1) k Q
  set α := σ.equivExtension (k + 1) a
  set α₁ := τ.equivExtension (k + 1) a₁
  set β := σ'.equivExtension k b
  set β₁ := τ'.equivExtension k b₁
  have hα : σ.IsExtension (k + 1) a α := ((hSE S σ S σ).1 a (k + 1) h.left_isOrderZeroEquiv).1
  have hα₁ : τ.IsExtension (k + 1) a₁ α₁ := ((hSE S₁ τ S₁ τ).1 a₁ (k + 1) h₁.left_isOrderZeroEquiv).1
  have hβ : σ'.IsExtension k b β := ((hSE S' σ' S' σ').1 b k h.right_isOrderZeroEquiv).1
  have hβ₁ : τ'.IsExtension k b₁ β₁ := ((hSE S₁' τ' S₁' τ').1 b₁ k h₁.right_isOrderZeroEquiv).1
  have hcP := ((hSE S σ S' σ').2.2 P a b k hP h).1
  have hcQ := ((hSE S₁ τ S₁' τ').2.2 Q a₁ b₁ k hQ h₁).1
  have hfP := (hP.hasEllipticRegularity.isFiniteIndex_and_index_eq k).1
  have hfQ := (hQ.hasEllipticRegularity.isFiniteIndex_and_index_eq k).1
  have hfB := ((hI _ _ Pk).2.2.2.2.2 _ _ Qk hfP hfQ).1
  have hcB : IsFiniteRankLimit (conjugate (α.prodCongr α₁) (β.prodCongr β₁) (Pk.prodMap Qk) - Pk.prodMap Qk) := by
    rw [conjugate_prodMap_sub]
    exact isFiniteRankLimit_prodMap hC _ _ hcP hcQ
  have hprod := ((hAA _ _ Pk hfP).2 α β hcP).2.2.2 _ _ Qk α₁ β₁ hfQ hcQ
  have hconj := ((hAA _ _ _ hfB).2 _ _ hcB).2.2.1 _ _ e.symm e'.symm
  have hext : (σ.prod τ).continuousExtension (σ'.prod τ') (k + 1) k (P.prodMap Q) = conjugate e.symm e'.symm (Pk.prodMap Qk) := by
    rw [continuousExtension_prod_eq_comp hE hX σ τ σ' τ' (k + 1) k _ P Q (fun u => rfl) (hP.hasEllipticRegularity.isBoundedLinear k) (hQ.hasEllipticRegularity.isBoundedLinear k)]
    simp only [conjugate, ContinuousLinearEquiv.symm_symm]
    rfl
  have hA : (σ.prod τ).IsExtension (k + 1) (a.prodCongr a₁) (e.symm.symm.trans ((α.prodCongr α₁).trans e.symm)) := by
    intro u
    simp only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.trans_apply, e, completedLevelProdEquiv_toCompletedLevel,
      ContinuousLinearEquiv.prodCongr_apply, hα u.1, hα₁ u.2, completedLevelProdEquiv_symm_toCompletedLevel, LinearEquiv.prodCongr_apply]
  have hB : (σ'.prod τ').IsExtension k (b.prodCongr b₁) (e'.symm.symm.trans ((β.prodCongr β₁).trans e'.symm)) := by
    intro u
    simp only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.trans_apply, e', completedLevelProdEquiv_toCompletedLevel,
      ContinuousLinearEquiv.prodCongr_apply, hβ u.1, hβ₁ u.2, completedLevelProdEquiv_symm_toCompletedLevel, LinearEquiv.prodCongr_apply]
  have hs := ((hSE _ (σ.prod τ) _ (σ'.prod τ')).2.2 (P.prodMap Q) _ _ k hPQ hAd).2 _ _ hA hB
  rw [← hs, hext, hconj, hprod]
  rfl

theorem orientationSignProd_holds [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus] [Fact HypoellipticConsequences] [Fact ApproximableIsClosedIdeal]
    [Fact OrientationSignExtension] [Fact OrientationActionSignCalculus] : OrientationSignProd := by
  intro S _ _ σ S' _ _ σ' S₁ _ _ τ S₁' _ _ τ' P P₁ hP hP₁
  have hE : ContinuousExtensionProperties := Fact.out
  have hX : SplittingExtendsToCompletedLevel := Fact.out
  have hI : IndexCalculus := Fact.out
  have hH : HypoellipticConsequences := Fact.out
  have hC : ApproximableIsClosedIdeal := Fact.out
  have hSE : OrientationSignExtension := Fact.out
  have hAA : OrientationActionSignCalculus := Fact.out
  obtain ⟨h1, h2⟩ := isEllipticOrderOne_prodMap_and_algebraicIndex hE hX hI hH σ τ σ' τ' P P₁ hP hP₁
  refine ⟨h1, h2, fun a b a₁ b₁ k h h₁ => ⟨preservesModOrderZero_prodMap σ τ σ' τ' P P₁ a b a₁ b₁ h h₁, ?_⟩⟩
  exact OrientationSignProduct.orientationSign_prod hE hX hI hH hC hSE hAA σ τ σ' τ' P P₁ hP hP₁ a b a₁ b₁ k h h₁

instance instFactOrthogonalSumSign
    [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus] [Fact HypoellipticConsequences] [Fact ApproximableIsClosedIdeal]
    [Fact OrientationSignExtension] [Fact OrientationActionSignCalculus] : Fact OrientationSignProd := ⟨orientationSignProd_holds⟩

end MonopoleEquations
