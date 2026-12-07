import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
noncomputable section
namespace MonopoleEquations
namespace CompletedLevelExtensionUniqueness
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem continuousExtension_same_level_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (k : ℕ) (P : S →ₗ[ℝ] S')
    (hb : σ.IsBoundedLinear σ' k k P) (u : S) : σ.continuousExtension σ' k k P (σ.toCompletedLevel k u) = σ'.toCompletedLevel k (P u) :=
  (hS S σ S' σ' k k).2.2.2.2.2.2.2.1 P hb u

theorem continuousLinearMap_ext_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : σ.CompletedLevel k →L[ℝ] E) (h : ∀ u, f (σ.toCompletedLevel k u) = g (σ.toCompletedLevel k u)) : f = g := by
  have hd : DenseRange (σ.toCompletedLevel k) := (hS S σ S σ k k).2.2.1
  exact ContinuousLinearMap.coeFn_injective
    (hd.equalizer f.continuous g.continuous (funext h))

end CompletedLevelExtensionUniqueness
open CompletedLevelExtensionUniqueness

theorem splittingExtendsToCompletedLevel [Fact ContinuousExtensionProperties] : SplittingExtendsToCompletedLevel := by
  have hS : ContinuousExtensionProperties := Fact.out
  intro S _ _ σ S₁ _ _ σ₁ S₂ _ _ σ₂ k p₁ p₂ i₁ i₂ b₁ b₂ c₁ c₂ hs h₁ h₂ h₁₂ h₂₁
  have e₁ := continuousExtension_same_level_toCompletedLevel hS σ σ₁ k p₁ b₁
  have e₂ := continuousExtension_same_level_toCompletedLevel hS σ σ₂ k p₂ b₂
  have f₁ := continuousExtension_same_level_toCompletedLevel hS σ₁ σ k i₁ c₁
  have f₂ := continuousExtension_same_level_toCompletedLevel hS σ₂ σ k i₂ c₂
  set A₁ := σ.continuousExtension σ₁ k k p₁
  set A₂ := σ.continuousExtension σ₂ k k p₂
  set B₁ := σ₁.continuousExtension σ k k i₁
  set B₂ := σ₂.continuousExtension σ k k i₂
  have hBA : B₁ ∘L A₁ + B₂ ∘L A₂ = 1 := continuousLinearMap_ext_toCompletedLevel hS σ k _ _ fun u => by
    simp [e₁, e₂, f₁, f₂, ← map_add, hs]
  have h11 : A₁ ∘L B₁ = 1 := continuousLinearMap_ext_toCompletedLevel hS σ₁ k _ _ fun u => by simp [e₁, f₁, h₁]
  have h22 : A₂ ∘L B₂ = 1 := continuousLinearMap_ext_toCompletedLevel hS σ₂ k _ _ fun u => by simp [e₂, f₂, h₂]
  have h12 : A₁ ∘L B₂ = 0 := continuousLinearMap_ext_toCompletedLevel hS σ₂ k _ _ fun u => by simp [e₁, f₂, h₁₂]
  have h21 : A₂ ∘L B₁ = 0 := continuousLinearMap_ext_toCompletedLevel hS σ₁ k _ _ fun u => by simp [e₂, f₁, h₂₁]
  refine ⟨ContinuousLinearEquiv.equivOfInverse (A₁.prod A₂) (B₁.coprod B₂) ?_ ?_,
    fun x => rfl, fun y z => rfl⟩
  · intro x
    simpa using DFunLike.congr_fun hBA x
  · rintro ⟨y, z⟩
    have a := DFunLike.congr_fun h11 y
    have b := DFunLike.congr_fun h12 z
    have c := DFunLike.congr_fun h21 y
    have d := DFunLike.congr_fun h22 z
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self,
      zero_apply] at a b c d
    simp [a, b, c, d]

instance instFactSplittingExtendsToCompletedLevel [Fact ContinuousExtensionProperties] : Fact SplittingExtendsToCompletedLevel := ⟨splittingExtendsToCompletedLevel⟩

end MonopoleEquations
