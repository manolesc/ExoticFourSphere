import MonopoleEquations.BundlePairOrientation.LevelNormConjugation
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationSignConjugationInvariance
open InnerProductScale
variable {S S' S₁ S₁' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₁'] [Module ℝ S₁']

theorem symm_toCompletedLevel_of_extension {σ : InnerProductScale S} {τ : InnerProductScale S₁} {s : S ≃ₗ[ℝ] S₁} {j : ℕ} (es : σ.CompletedLevel j ≃L[ℝ] τ.CompletedLevel j)
    (hes : ∀ u, es (σ.toCompletedLevel j u) = τ.toCompletedLevel j (s u)) (u : S₁) : es.symm (τ.toCompletedLevel j u) = σ.toCompletedLevel j (s.symm u) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, hes, LinearEquiv.apply_symm_apply]

theorem isFiniteIndex_conjugate_and_index_eq [Fact IndexCalculus] {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (B : E →L[ℝ] F) (hB : IsFiniteIndex B) :
    IsFiniteIndex (conjugate a b B) ∧ index (conjugate a b B) = index B := by
  have hI := (Fact.out : IndexCalculus)
  have ha := (hI E' E (a.symm : E' →L[ℝ] E)).1 ⟨a.symm, rfl⟩
  have hb := (hI F F' (b : F →L[ℝ] F')).1 ⟨b, rfl⟩
  have h1 := (hI E' E (a.symm : E' →L[ℝ] E)).2.2.2.2.1 F B ha.1 hB
  have h2 := (hI E' F (B ∘L (a.symm : E' →L[ℝ] E))).2.2.2.2.1 F' (b : F →L[ℝ] F') h1.1 hb.1
  refine ⟨h2.1, ?_⟩
  unfold conjugate
  rw [h2.2, h1.2, ha.2, hb.2]
  ring

section
variable [Fact ContinuousExtensionProperties]

theorem continuousExtension_comp_comp_symm (σ : InnerProductScale S) (σ' : InnerProductScale S') (τ : InnerProductScale S₁) (τ' : InnerProductScale S₁') (P : S →ₗ[ℝ] S')
    (s : S ≃ₗ[ℝ] S₁) (r : S' ≃ₗ[ℝ] S₁') {j k : ℕ} (hP : σ.IsBoundedLinear σ' j k P)
    (es : σ.CompletedLevel j ≃L[ℝ] τ.CompletedLevel j) (hes : ∀ u, es (σ.toCompletedLevel j u) = τ.toCompletedLevel j (s u))
    (er : σ'.CompletedLevel k ≃L[ℝ] τ'.CompletedLevel k) (her : ∀ u, er (σ'.toCompletedLevel k u) = τ'.toCompletedLevel k (r u)) :
    τ.IsBoundedLinear τ' j k (r.toLinearMap ∘ₗ P ∘ₗ s.symm.toLinearMap) ∧
      τ.continuousExtension τ' j k (r.toLinearMap ∘ₗ P ∘ₗ s.symm.toLinearMap) = conjugate es er (σ.continuousExtension σ' j k P) := by
  apply continuousExtension_unique
  intro u
  simp only [conjugate, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, symm_toCompletedLevel_of_extension es hes,
    continuousExtension_toCompletedLevel σ σ' hP, her, LinearMap.comp_apply, LinearEquiv.coe_coe]

theorem inclusion_apply_extension_eq (σ : InnerProductScale S) (τ : InnerProductScale S₁) (s : S ≃ₗ[ℝ] S₁) {j k : ℕ} (hkj : k ≤ j)
    (ej : σ.CompletedLevel j ≃L[ℝ] τ.CompletedLevel j) (hj : ∀ u, ej (σ.toCompletedLevel j u) = τ.toCompletedLevel j (s u))
    (ek : σ.CompletedLevel k ≃L[ℝ] τ.CompletedLevel k) (hk : ∀ u, ek (σ.toCompletedLevel k u) = τ.toCompletedLevel k (s u)) (x : σ.CompletedLevel j) :
    τ.inclusion j k (ej x) = ek (σ.inclusion j k x) := by
  have h1 := continuousExtension_unique σ τ j k s.toLinearMap (τ.inclusion j k ∘L (ej : σ.CompletedLevel j →L[ℝ] τ.CompletedLevel j))
    (fun u => by simp [hj, inclusion_toCompletedLevel τ hkj])
  have h2 := continuousExtension_unique σ τ j k s.toLinearMap ((ek : σ.CompletedLevel k →L[ℝ] τ.CompletedLevel k) ∘L σ.inclusion j k)
    (fun u => by simp [hk, inclusion_toCompletedLevel σ hkj])
  have := congrArg (fun T => T x) (h1.2.symm.trans h2.2)
  simpa using this

theorem hasEllipticRegularity_comp_comp_symm [Fact IndexCalculus] (σ : InnerProductScale S) (σ' : InnerProductScale S') (τ : InnerProductScale S₁) (τ' : InnerProductScale S₁')
    (P : S →ₗ[ℝ] S') (s : S ≃ₗ[ℝ] S₁) (r : S' ≃ₗ[ℝ] S₁')
    (hs : ∀ j, ∃ T : σ.CompletedLevel j ≃L[ℝ] τ.CompletedLevel j, ∀ u, T (σ.toCompletedLevel j u) = τ.toCompletedLevel j (s u))
    (hr : ∀ j, ∃ T : σ'.CompletedLevel j ≃L[ℝ] τ'.CompletedLevel j, ∀ u, T (σ'.toCompletedLevel j u) = τ'.toCompletedLevel j (r u))
    (hP : HasEllipticRegularity σ σ' 1 P) : HasEllipticRegularity τ τ' 1 (r.toLinearMap ∘ₗ P ∘ₗ s.symm.toLinearMap) := by
  choose es hes using hs
  choose er her using hr
  have hc := fun k => continuousExtension_comp_comp_symm σ σ' τ τ' P s r (hP.isBoundedLinear k) (es (k + 1)) (hes (k + 1)) (er k) (her k)
  refine ⟨fun k => (hc k).1, fun k => ?_, fun k x y hxy => ?_⟩
  · rw [(hc k).2, algebraicIndex_comp_comp_symm]
    have := isFiniteIndex_conjugate_and_index_eq (es (k + 1)) (er k) _ (hP.isFiniteIndex_and_index_eq k).1
    exact ⟨this.1, this.2.trans (hP.isFiniteIndex_and_index_eq k).2⟩
  · rw [(hc k).2] at hxy
    have hxy' : σ.continuousExtension σ' (k + 1) k P ((es (k + 1)).symm x) =
        σ'.inclusion (k + 1) k ((er (k + 1)).symm y) := by
      have e1 := congrArg (er k).symm hxy
      simp only [conjugate, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] at e1
      rw [e1]
      have := inclusion_apply_extension_eq σ' τ' r (Nat.le_succ k) (er (k + 1)) (her (k + 1)) (er k) (her k)
        ((er (k + 1)).symm y)
      rw [ContinuousLinearEquiv.apply_symm_apply] at this
      rw [this, ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨z, hz⟩ := hP.exists_inclusion_eq_of_extension_eq_inclusion k _ _ hxy'
    refine ⟨es (k + 1 + 1) z, ?_⟩
    rw [inclusion_apply_extension_eq σ τ s (Nat.le_succ _) (es (k + 1 + 1)) (hes _) (es (k + 1)) (hes _) z, hz,
      ContinuousLinearEquiv.apply_symm_apply]

end
end OrientationSignConjugationInvariance
end MonopoleEquations
